import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s21563 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441021) (lf 90117) (lf 90117)) (node (lf 26941055131685) (lf 8412634130898297126964) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 1044959919260631078) (lf 1712209) (lf 1712209)) (lf 13577312605488510992464)) (node (node (lf 13624270987) (lf 1135032458745249799) (lf 13624270987) (lf 13624270987)) (node (lf 33538661834773) (lf 139646433361974) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798002144061472918) (lf 1153049057351761932) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141304224653501)) (node (node (lf 12147957909) (lf 13691125836) (lf 12147957909) (lf 12147957909)) (node (lf 1564735) (lf 1144027563506401358) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 1153035864554209312) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3293463)) (node (node (lf 3422855203) (lf 837764092583657516) (lf 3422855203) (lf 3422855203)) (node (lf 14027399365) (lf 1022413881966198798) (lf 14027399365) (lf 14027399365)) (node (lf 128108541542600) (lf 17181769832) (lf 128108541542600) (lf 128108541542600)) (lf 3391829))) (node (node (node (lf 1335443) (lf 1105974) (lf 1335443) (lf 1335443)) (node (lf 130304007577741) (lf 1026919678603984948) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858317001) (lf 140752723623998) (lf 114912858317001) (lf 114912858317001)) (lf 2023651)) (node (node (lf 1215980696489771014) (lf 126455380754476) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 3691405335) (lf 963872582892437562) (lf 3691405335) (lf 3691405335)) (node (lf 1008925627905540248) (lf 17181032462) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 141304358756543)) (node (node (lf 204821) (lf 15301640276) (lf 204821) (lf 204821)) (node (lf 1441185969645944864) (lf 1026938370301657174) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1153045214564843680) (lf 7674638259462424887334) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3326245)) (node (node (lf 99517413499043) (lf 8043699245025388494892) (lf 99517413499043) (lf 99517413499043)) (node (lf 14698520779) (lf 15234924564) (lf 14698520779) (lf 14698520779)) (lf 109412288176133264657432618) (lf 3473755))) (node (node (node (lf 581639) (lf 1026919677798285317) (lf 581639) (lf 581639)) (node (lf 16040583345) (lf 927853678659469366) (lf 16040583345) (lf 16040583345)) (node (lf 14430134467) (lf 140752723771472) (lf 14430134467) (lf 14430134467)) (lf 8121147479)) (node (node (lf 10805715087) (lf 139650057355316) (lf 10805715087) (lf 10805715087)) (node (lf 34638576115739) (lf 1035940071327039564) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332690034775) (lf 17181081620) (lf 53332690034775) (lf 53332690034775)) (lf 3187075)) (node (node (lf 1270064576834265106) (lf 14630715482) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 8412634141899923931268) (lf 1035953266674679908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13134568224772871192612) (lf 1153049059767681072) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3359035)) (node (node (lf 1384489) (lf 963864885774172204) (lf 1384489) (lf 1384489)) (node (lf 114912724082829) (lf 1022431474957811738) (lf 114912724082829) (lf 114912724082829)) (lf 7584194637) (lf 3408231))) (node (node (node (lf 1646737) (lf 963872583764852794) (lf 1646737) (lf 1646737)) (node (lf 97318323159184) (lf 981902372551442486) (lf 97318323159184) (lf 97318323159184)) (node (lf 48934106488855) (lf 7231790286609372577804) (lf 48934106488855) (lf 48934106488855)) (lf 1024123)) (node (node (lf 10134659219) (lf 117660227125306) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860085) (lf 1144026463994839116) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862863) (lf 1153049058291286042) (lf 140202833862863) (lf 140202833862863)) (lf 3260685)) (node (node (lf 12684894349) (lf 16912449648) (lf 12684894349) (lf 12684894349)) (node (lf 8486466157489704943750) (lf 1022399588180606988) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394310) (lf 1153035867104346182) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227975)) (node (node (lf 15637815465) (lf 963869282075590708) (lf 15637815465) (lf 15637815465)) (node (lf 100949364644900102929465414) (lf 1022408385884373028) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7584211047) (lf 3359091)))) (node (node (node (node (lf 286731) (lf 3359103) (lf 286731) (lf 286731)) (node (lf 90673421238059478307651620) (lf 927840486801653812) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62127843434569) (lf 1022431476434206768) (lf 62127843434569) (lf 62127843434569)) (lf 13577312604388730732592)) (node (node (lf 1155085) (lf 139646433427463) (lf 1155085) (lf 1155085)) (node (lf 33538661720085) (lf 8043699252721969889338) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426882133) (lf 7305586271203111387150) (lf 66526426882133) (lf 66526426882133)) (lf 1153060609606910140)) (node (node (lf 10256777027746147745798) (lf 13825114190) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 69823216705591) (lf 117655797940308) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345490649) (lf 127554087092256) (lf 141302345490649) (lf 141302345490649)) (lf 3244315)) (node (node (lf 87650737709102135901454371) (lf 981879282806997036) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15638077641) (lf 15234875406) (lf 15638077641) (lf 15638077641)) (lf 128108541313192) (lf 3359063))) (node (node (node (lf 106501) (lf 14630838362) (lf 106501) (lf 106501)) (node (lf 6936768500368374268044) (lf 1035926877858742324) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085556937) (lf 15235317828) (lf 123709085556937) (lf 123709085556937)) (lf 2056371)) (node (node (lf 1187857) (lf 139649520484396) (lf 1187857) (lf 1187857)) (node (lf 34638307680279) (lf 9371954898024021098554) (lf 34638307680279) (lf 34638307680279)) (node (lf 12765696389844703002698) (lf 1153003977911222292) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 9445881521099734106302)) (node (node (lf 729113) (lf 119861129461846) (lf 729113) (lf 729113)) (node (lf 13624713411) (lf 117655798153302) (lf 13624713411) (lf 13624713411)) (node (lf 843875) (lf 1153040263003439142) (lf 843875) (lf 843875)) (lf 3309863)) (node (node (lf 125906229502117) (lf 9298077842039919706156) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893197963) (lf 1022408384944848918) (lf 13893197963) (lf 13893197963)) (lf 1941675) (lf 3244383))) (node (node (node (lf 1630343) (lf 102258474139655) (lf 1630343) (lf 1630343)) (node (lf 12819193999) (lf 1026932871938015286) (lf 12819193999) (lf 12819193999)) (node (lf 981902380672499858) (lf 1044959922616074328) (lf 981902380672499858) (lf 981902380672499858)) (lf 8523800631)) (node (node (lf 11879456909) (lf 688182) (lf 11879456909) (lf 11879456909)) (node (lf 94905178115550791936065562) (lf 963882478497087564) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825498701911) (lf 7674638250666331865110) (lf 69825498701911) (lf 69825498701911)) (lf 3514795)) (node (node (lf 12550627467) (lf 15033303136) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 1135032458745413732) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229124) (lf 118759872987196) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3506491)) (node (node (lf 7046766631) (lf 981879284820557868) (lf 7046766631) (lf 7046766631)) (node (lf 1062963875027697860) (lf 1022408385615937568) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 7315693613) (lf 3309929))) (node (node (node (lf 7379454317793767374980) (lf 112155823800327) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3557187619) (lf 1026940568519524406) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038939215151174) (lf 1153002877862707212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2072827)) (node (node (lf 10403111059) (lf 126456320278586) (lf 10403111059) (lf 10403111059)) (node (lf 8389107757) (lf 981897976518230094) (lf 8389107757) (lf 8389107757)) (node (lf 140202699579599) (lf 96767761055776) (lf 140202699579599) (lf 140202699579599)) (lf 3244303)) (node (node (lf 103364831690892) (lf 139654889193596) (lf 103364831690892) (lf 103364831690892)) (node (lf 5973286983) (lf 1022420478901846028) (lf 5973286983) (lf 5973286983)) (node (lf 62129454243941) (lf 1153049061244076102) (lf 62129454243941) (lf 62129454243941)) (lf 3375437)) (node (node (lf 3959775267) (lf 98963563135028) (lf 3959775267) (lf 3959775267)) (node (lf 114912858267791) (lf 1022431475628900388) (lf 114912858267791) (lf 114912858267791)) (lf 7449927759) (lf 3539315)))) (node (node (node (node (lf 548899) (lf 3473791) (lf 548899) (lf 548899)) (node (lf 103915728511147) (lf 1144013269855010868) (lf 103915728511147) (lf 103915728511147)) (node (lf 62128917192781) (lf 1022421581634715708) (lf 62128917192781) (lf 62128917192781)) (lf 811059)) (node (node (lf 81000834017446539126980612) (lf 11543167020) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 846776247694688404) (lf 8043708259921224646714) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 66526426865689) (lf 8191075022739054264334) (lf 66526426865689) (lf 66526426865689)) (lf 69826438225983)) (node (node (lf 963853893275631750) (lf 126457662455886) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228358177) (lf 125352379449428) (lf 4228358177) (lf 4228358177)) (node (lf 141302345490593) (lf 7674638258362913259556) (lf 141302345490593) (lf 141302345490593)) (lf 3244321)) (node (node (lf 12013854883) (lf 1144008871808253996) (lf 12013854883) (lf 12013854883)) (node (lf 6107537483) (lf 1022399588717477908) (lf 6107537483) (lf 6107537483)) (lf 893003) (lf 3178841))) (node (node (node (lf 1155205) (lf 1106040) (lf 1155205) (lf 1155205)) (node (lf 8707709974640019669132) (lf 1144013269855305780) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229322190992) (lf 15235334214) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 9224480056518695862450)) (node (node (lf 5435957263) (lf 113261777895476) (lf 5435957263) (lf 5435957263)) (node (lf 991287) (lf 1035930176930496570) (lf 991287) (lf 991287)) (node (lf 104576584825607806998102042) (lf 7674638249566820237332) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 141304359002337)) (node (node (lf 10805780629) (lf 14362214486) (lf 10805780629) (lf 10805780629)) (node (lf 55531042021443) (lf 119854821408858) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892579) (lf 104465416306736) (lf 1892579) (lf 1892579)) (lf 3440941)) (node (node (lf 8412526040113556504708) (lf 8486430109994477797420) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 1022431474689376278) (lf 1679437) (lf 1679437)) (lf 1859787) (lf 3490145))) (node (node (node (lf 335889) (lf 113258623778870) (lf 335889) (lf 335889)) (node (lf 1071961176731369614) (lf 963883575726948406) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1531272257522515988) (lf 2097379) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 17114783975)) (node (node (lf 14027202705) (lf 15301640246) (lf 14027202705) (lf 14027202705)) (node (lf 9224227824150619963546) (lf 1008918474770874444) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364451407) (lf 8191291199919214952470) (lf 69825364451407) (lf 69825364451407)) (lf 3211529)) (node (node (lf 10805797013) (lf 126459138850916) (lf 10805797013) (lf 10805797013)) (node (lf 98531217821732469624815622) (lf 1135033558257041510) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074083391570215076) (lf 1153049060572987452) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3547567)) (node (node (lf 401449) (lf 1035922480349102124) (lf 401449) (lf 401449)) (node (lf 1062962225558880396) (lf 1022424878290599968) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16980484325) (lf 3506539))) (node (node (node (lf 1812062219) (lf 1144027563506122759) (lf 1812062219) (lf 1812062219)) (node (lf 92484965266054652776169490) (lf 1144034160575987766) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 122610110881991) (lf 1153009474932572172) (lf 122610110881991) (lf 122610110881991)) (lf 2072701)) (node (node (lf 14161240211) (lf 139650460008506) (lf 14161240211) (lf 14161240211)) (node (lf 139100906021045) (lf 8486529207877977800782) (lf 139100906021045) (lf 139100906021045)) (node (lf 1144037465621479630) (lf 1153024869437767712) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3195157)) (node (node (lf 6509830169) (lf 7600869300864496861228) (lf 6509830169) (lf 6509830169)) (node (lf 7047028805) (lf 1022435872064864268) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642341) (lf 17181573200) (lf 66528037642341) (lf 66528037642341)) (lf 3359055)) (node (node (lf 12550774955) (lf 837768492375031860) (lf 12550774955) (lf 12550774955)) (node (lf 122609439662223) (lf 1044959919126413348) (lf 122609439662223) (lf 122609439662223)) (lf 1958119) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 12080021511) (lf 1204359) (lf 1204359)) (node (lf 103915728511141) (lf 981883682330198068) (lf 103915728511141) (lf 103915728511141)) (node (lf 62128917192721) (lf 15235252284) (lf 62128917192721) (lf 62128917192721)) (lf 2056437)) (node (node (lf 13758505101) (lf 11543412780) (lf 13758505101) (lf 13758505101)) (node (lf 9002857884217955877012) (lf 102262635135034) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159866687688) (lf 1153024868229808142) (lf 123159866687688) (lf 123159866687688)) (lf 14093884496544365527102)) (node (node (lf 2214797335) (lf 139651802185806) (lf 2214797335) (lf 2214797335)) (node (lf 499761) (lf 139646433362004) (lf 499761) (lf 499761)) (node (lf 141302345375905) (lf 8191291207615796346916) (lf 141302345375905) (lf 141302345375905)) (lf 3178789)) (node (node (lf 55528894308389) (lf 9297996777246626889772) (lf 55528894308389) (lf 55528894308389)) (node (lf 6107521091) (lf 1022420479438716948) (lf 6107521091) (lf 6107521091)) (lf 909355) (lf 3342681))) (node (node (node (lf 1105927) (lf 94567060127788) (lf 1105927) (lf 1105927)) (node (lf 12819243175) (lf 963872580610506806) (lf 12819243175) (lf 12819243175)) (node (lf 5839167571) (lf 1022435876628267088) (lf 5839167571) (lf 5839167571)) (lf 138554908639412)) (node (node (lf 3288604689) (lf 125356405981236) (lf 3288604689) (lf 3288604689)) (node (lf 991273) (lf 8412643151291691417676) (lf 991273) (lf 991273)) (node (lf 1126021967331803290) (lf 1153030366190682132) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 141304291885280)) (node (node (lf 50031738707987) (lf 123159932829786) (lf 50031738707987) (lf 50031738707987)) (node (lf 97926681079912863791333380) (lf 1026943867859796064) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930430971941) (lf 1153040263674527792) (lf 59930430971941) (lf 59930430971941)) (lf 3309875)) (node (node (lf 10847144904496058220550) (lf 94565516869676) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12249124497688531386436) (lf 1044959918186889238) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 9224444023323630321834) (lf 3424613))) (node (node (node (lf 1384583) (lf 8053506055) (lf 1384583) (lf 1384583)) (node (lf 7583703085) (lf 125351037141046) (lf 7583703085) (lf 7583703085)) (node (lf 1761367) (lf 5903597691702104670220) (lf 1761367) (lf 1761367)) (lf 8121147497)) (node (node (lf 3422724115) (lf 16912449590) (lf 3422724115) (lf 3422724115)) (node (lf 4094124085) (lf 1035940071998275660) (lf 4094124085) (lf 4094124085)) (node (lf 123710025195727) (lf 1153049058022850582) (lf 123710025195727) (lf 123710025195727)) (lf 3326217)) (node (node (lf 12684845205) (lf 15435956326) (lf 12684845205) (lf 12684845205)) (node (lf 7896134315035445444742) (lf 1144052852273938552) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563847118798918) (lf 1153030369411907652) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227973)) (node (node (lf 11879653543) (lf 9372080991117006307372) (lf 11879653543) (lf 11879653543)) (node (lf 44535523106831) (lf 15235022880) (lf 44535523106831) (lf 44535523106831)) (lf 16980484269) (lf 3441009))) (node (node (node (lf 10403029131) (lf 117656804851798) (lf 10403029131) (lf 10403029131)) (node (lf 12550824099) (lf 126451354222646) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571270) (lf 8191291194421656813580) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1711436586065690684)) (node (node (lf 46732801155093) (lf 119860458373196) (lf 46732801155093) (lf 46732801155093)) (node (lf 139100905971885) (lf 1035941172046774350) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690018385) (lf 1153029267484344352) (lf 53332690018385) (lf 53332690018385)) (lf 3162391)) (node (node (lf 15100813457) (lf 8264952087519248678956) (lf 15100813457) (lf 15100813457)) (node (lf 13490512069) (lf 140754333827084) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738601) (lf 17181638744) (lf 66527500738601) (lf 66527500738601)) (lf 3244369)) (node (node (lf 1400971) (lf 9371783757939645825076) (lf 1400971) (lf 1400971)) (node (lf 8781587041621250719886) (lf 1022431475763118118) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 62129856913489) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3473789) (lf 155653) (lf 155653)) (node (lf 24741897609229) (lf 918833287546896436) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412365) (lf 140752723427366) (lf 53331750412365) (lf 53331750412365)) (lf 13577312605488510992432)) (node (node (lf 11476885643) (lf 1144040757645852679) (lf 11476885643) (lf 11476885643)) (node (lf 4094074917) (lf 139646433427510) (lf 4094074917) (lf 4094074917)) (node (lf 9076798001593970114710) (lf 8191020979543525720078) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153060609606975724)) (node (node (lf 810731505810817156) (lf 13691191372) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228341815) (lf 981902372551442516) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401457315872) (lf 118757993938976) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3326231)) (node (node (lf 2886000675) (lf 918828887084285996) (lf 2886000675) (lf 2886000675)) (node (lf 14564270277) (lf 1022425976594284558) (lf 14564270277) (lf 14564270277)) (lf 128108541542568) (lf 3424597))) (node (node (node (lf 1597587) (lf 688133) (lf 1597587) (lf 1597587)) (node (lf 103915460010125) (lf 1026919679140855860) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085573325) (lf 140754334236734) (lf 123709085573325) (lf 123709085573325)) (lf 2023635)) (node (node (lf 9961593089371192508422) (lf 11543642156) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 4228309015) (lf 8412697184591615311930) (lf 4228309015) (lf 4228309015)) (node (lf 123159866572952) (lf 1153043559927758862) (lf 123159866572952) (lf 123159866572952)) (lf 140204310257855)) (node (node (lf 5972893717) (lf 917588) (lf 5972893717) (lf 5972893717)) (node (lf 4765294659) (lf 1026938370838528086) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214162190496) (lf 8560081975002093977638) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3162407)) (node (node (lf 125905692565667) (lf 8265060173910305767468) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758980235) (lf 1044959918052671508) (lf 13758980235) (lf 13758980235)) (lf 1958125) (lf 3490139))) (node (node (node (lf 1171591) (lf 1144013270325116980) (lf 1171591) (lf 1171591)) (node (lf 16040468623) (lf 112155823800374) (lf 16040468623) (lf 16040468623)) (node (lf 14430134419) (lf 14496325720) (lf 14430134419) (lf 14430134419)) (lf 8121147447)) (node (node (lf 11879456911) (lf 12482723894) (lf 11879456911) (lf 11879456911)) (node (lf 94905178124558541550665770) (lf 112158239785036) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690034767) (lf 1153049057888632852) (lf 53332690034767) (lf 53332690034767)) (lf 3227907)) (node (node (lf 1270064576834265098) (lf 138553095848026) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1026930679425286276) (lf 9298194966416557129828) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134705812644037) (lf 7969849227131725791292) (lf 134705812644037) (lf 134705812644037)) (lf 3391803)) (node (node (lf 2751782949) (lf 963864886311043116) (lf 2751782949) (lf 2751782949)) (node (lf 112713566560397) (lf 15234973722) (lf 112713566560397) (lf 112713566560397)) (lf 7584194605) (lf 3424615))) (node (node (node (lf 1384601) (lf 963872583899070522) (lf 1384601) (lf 1384601)) (node (lf 1466419) (lf 117655797940278) (lf 1466419) (lf 1466419)) (node (lf 52232641470535) (lf 7674512144379207122956) (lf 52232641470535) (lf 52232641470535)) (lf 1040507)) (node (node (lf 10403094675) (lf 119859250413626) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860077) (lf 9372081008709192351820) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610245099727) (lf 1153011675298037792) (lf 122610245099727) (lf 122610245099727)) (lf 3326221)) (node (node (lf 12684796045) (lf 17046683760) (lf 12684796045) (lf 12684796045)) (node (lf 1646665) (lf 1022401787203895308) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 1153040265150922822) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260743)) (node (node (lf 1400875) (lf 981883680853508148) (lf 1400875) (lf 1400875)) (node (lf 114912858300615) (lf 1022420480512458788) (lf 114912858300615) (lf 114912858300615)) (lf 8523751535) (lf 3391859)))) (node (node (node (node (lf 548875) (lf 3383707) (lf 548875) (lf 548875)) (node (lf 90673421238059478307651596) (lf 9298086853637220974644) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192783) (lf 1022435874480783408) (lf 62128917192783) (lf 62128917192783)) (lf 974947)) (node (node (lf 42334217707533) (lf 1144052852743716988) (lf 42334217707533) (lf 42334217707533)) (node (lf 11363464594523139899412) (lf 918836586081779770) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 66526963769431) (lf 8191029986742780477454) (lf 66526963769431) (lf 66526963769431)) (lf 1139548161054703804)) (node (node (lf 84023517546404981246148614) (lf 117661569302606) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 17114325179) (lf 1135024762163740756) (lf 17114325179) (lf 17114325179)) (node (lf 123710025179297) (lf 17181179936) (lf 123710025179297) (lf 123710025179297)) (lf 3277083)) (node (node (lf 11208532131) (lf 1026915279751790636) (lf 11208532131) (lf 11208532131)) (node (lf 15638143177) (lf 1044959917650018318) (lf 15638143177) (lf 15638143177)) (lf 128108407095464) (lf 3408215))) (node (node (node (lf 172037) (lf 983045) (lf 172037) (lf 172037)) (node (lf 8707709976289488486564) (lf 1035926878395613236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085556881) (lf 1044959921273897028) (lf 123709085556881) (lf 123709085556881)) (lf 1859795)) (node (node (lf 1140973581) (lf 12080037940) (lf 1140973581) (lf 1140973581)) (node (lf 34638307581975) (lf 8486529196882861523002) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844703002650) (lf 8191075026037589147668) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 9445881521099733975230)) (node (node (lf 10268893333) (lf 123159664394326) (lf 10268893333) (lf 10268893333)) (node (lf 13624729795) (lf 1008926171352268890) (lf 13624729795) (lf 13624729795)) (node (lf 811075) (lf 122056931524646) (lf 811075) (lf 811075)) (lf 3162411)) (node (node (lf 6641602578041397330052) (lf 9371864818334892130348) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14698504387) (lf 1022420479572934678) (lf 14698504387) (lf 14698504387)) (lf 1958115) (lf 3318163))) (node (node (node (lf 139271) (lf 102263641554998) (lf 139271) (lf 139271)) (node (lf 12819161231) (lf 1035940071326974006) (lf 12819161231) (lf 12819161231)) (node (lf 48933972369477) (lf 140752723837016) (lf 48933972369477) (lf 48933972369477)) (lf 7986798679)) (node (node (lf 14026940557) (lf 14362001462) (lf 14026940557) (lf 14026940557)) (node (lf 105016045559987) (lf 8412697194487219961932) (lf 105016045559987) (lf 105016045559987)) (node (lf 69825498701903) (lf 1153024868766679062) (lf 69825498701903) (lf 69825498701903)) (lf 3547567)) (node (node (lf 14698111115) (lf 15033368672) (lf 14698111115) (lf 14698111115)) (node (lf 56630687948871) (lf 1144039658134372452) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074085041039229092) (lf 122058407919676) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3522875)) (node (node (lf 3288670245) (lf 9371927868729675431980) (lf 3288670245) (lf 3288670245)) (node (lf 936861435992506508) (lf 1022413883174158368) (lf 936861435992506508) (lf 936861435992506508)) (lf 8389501005) (lf 3359083))) (node (node (node (lf 1006739467) (lf 112158239719431) (lf 1006739467) (lf 1006739467)) (node (lf 3959873587) (lf 1035947767908483126) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 8191029985643268849676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2089211)) (node (node (lf 12013723795) (lf 12483166266) (lf 12013723795) (lf 12013723795)) (node (lf 68723570810925) (lf 9298140911126400680014) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918371161194702) (lf 8191147090228696973344) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3260687)) (node (node (lf 103364428988556) (lf 810742494550982700) (lf 103364428988556) (lf 103364428988556)) (node (lf 7047028807) (lf 1022421578413490188) (lf 7047028807) (lf 7047028807)) (node (lf 66527500755045) (lf 118761215164496) (lf 66527500755045) (lf 66527500755045)) (lf 3440973)) (node (node (lf 10994520700901422022666) (lf 98964100005940) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 122609573945487) (lf 1022435873675477028) (lf 122609573945487) (lf 122609573945487)) (lf 8523735119) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 963869283820683316) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395921) (lf 1022425979681292348) (lf 53331750395921) (lf 53331750395921)) (lf 679987)) (node (node (lf 9887797121270329483268) (lf 102266124582956) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1098981675319574692) (lf 8412643141396086767674) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 103971162662587912732344344) (lf 1153009475066789902) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 14093884496544902529118)) (node (node (lf 117657945956486) (lf 13825343566) (lf 117657945956486) (lf 117657945956486)) (node (lf 516145) (lf 126451354222676) (lf 516145) (lf 516145)) (node (lf 141302345441489) (lf 96768029491236) (lf 141302345441489) (lf 141302345441489)) (lf 3277089)) (node (node (lf 8338730055520019054755) (lf 7600896322462261133356) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302214723) (lf 1022401787740766228) (lf 5302214723) (lf 5302214723)) (lf 892971) (lf 3211609))) (node (node (node (lf 1220741) (lf 17046683655) (lf 1220741) (lf 1220741)) (node (lf 8707709976289488437388) (lf 9372080995515052818484) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229322158224) (lf 1022439174492110918) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16980549861)) (node (node (lf 2214731789) (lf 12080283700) (lf 2214731789) (lf 2214731789)) (node (lf 434201) (lf 102262635364410) (lf 434201) (lf 434201)) (node (lf 122610245066907) (lf 1153018271562596372) (lf 122610245066907) (lf 122610245066907)) (lf 141304291885280)) (node (node (lf 14563877013) (lf 14362280022) (lf 14563877013) (lf 14563877013)) (node (lf 55531042054213) (lf 1135026961187209306) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859779) (lf 114361021104176) (lf 1859779) (lf 1859779)) (lf 3457325)) (node (node (lf 8412526040113757855876) (lf 927836088755142700) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 44535388921869) (lf 1022435872735952918) (lf 44535388921869) (lf 44535388921869)) (lf 1859755) (lf 3514795))) (node (node (node (lf 598033) (lf 113258757996598) (lf 598033) (lf 598033)) (node (lf 1071961176731336846) (lf 981897974504865846) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 12544182333624451366932) (lf 2097403) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 17114783959)) (node (node (lf 1204243) (lf 15435874358) (lf 1204243) (lf 1204243)) (node (lf 9224218816401005428890) (lf 8486529206778466173004) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364418639) (lf 1153035863883120662) (lf 69825364418639) (lf 69825364418639)) (lf 3227913)) (node (node (lf 10805797005) (lf 15301804132) (lf 10805797005) (lf 10805797005)) (node (lf 98531217821735768226848774) (lf 1144040757646000230) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 65427989127239) (lf 114361960628286) (lf 65427989127239) (lf 65427989127239)) (lf 3359043)) (node (node (lf 7046832169) (lf 9371981911925203976236) (lf 7046832169) (lf 7046832169)) (node (lf 1062963875027648652) (lf 1022425977802244128) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 15906676941) (lf 3285391))) (node (node (node (lf 2885902347) (lf 1035945570965700694) (lf 2885902347) (lf 2885902347)) (node (lf 12550840499) (lf 1035953265466703926) (lf 12550840499) (lf 12550840499)) (node (lf 135804653084887) (lf 1153018271025725452) (lf 135804653084887) (lf 135804653084887)) (lf 208915598884972)) (node (node (lf 7748434236364146507923) (lf 113263388508236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107373) (lf 1026933972255146062) (lf 12685107373) (lf 12685107373)) (node (lf 1144037465621446862) (lf 104464342564896) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3227925)) (node (node (lf 6509830161) (lf 810742496564248620) (lf 6509830161) (lf 6509830161)) (node (lf 5973352521) (lf 15234859020) (lf 5973352521) (lf 5973352521)) (node (lf 62129454227529) (lf 1153043564356943952) (lf 62129454227529) (lf 62129454227529)) (lf 3440975)) (node (node (lf 11611234443) (lf 7896044232040197341236) (lf 11611234443) (lf 11611234443)) (node (lf 131406606491791) (lf 1022420480646676518) (lf 131406606491791) (lf 131406606491791)) (lf 17114718415) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 442373) (lf 1335431) (lf 1335431)) (node (lf 97318390243469) (lf 981883682867068980) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553310987325458780586000) (lf 1044959920737026108) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2007267)) (node (node (lf 13758734477) (lf 117659287601196) (lf 13758734477) (lf 13758734477)) (node (lf 1098981675319459988) (lf 1144016568389894202) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1008925627905540248) (lf 1153030365788028942) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 115457101795695841518534718)) (node (node (lf 204823) (lf 14362001492) (lf 204823) (lf 204823)) (node (lf 499745) (lf 139646433427540) (lf 499745) (lf 499745)) (node (lf 1153045214564909264) (lf 118758262374436) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3195173)) (node (node (lf 55528894341157) (lf 9371783753541599313964) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107521035) (lf 1022425976996937748) (lf 6107521035) (lf 6107521035)) (lf 811083) (lf 3359067))) (node (node (node (lf 122887) (lf 1144008872278605868) (lf 122887) (lf 122887)) (node (lf 11879637135) (lf 981886979388424246) (lf 11879637135) (lf 11879637135)) (node (lf 6107603027) (lf 15235416144) (lf 6107603027) (lf 6107603027)) (lf 2023543)) (node (node (lf 5436088337) (lf 126455917625396) (lf 5436088337) (lf 5436088337)) (node (lf 991257) (lf 927853681478058060) (lf 991257) (lf 991257)) (node (lf 1126020317460381850) (lf 8191291198819703324692) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 17249059040)) (node (node (lf 50031738707979) (lf 125358956118106) (lf 50031738707979) (lf 50031738707979)) (node (lf 125907840311491) (lf 1035951067114553440) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 122057602613296) (lf 57731139018789) (lf 57731139018789)) (lf 3375413)) (node (node (lf 10847144912192706764806) (lf 94566053740588) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12249124497688531386380) (lf 140752723296278) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1941613) (lf 3457381))) (node (node (node (lf 1646727) (lf 139646432886791) (lf 1646727) (lf 1646727)) (node (lf 7583703081) (lf 126450682986550) (lf 7583703081) (lf 7583703081)) (node (lf 52232775721031) (lf 6493893502061884063756) (lf 52232775721031) (lf 52232775721031)) (lf 8121147481)) (node (node (lf 1812127763) (lf 17046683702) (lf 1812127763) (lf 1812127763)) (node (lf 4094124077) (lf 1035940072535146572) (lf 4094124077) (lf 4094124077)) (node (lf 140202833862875) (lf 1153018271965249562) (lf 140202833862875) (lf 140202833862875)) (lf 3178765)) (node (node (lf 12684845197) (lf 15436021862) (lf 12684845197) (lf 12684845197)) (node (lf 8486430125394151096454) (lf 127558583541864) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798886) (lf 114362363281476) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342661)) (node (node (lf 15637749927) (lf 837768490630168628) (lf 15637749927) (lf 15637749927)) (node (lf 61029271347279) (lf 1022439171941974048) (lf 61029271347279) (lf 61029271347279)) (lf 15906480301) (lf 3457393))) (node (node (node (lf 11476770955) (lf 1144031961552699399) (lf 11476770955) (lf 11476770955)) (node (lf 12550824083) (lf 126451891093558) (lf 12550824083) (lf 12550824083)) (node (lf 8191327264458147414166) (lf 1153035863212032012) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1711436586065690684)) (node (node (lf 10182836929063844724740) (lf 123158993305676) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16980091061) (lf 9298194954321929224270) (lf 16980091061) (lf 16980091061)) (node (lf 53332690018337) (lf 8560181050895361425440) (lf 53332690018337) (lf 53332690018337)) (lf 3211543)) (node (node (lf 123156108083344) (lf 810742498980167724) (lf 123156108083344) (lf 123156108083344)) (node (lf 14027399367) (lf 1022398488803180558) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642313) (lf 1153043564893814872) (lf 66528037642313) (lf 66528037642313)) (lf 3260753)) (node (node (lf 12550758563) (lf 7600977391653600460852) (lf 12550758563) (lf 12550758563)) (node (lf 8781650092566125297806) (lf 1022435873809694758) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129856913457) (lf 3375485))))) (node (node (node (node (node (lf 155655) (lf 3506557) (lf 155655) (lf 155655)) (node (lf 33538393350181) (lf 9371864822732938641460) (lf 33538393350181) (lf 33538393350181)) (node (lf 62127843434573) (lf 1022420481317765168) (lf 62127843434573) (lf 62127843434573)) (lf 13577312605488510795824)) (node (node (lf 13624369291) (lf 139646433361927) (lf 13624369291) (lf 13624369291)) (node (lf 4094074901) (lf 1144052852273938486) (lf 4094074901) (lf 4094074901)) (node (lf 1777753) (lf 1153002877996924942) (lf 1777753) (lf 1777753)) (lf 9445872513900345131196)) (node (node (lf 1237015) (lf 138552156323916) (lf 1237015) (lf 1237015)) (node (lf 8523341883) (lf 1026938369496236116) (lf 8523341883) (lf 8523341883)) (node (lf 12986944728738332016672) (lf 1153040262600785952) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3162395)) (node (node (lf 3422871587) (lf 94563637575724) (lf 3422871587) (lf 3422871587)) (node (lf 15638012101) (lf 1022431474152505358) (lf 15638012101) (lf 15638012101)) (lf 1049465172316979368) (lf 3473749))) (node (node (node (lf 1597603) (lf 688135) (lf 1597603) (lf 1597603)) (node (lf 130304812884133) (lf 9298185932829023305780) (lf 130304812884133) (lf 130304812884133)) (node (lf 123709085573321) (lf 1022425980218163268) (lf 123709085573321) (lf 123709085573321)) (lf 2023603)) (node (node (lf 13892722831) (lf 11543707692) (lf 13892722831) (lf 13892722831)) (node (lf 7986470967) (lf 981886981401952314) (lf 7986470967) (lf 7986470967)) (node (lf 1794139) (lf 1153049057485979662) (lf 1794139) (lf 1794139)) (lf 140203773386943)) (node (node (lf 270361) (lf 983124) (lf 270361) (lf 270361)) (node (lf 97322144410151951708749891) (lf 1035945569556414550) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1859683) (lf 1153030367398641702) (lf 1859683) (lf 1859683)) (lf 3227943)) (node (node (lf 125906229436579) (lf 918828889500385324) (lf 125906229436579) (lf 125906229436579)) (node (lf 13893198019) (lf 1022405086409916438) (lf 13893198019) (lf 13893198019)) (lf 1941731) (lf 3539291))) (node (node (node (lf 1237127) (lf 1144013270459334708) (lf 1237127) (lf 1237127)) (node (lf 12819194023) (lf 963882476215304246) (lf 12819194023) (lf 12819194023)) (node (lf 14698569923) (lf 15235481688) (lf 14698569923) (lf 14698569923)) (lf 8523800679)) (node (node (lf 14026940559) (lf 13690830902) (lf 14026940559) (lf 14026940559)) (node (lf 94905178124558541550665754) (lf 1144026463994544204) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701915) (lf 1153009475603660822) (lf 69825498701915) (lf 69825498701915)) (lf 3260675)) (node (node (lf 12550627475) (lf 139652607492186) (lf 12550627475) (lf 12550627475)) (node (lf 1026932878448541828) (lf 9371981942711529554020) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108474179749) (lf 1153030368875036732) (lf 128108474179749) (lf 128108474179749)) (lf 3440955)) (node (node (lf 3288670247) (lf 9371909854331165917228) (lf 3288670247) (lf 3288670247)) (node (lf 114912724033677) (lf 1044959918455324698) (lf 114912724033677) (lf 114912724033677)) (lf 8389501029) (lf 3457383))) (node (node (node (lf 1646745) (lf 1144016568389681157) (lf 1646745) (lf 1646745)) (node (lf 3691421747) (lf 1135024762163740726) (lf 3691421747) (lf 3691421747)) (node (lf 65427317907527) (lf 7969660049559096819724) (lf 65427317907527) (lf 65427317907527)) (lf 1007707)) (node (node (lf 12013707411) (lf 123157785346106) (lf 12013707411) (lf 12013707411)) (node (lf 4094074925) (lf 963883578008715342) (lf 4094074925) (lf 4094074925)) (node (lf 140202699612375) (lf 8560036935707285307424) (lf 140202699612375) (lf 140202699612375)) (lf 3162383)) (node (node (lf 87971266199692) (lf 16912449656) (lf 87971266199692) (lf 87971266199692)) (node (lf 4899528773) (lf 1022407284762116108) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 17181491270) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3293511)) (node (node (lf 3020251171) (lf 1026919677798301748) (lf 3020251171) (lf 3020251171)) (node (lf 114912858300559) (lf 1022421580024102948) (lf 114912858300559) (lf 114912858300559)) (lf 7584211023) (lf 3424627)))) (node (node (node (node (lf 286739) (lf 3408255) (lf 286739) (lf 286739)) (node (lf 90673421238057828838834188) (lf 1026919677798547508) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843434513) (lf 15235153968) (lf 62127843434513) (lf 62127843434513)) (lf 974931)) (node (node (lf 9887652990688889487364) (lf 1144052852273938439) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 99517816152213) (lf 918836586618650682) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769429) (lf 6493974567954688507918) (lf 66526963769429) (lf 66526963769429)) (lf 2089087)) (node (node (lf 118207768879251) (lf 119860592590926) (lf 118207768879251) (lf 118207768879251)) (node (lf 17047216314) (lf 1035953265466703956) (lf 17047216314) (lf 17047216314)) (node (lf 141302345490641) (lf 1153043561135718432) (lf 141302345490641) (lf 141302345490641)) (lf 3178785)) (node (node (lf 11476967587) (lf 1035922479140749356) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 140752723230734) (lf 1663051) (lf 1663051)) (lf 909421) (lf 3424599))) (node (node (node (lf 303109) (lf 1089656) (lf 303109) (lf 303109)) (node (lf 8707655931444491223180) (lf 98964100481076) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229322191048) (lf 1022431477910601798) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1859763)) (node (node (lf 2214731791) (lf 102266661453876) (lf 2214731791) (lf 2214731791)) (node (lf 65425170161703) (lf 1026922977675739194) (lf 65425170161703) (lf 65425170161703)) (node (lf 12765696389844702937114) (lf 1153009475469443092) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 9445881521099197104318)) (node (node (lf 10805780631) (lf 125358687682646) (lf 10805780631) (lf 10805780631)) (node (lf 8338874188302428700867) (lf 1026940569861783642) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811043) (lf 17181229094) (lf 811043) (lf 811043)) (lf 3375405)) (node (node (lf 8412490009117514285188) (lf 8265069181109560524844) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14698504331) (lf 1022421579084578838) (lf 14698504331) (lf 14698504331)) (lf 1958091) (lf 3375457))) (node (node (node (lf 335879) (lf 112159112134710) (lf 335879) (lf 335879)) (node (lf 1071961176731369638) (lf 112158239719478) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 48933972254741) (lf 15235530846) (lf 48933972254741) (lf 48933972254741)) (lf 7986798647)) (node (node (lf 11879587985) (lf 14630469686) (lf 11879587985) (lf 11879587985)) (node (lf 105016045559963) (lf 981896877006602316) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909938767) (lf 8191246163922941165590) (lf 52232909938767) (lf 52232909938767)) (lf 3383707)) (node (node (lf 14698373275) (lf 138553498501216) (lf 14698373275) (lf 14698373275)) (node (lf 98530627489893313900199942) (lf 1135033558256975974) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8707908163813707907236) (lf 17181409340) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3350935)) (node (node (lf 335909) (lf 1008900882047959084) (lf 335909) (lf 335909)) (node (lf 8707800064226900869260) (lf 1022420480244023328) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8389500973) (lf 3391851))) (node (node (node (lf 1812045835) (lf 1144026463994478597) (lf 1812045835) (lf 1812045835)) (node (lf 3959840803) (lf 119854821228598) (lf 3959840803) (lf 3959840803)) (node (lf 103367511405016791359471638) (lf 6493974566855176880140) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2056411)) (node (node (lf 14161207443) (lf 12483231802) (lf 14161207443) (lf 14161207443)) (node (lf 103916399665325) (lf 8412724217184495861838) (lf 103916399665325) (lf 103916399665325)) (node (lf 1008928926708973774) (lf 1153018272367902752) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3326223)) (node (node (lf 103364831641740) (lf 6862999537914772619308) (lf 103364831641740) (lf 103364831641740)) (node (lf 5436416069) (lf 1022425976460066828) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642343) (lf 1153040265822011472) (lf 66528037642343) (lf 66528037642343)) (lf 3457357)) (node (node (lf 1417387) (lf 1144013269854765108) (lf 1417387) (lf 1417387)) (node (lf 122609439695047) (lf 15235055652) (lf 122609439695047) (lf 122609439695047)) (lf 17114718439) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 103915460059301) (lf 8412697181293080428596) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843418129) (lf 1022431477239513148) (lf 62127843418129) (lf 62127843418129)) (lf 13651140118577370775602)) (node (node (lf 11610988683) (lf 112161729380396) (lf 11610988683) (lf 11610988683)) (node (lf 1098981675319574676) (lf 927843785873408058) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 103972048137830297584074776) (lf 7305658328797149446158) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 14093884496544902529086)) (node (node (lf 1253401) (lf 13825409102) (lf 1253401) (lf 1253401)) (node (lf 516129) (lf 126451891093588) (lf 516129) (lf 516129)) (node (lf 123709622460577) (lf 1153024869706203172) (lf 123709622460577) (lf 123709622460577)) (lf 3359011)) (node (node (lf 1351717) (lf 837764094328520748) (lf 1351717) (lf 1351717)) (node (lf 6107553867) (lf 1022405086275698708) (lf 6107553867) (lf 6107553867)) (lf 909411) (lf 3227993))) (node (node (node (lf 1351813) (lf 810742494416699397) (lf 1351813) (lf 1351813)) (node (lf 12819243179) (lf 918836583665713206) (lf 12819243179) (lf 12819243179)) (node (lf 1008921229187940496) (lf 1044959921408114758) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16980549813)) (node (node (lf 3288473613) (lf 117659824472116) (lf 3288473613) (lf 3288473613)) (node (lf 991285) (lf 1144016568390189114) (lf 991285) (lf 991285)) (node (lf 1126021967331868874) (lf 1153024868632461332) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 17249059068)) (node (node (lf 14563942553) (lf 138552827412566) (lf 14563942553) (lf 14563942553)) (node (lf 55531042086981) (lf 1144034160576233562) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859747) (lf 1153035865627951152) (lf 1859747) (lf 1859747)) (lf 3162419)) (node (node (lf 1368103) (lf 9371873825534146887724) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 15234940950) (lf 59928820162629) (lf 59928820162629)) (lf 2056395) (lf 3375461))) (node (node (node (lf 79791760605869320014184452) (lf 125353251864630) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1071961176328683662) (lf 113257751363638) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1531270608053633044) (lf 1044959923018727518) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 16577781975)) (node (node (lf 1543675923) (lf 917558) (lf 1543675923) (lf 1543675923)) (node (lf 9224227823600260169882) (lf 1026932872743518284) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12913288357932668993614) (lf 1153040261929697302) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3260681)) (node (node (lf 12684894363) (lf 138553766936676) (lf 12684894363) (lf 12684894363)) (node (lf 118211393151171) (lf 9372081023002843512934) (lf 118211393151171) (lf 118211393151171)) (node (lf 65427989127207) (lf 118760007204926) (lf 65427989127207) (lf 65427989127207)) (lf 3490115)) (node (node (lf 860201) (lf 1144008871808729132) (lf 860201) (lf 860201)) (node (lf 1695823) (lf 1022431475360464928) (lf 1695823) (lf 1695823)) (lf 15906676909) (lf 3375473))) (node (node (node (lf 5033385995) (lf 1035945571099918422) (lf 5033385995) (lf 5033385995)) (node (lf 12148170915) (lf 125352379449398) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881943) (lf 1153024868095590412) (lf 122610110881943) (lf 122610110881943)) (lf 1711436586065690684)) (node (node (lf 1220629) (lf 13690896460) (lf 1220629) (lf 1220629)) (node (lf 16980091067) (lf 1026933972792016974) (lf 16980091067) (lf 16980091067)) (node (lf 1144036915530088654) (lf 7305793446681575456800) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3277077)) (node (node (lf 1297089471455625232) (lf 7896017206044386557996) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 7047094345) (lf 1022439170599796748) (lf 7047094345) (lf 7047094345)) (node (lf 62129454227497) (lf 1153049061915164752) (lf 62129454227497) (lf 62129454227497)) (lf 3178833)) (node (node (lf 1400995) (lf 8412553066105004310580) (lf 1400995) (lf 1400995)) (node (lf 8781650092566125297862) (lf 1022421580158320678) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2089199) (lf 3473785)))) (node (node (node (node (lf 1335435) (lf 1089590) (lf 1335435) (lf 1335435)) (node (lf 103915728511117) (lf 8412724202890844700724) (lf 103915728511117) (lf 103915728511117)) (node (lf 101553901283135817486237712) (lf 1022431477373730878) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2007251)) (node (node (lf 7527046280383705464964) (lf 119858310889516) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228309043) (lf 8412679170193105797178) (lf 4228309043) (lf 4228309043)) (node (lf 123159866687640) (lf 1153035863346249742) (lf 123159866687640) (lf 123159866687640)) (lf 141304358953151)) (node (node (lf 5972893719) (lf 14630469716) (lf 5972893719) (lf 5972893719)) (node (lf 4094042145) (lf 981902374564741206) (lf 4094042145) (lf 4094042145)) (node (lf 1013431976446263456) (lf 17181212708) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3260709)) (node (node (lf 88253503491431971867082756) (lf 7600977387255553949740) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893214411) (lf 1022431474555158548) (lf 13893214411) (lf 13893214411)) (lf 811051) (lf 3391835))) (node (node (node (lf 188423) (lf 837768495797583924) (lf 188423) (lf 188423)) (node (lf 16040468647) (lf 1026922976333217846) (lf 16040468647) (lf 16040468647)) (node (lf 6107619411) (lf 1022439175163199568) (lf 6107619411) (lf 6107619411)) (lf 8523817079)) (node (node (lf 5436219409) (lf 12080513076) (lf 5436219409) (lf 5436219409)) (node (lf 1531963) (lf 963882476215369804) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 1153035863748902932) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249042656)) (node (node (lf 1270046982567772170) (lf 126458467762266) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 125907840344261) (lf 1035951067651424352) (lf 125907840344261) (lf 125907840344261)) (node (lf 13134568226422340206660) (lf 127555160834096) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3424565)) (node (node (lf 15503515811) (lf 8043744281021662281772) (lf 15503515811) (lf 15503515811)) (node (lf 12249124496039062568972) (lf 1022407285701640218) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 7584194661) (lf 3506533))) (node (node (node (lf 1253521) (lf 139647037456438) (lf 1253521) (lf 1253521)) (node (lf 7583703057) (lf 8053751862) (lf 7583703057) (lf 7583703057)) (node (lf 65427317923927) (lf 7674485122781442850828) (lf 65427317923927) (lf 65427317923927)) (lf 8121032793)) (node (node (lf 3422740499) (lf 112162668904506) (lf 3422740499) (lf 3422740499)) (node (lf 8389107771) (lf 112158240014412) (lf 8389107771) (lf 8389107771)) (node (lf 123710025162959) (lf 1153035864151556122) (lf 123710025162959) (lf 123710025162959)) (lf 3195149)) (node (node (lf 10805747853) (lf 139653412798566) (lf 10805747853) (lf 10805747853)) (node (lf 8486466154191170060422) (lf 1022395190134030348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608413863) (lf 1153035866970128452) (lf 128108608413863) (lf 128108608413863)) (lf 3162439)) (node (node (lf 11879653541) (lf 918833285130797108) (lf 11879653541) (lf 11879653541)) (node (lf 52232238784527) (lf 1044959918857977888) (lf 52232238784527) (lf 52232238784527)) (lf 1135037413527748780) (lf 3482023))) (node (node (node (lf 13624254603) (lf 1144037459110920199) (lf 13624254603) (lf 13624254603)) (node (lf 837768498751226002) (lf 1144040757645852726) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9076798002144061571222) (lf 122055186694156) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 208915598770236)) (node (node (lf 10182981044251920580612) (lf 125358016593996) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16980091053) (lf 113257751642190) (lf 16980091053) (lf 16980091053)) (node (lf 53332689952801) (lf 1153030366995988512) (lf 53332689952801) (lf 53332689952801)) (lf 3227927)) (node (node (lf 2617548835) (lf 9297969755648862617644) (lf 2617548835) (lf 2617548835)) (node (lf 14564270279) (lf 1022405085873045518) (lf 14564270279) (lf 14564270279)) (node (lf 108807456308923179341512744) (lf 1153049062452035672) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342673)) (node (node (lf 12550758539) (lf 8043699249423435006004) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125265038) (lf 15235072038) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129722499121) (lf 3391869))))) (node (node (node (node (node (lf 155659) (lf 3539325) (lf 155659) (lf 155659)) (node (lf 90671650296583557193433100) (lf 8043708256622689763380) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535523155985) (lf 1022425978875985968) (lf 44535523155985) (lf 44535523155985)) (lf 13577312605488242360368)) (node (node (lf 7453250302387237781643) (lf 139647037456496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3557072917) (lf 7600977394952135344186) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348821) (lf 6124994650483552600078) (lf 53332287348821) (lf 53332287348821)) (lf 1153060609606975676)) (node (node (lf 10256632912558071889926) (lf 139651667968076) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8523341879) (lf 1035945568885194836) (lf 8523341879) (lf 8523341879)) (node (lf 123710025179345) (lf 122056528871456) (lf 123710025179345) (lf 123710025179345)) (lf 3195163)) (node (node (lf 3422904355) (lf 963864884029079596) (lf 3422904355) (lf 3422904355)) (node (lf 14564335817) (lf 1022435872199081998) (lf 14564335817) (lf 14564335817)) (lf 1049465172316979368) (lf 3490133))) (node (node (node (lf 7158066364012550996100) (lf 14630821978) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812884109) (lf 9371972909123995729972) (lf 130304812884109) (lf 130304812884109)) (node (lf 123709085573265) (lf 1022431477776384068) (lf 123709085573265) (lf 123709085573265)) (lf 2056403)) (node (node (lf 927820697673220230) (lf 138550008840236) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3691307031) (lf 9371927876426256826426) (lf 3691307031) (lf 3691307031)) (node (lf 52232909840411) (lf 5903633724897170210836) (lf 52232909840411) (lf 52232909840411)) (lf 9445881521099734106334)) (node (node (lf 5972959257) (lf 17046683732) (lf 5972959257) (lf 5972959257)) (node (lf 13356277955) (lf 1035945570093285462) (lf 13356277955) (lf 13356277955)) (node (lf 827491) (lf 8191291208715307974694) (lf 827491) (lf 827491)) (lf 3260711)) (node (node (lf 99517413531813) (lf 918828890037256236) (lf 99517413531813) (lf 99517413531813)) (node (lf 14698537163) (lf 1022407285433204758) (lf 14698537163) (lf 14698537163)) (lf 1941707) (lf 3162463))) (node (node (node (lf 1368199) (lf 102263507337270) (lf 1368199) (lf 1368199)) (node (lf 11476983951) (lf 981896874993221686) (lf 11476983951) (lf 11476983951)) (node (lf 14698569875) (lf 1022439175700070488) (lf 14698569875) (lf 14698569875)) (lf 8523800663)) (node (node (lf 10805715085) (lf 13825065014) (lf 10805715085) (lf 10805715085)) (node (lf 94905178124558541550600218) (lf 8486466156383682871372) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332690001999) (lf 7305658333195195957270) (lf 53332690001999) (lf 53332690001999)) (lf 3416479)) (node (node (lf 14698111123) (lf 125359358771296) (lf 14698111123) (lf 14698111123)) (node (lf 1026932878649892996) (lf 1144039658134306916) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 134705543946405) (lf 1153035866433257532) (lf 134705543946405) (lf 134705543946405)) (lf 3473723)) (node (node (lf 335911) (lf 981879284283686956) (lf 335911) (lf 335911)) (node (lf 130306155323533) (lf 1022407286104293408) (lf 130306155323533) (lf 130306155323533)) (lf 7315693645) (lf 3178857))) (node (node (node (lf 1646761) (lf 1144016568389681159) (lf 1646761) (lf 1646761)) (node (lf 3959857203) (lf 1144031961552699446) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 8191020978444014092300) (lf 52232641372183) (lf 52232641372183)) (lf 1007675)) (node (node (lf 14161191059) (lf 125356808634426) (lf 14161191059) (lf 14161191059)) (node (lf 8389107765) (lf 9298122896727891165262) (lf 8389107765) (lf 8389107765)) (node (lf 140202699612367) (lf 1153012774809681952) (lf 140202699612367) (lf 140202699612367)) (lf 3211535)) (node (node (lf 103364831690900) (lf 17046683768) (lf 103364831690900) (lf 103364831690900)) (node (lf 5436416071) (lf 1022408384273760268) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 1153043563685855302) (lf 1908841) (lf 1908841)) (lf 3342663)) (node (node (lf 3959791659) (lf 1035926877187260468) (lf 3959791659) (lf 3959791659)) (node (lf 122609573945543) (lf 1022425978070679588) (lf 122609573945543) (lf 122609573945543)) (lf 8523735143) (lf 3473779)))) (node (node (node (node (lf 548883) (lf 3441023) (lf 548883) (lf 548883)) (node (lf 90673421238059478307602444) (lf 98963563380788) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 62127843418185) (lf 1044959919931719728) (lf 62127843418185) (lf 62127843418185)) (lf 974899)) (node (node (lf 9887797105876965343236) (lf 98967589650476) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103915996881045) (lf 9371864826031473524794) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426865737) (lf 7674566188674247294990) (lf 66526426865737) (lf 66526426865737)) (lf 69826975096895)) (node (node (lf 83573018345606) (lf 123159127523406) (lf 83573018345606) (lf 83573018345606)) (node (lf 516157) (lf 125351842578516) (lf 516157) (lf 516157)) (node (lf 123710025113761) (lf 1153049058693939232) (lf 123710025113761) (lf 123710025113761)) (lf 3211553)) (node (node (lf 12013838499) (lf 94566053494828) (lf 12013838499) (lf 12013838499)) (node (lf 5302231115) (lf 140754333843470) (lf 5302231115) (lf 5302231115)) (lf 893027) (lf 3490135))) (node (node (node (lf 565253) (lf 983047) (lf 565253) (lf 565253)) (node (lf 8707709976289488486540) (lf 1144013269855240244) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 941365585509941392) (lf 1022435875957178438) (lf 941365585509941392) (lf 941365585509941392)) (lf 1728691)) (node (node (lf 3288473615) (lf 112162266251316) (lf 3288473615) (lf 3288473615)) (node (lf 450613) (lf 9298185936127558189114) (lf 450613) (lf 450613)) (node (lf 12765696388194831515674) (lf 7231862348601457147924) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 9408965512754617893054)) (node (node (lf 14563877015) (lf 126458199326806) (lf 14563877015) (lf 14563877015)) (node (lf 1613893) (lf 1035947769116541018) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 1153024870511509552) (lf 1876195) (lf 1876195)) (lf 3391789)) (node (node (lf 8412526037914533249156) (lf 8412643133699505373228) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8043708269824413548682) (lf 1022425977131155478) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1958059) (lf 3408225))) (node (node (node (lf 204817) (lf 112159246352438) (lf 204817) (lf 204817)) (node (lf 1071953479747289230) (lf 1144026463994478646) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1531272257522516036) (lf 15571116136) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 7986667575)) (node (node (lf 14027071633) (lf 15033172022) (lf 14027071633) (lf 14027071633)) (node (lf 9224227824150620029098) (lf 8412724216084984234060) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451415) (lf 1153030366324899862) (lf 69825364451415) (lf 69825364451415)) (lf 3178761)) (node (node (lf 981886983751221386) (lf 139653010145376) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 98531217785703672605851654) (lf 1144040757645934694) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003056068993060733092) (lf 1153043563014766652) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3522881)) (node (node (lf 7046766629) (lf 9371954890327439704108) (lf 7046766629) (lf 7046766629)) (node (lf 1062963875027697804) (lf 1022421579755667488) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 7315497005) (lf 3457387))) (node (node (node (lf 2885787659) (lf 1144026463994478599) (lf 2885787659) (lf 2885787659)) (node (lf 3959840787) (lf 1135026961187029046) (lf 3959840787) (lf 3959840787)) (node (lf 119311441748167) (lf 7674566187574735667212) (lf 119311441748167) (lf 119311441748167)) (lf 2056379)) (node (node (lf 12013756563) (lf 138550948364346) (lf 12013756563) (lf 12013756563)) (node (lf 12685107381) (lf 1008919574282502222) (lf 12685107381) (lf 12685107381)) (node (lf 1144037465621479638) (lf 103364830920736) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3178773)) (node (node (lf 1318945) (lf 7527082324569524437036) (lf 1318945) (lf 1318945)) (node (lf 5973286981) (lf 1022431474018287628) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243913) (lf 122059750096976) (lf 62129454243913) (lf 62129454243913)) (lf 3490125)) (node (node (lf 11611234467) (lf 7600896326860307644468) (lf 11611234467) (lf 11611234467)) (node (lf 122609439694991) (lf 1022439172210409508) (lf 122609439694991) (lf 122609439694991)) (lf 16040911055) (lf 3408249)))) (node (node (node (node (lf 1138823) (lf 12080021509) (lf 1138823) (lf 1138823)) (node (lf 95119232770189) (lf 8486484157588052852788) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192777) (lf 12617277500) (lf 62128917192777) (lf 62128917192777)) (lf 2023669)) (node (node (lf 13758472331) (lf 113261241024556) (lf 13758472331) (lf 13758472331)) (node (lf 1098977826827436180) (lf 963872580610719802) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709622509721) (lf 1153018271159943182) (lf 123709622509721) (lf 123709622509721)) (lf 14093884496544902398014)) (node (node (lf 1677910037) (lf 138552290541646) (lf 1677910037) (lf 1677910037)) (node (lf 4228259873) (lf 8053981268) (lf 4228259873) (lf 4228259873)) (node (lf 141302345441441) (lf 107763145932836) (lf 141302345441441) (lf 141302345441441)) (lf 3424547)) (node (node (lf 55528894275619) (lf 837764096744439852) (lf 55528894275619) (lf 55528894275619)) (node (lf 5302214667) (lf 1022407285298987028) (lf 5302214667) (lf 5302214667)) (lf 909387) (lf 3277145))) (node (node (node (lf 1613957) (lf 94566925910060) (lf 1613957) (lf 1613957)) (node (lf 11879669903) (lf 927843783054671926) (lf 11879669903) (lf 11879669903)) (node (lf 1728595) (lf 140752723689542) (lf 1728595) (lf 1728595)) (lf 16443547829)) (node (node (lf 5435957261) (lf 119858847760436) (lf 5435957261) (lf 5435957261)) (node (lf 8120606761) (lf 9372080998813587701818) (lf 8120606761) (lf 8120606761)) (node (lf 1126021967331868826) (lf 8191246162823429537812) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 141304291885280)) (node (node (lf 1269787) (lf 139652339056726) (lf 1269787) (lf 1269787)) (node (lf 97926090784102505085681668) (lf 8486529217773582450784) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 118759067680816) (lf 1876069) (lf 1876069)) (lf 3277107)) (node (node (lf 10846928731713944436742) (lf 963864884029325356) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 44535388872717) (lf 1022439171270885398) (lf 44535388872717) (lf 44535388872717)) (lf 1663147) (lf 3391845))) (node (node (node (lf 1253511) (lf 125353386082358) (lf 1253511) (lf 1253511)) (node (lf 1450033) (lf 1144027563506122806) (lf 1450033) (lf 1450033)) (node (lf 1531272257522401300) (lf 140753059471464) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 66528440295513)) (node (node (lf 1812111379) (lf 983094) (lf 1812111379) (lf 1812111379)) (node (lf 1548349) (lf 1026932873280389196) (lf 1548349) (lf 1548349)) (node (lf 123710025195735) (lf 17181098006) (lf 123710025195735) (lf 123710025195735)) (lf 3293449)) (node (node (lf 10403094669) (lf 139653278580836) (lf 10403094669) (lf 10403094669)) (node (lf 127008023109831) (lf 139646433427568) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273252903) (lf 127556100358206) (lf 57731273252903) (lf 57731273252903)) (lf 3195205)) (node (node (lf 11342766245) (lf 1144008871808794668) (lf 11342766245) (lf 11342766245)) (node (lf 52232238784583) (lf 1022435873407041568) (lf 52232238784583) (lf 52232238784583)) (lf 16980484301) (lf 3408241))) (node (node (node (lf 9597722763) (lf 117656670634070) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 1144039658134208566) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 1153030365653811212) (lf 119311441649815) (lf 119311441649815)) (lf 208915598884924)) (node (node (lf 46732801122323) (lf 117661435084876) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685058221) (lf 9298185947122674466894) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 8560172043696106668064) (lf 1843297) (lf 1843297)) (lf 3326229)) (node (node (lf 15100813465) (lf 8043591158634331406380) (lf 15100813465) (lf 15100813465)) (node (lf 7047159881) (lf 1044959917515800588) (lf 7047159881) (lf 7047159881)) (node (lf 66527500738633) (lf 122060286967896) (lf 66527500738633) (lf 66527500738633)) (lf 3211601)) (node (node (lf 1532075) (lf 9297996781644673400884) (lf 1532075) (lf 1532075)) (node (lf 8191291231262545068174) (lf 1022424878693253158) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1958095) (lf 3187075)))) (node (node (node (node (lf 1597579) (lf 442375) (lf 1597579) (lf 1597579)) (node (lf 130304812916909) (lf 8486529193584326639668) (lf 130304812916909) (lf 130304812916909)) (node (lf 101553901350691461298454544) (lf 1044959920871243838) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2007219)) (node (node (lf 1171471) (lf 125355869110316) (lf 1171471) (lf 1171471)) (node (lf 3691405351) (lf 963872582355566650) (lf 3691405351) (lf 3691405351)) (node (lf 119311374549144) (lf 122055320911886) (lf 119311374549144) (lf 119311374549144)) (lf 141304358887615)) (node (node (lf 2214797333) (lf 15033172052) (lf 2214797333) (lf 2214797333)) (node (lf 401441) (lf 8486529212276024311894) (lf 401441) (lf 401441)) (node (lf 1153045214564909216) (lf 1153049058962374692) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3309861)) (node (node (lf 88255274414891845003001860) (lf 918828887621337132) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980291) (lf 1022435872601735188) (lf 13758980291) (lf 13758980291)) (lf 614443) (lf 3440987))) (node (node (node (lf 319495) (lf 927840484519739399) (lf 319495) (lf 319495)) (node (lf 12819243151) (lf 1035930175722176566) (lf 12819243151) (lf 12819243151)) (node (lf 14698602707) (lf 1044959922079203408) (lf 14698602707) (lf 14698602707)) (lf 8121147495)) (node (node (lf 9731956877) (lf 12080578612) (lf 9731956877) (lf 9731956877)) (node (lf 34638710399003) (lf 1026932871938080844) (lf 34638710399003) (lf 34638710399003)) (node (lf 1826911) (lf 1153040261795479572) (lf 1826911) (lf 1826911)) (lf 3162371)) (node (node (lf 1270064574753816586) (lf 14630649946) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 918844288368394372) (lf 123153356292192) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13134568226422340206628) (lf 17181311024) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3473717)) (node (node (lf 1035920284480454790) (lf 8265105209906579554348) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724082885) (lf 1022425977399590938) (lf 114912724082885) (lf 114912724082885)) (lf 8389533805) (lf 3359079))) (node (node (node (lf 1384593) (lf 927843783054671879) (lf 1384593) (lf 1384593)) (node (lf 11879686313) (lf 139646433132598) (lf 11879686313) (lf 11879686313)) (node (lf 52232775720983) (lf 1152999579327774732) (lf 52232775720983) (lf 52232775720983)) (lf 1693419988264484952)) (node (node (lf 3422773267) (lf 12482936890) (lf 3422773267) (lf 3422773267)) (node (lf 33539064504365) (lf 1144026463994773580) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862871) (lf 17181130778) (lf 140202833862871) (lf 140202833862871)) (lf 3244301)) (node (node (lf 12684894357) (lf 983152) (lf 12684894357) (lf 12684894357)) (node (lf 8486466157489772093574) (lf 1022398488668962828) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407143297191) (lf 17181474884) (lf 131407143297191) (lf 131407143297191)) (lf 3211591)) (node (node (lf 15637749925) (lf 98961684086836) (lf 15637749925) (lf 15637749925)) (node (lf 52232104501263) (lf 140752723378208) (lf 52232104501263) (lf 52232104501263)) (lf 1957999) (lf 3539313))) (node (node (node (lf 10403045515) (lf 1035953267547095140) (lf 10403045515) (lf 10403045515)) (node (lf 1482805) (lf 8053981238) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 17181016076) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141304224719037)) (node (node (lf 12147925139) (lf 126457528238156) (lf 12147925139) (lf 12147925139)) (node (lf 1135011022429913260) (lf 1135020364117442638) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332287299617) (lf 114359947362336) (lf 53332287299617) (lf 53332287299617)) (lf 3277079)) (node (node (lf 2885984291) (lf 9371756731943835041836) (lf 2885984291) (lf 2885984291)) (node (lf 15638012103) (lf 1022407284896333838) (lf 15638012103) (lf 15638012103)) (node (lf 108807751488355205353373736) (lf 17181687902) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3375445)) (node (node (lf 1417261) (lf 8265060178308352278580) (lf 1417261) (lf 1417261)) (node (lf 8781650092016033906830) (lf 1022439172344627238) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129454063665) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p21563 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x43a2a5c52f0a95153e297854e8ac714c42b145618a6215820d5c035035506ce01a81b2835f00d40d741b1806a06c21a0c03706810cfe01b833e868b00dc1a24343806e0d0a1a3c037068d0b3e33782ce85a319bc16842d38cde0b4a6ccc6611b311536297854c8aa314bc2a8468b8cd21a2a344c6690d111a1633486848d0719a43414e8980863a2200dc035003538de3368e368d7f1afc0094e93863e343a748c3671cd13a3e02a80fb0de21b42746c4410886009a043c5b30b62021c6fa4e8b99e20c7c6974e89818a0f9404043e387c60cac1ad40818102029a743c5c903360822742c94d098a250a72ec01f0752397200dc059003606ba712c6611c4920266c487b48e83198440446cd8d9a1d02711c5c50cc2388a741c5c50ceb198433a4e818e7e1cce3ee87329cff0e546c54e7d806600d45cc8e7b850e2f8a6e6c705027919de3308676842308442dc48098cea37344044e79899e1a4a712ce250e8139de23786309ceb079c16d8e409ce71ee43f987309b6736cc30a4e7183362f8a737c1c31801398673080549cdb015473080928f371e6c40587ad0a0139ae6e883b88f771f743dd46c180761b02369c7eb0da60152734c41f1ca7394c02a4e5580aa39540ce4e678f721fcc4004e658f221be63fb86f88fc71ffc3f186149cb305d472c86fc8de31fe43784e6380aa0234730ce570da1397e06a81088dbb04bc087414382861b7272ec35d07fd1f963f987e50c291e563f587949cb71c34372c7f70dc939663f587108eef1ddc72bc7f90db9395638d86d08dab015436a87969ca71b4c3f587789ca303140344e4f83ce0b8c1634e0f9c1e362a721c66d097212dc2d68e429c9b38dc25d85b9088e11140f98e4b83de009a702c0cf02f601942194d8d85e636323d2c27b04f237ea3a8c66b0bea38123a5c74b0ea21e92716c66b0ca217b43544da99b521e6a6f3c0cd02f51f2e71686a88f1b1fcc3c645a18b4218046f387ca9c931d443a547c58fba1f126e9c6670612374a404c8090e821a5633186950c1e0b0a723c7af0a0539166d687fa9c87188c3574e418cce0c0c6e94e3f887a13042544e3d81a210d471dc06704c11dc640587709c73030c0534e378b6218ac25d4e35869615626fec39d079107f633781fd05a6361c13c827b1bf91c163fb87049b0b1b5402a41fd8cde16dc0fd81fd1b0938ce0ef85889c6310f42354e2f8cde0c2c35646cd8d9a1cb2716c625059d38ae2f186928f9f1f3c2d04e298ca61a9a3fec66f029a12e425b85b70c5e0b52363c6c70ff9389e20286049c4b1b34711c7fb0ce938860fb85b89c3f04dc70ec66f03ee0c2c2fa86af0c4a0b5270dc6710d69386633781f7061617d416786250d5d385e0fb82f30bb6026c1174e1590161e6a34cc6630d31384e2f586989c23192434b47b18cc2202440686cd0d8e1fec3ce8e108d931b243d84e11895a383e2c88672893b121c23544998932019424e44818e5a082a23dc4810c4611ea706c3a9074a009a705c6630ce637642f3464586ae19542b2824b07fd179e33186450bce1a52704c5310bde0d5c32a85649c0f0e746f2467d8b9619f2702c30b0d51380e36687cb0b411e8e36487a29c03172c6d1c4d10cc619cc3fd86cd0f3620246d14dff8ffe1e726fec3ad0756009a6fdc3a3073e009a218c69308621e726fcc2590c0537de2b4855a9beb14cc29a80269be7191c26986929be3200c3b6c7dd0ed937be2eb86889bdb180c6f5c7fd0ffe1f5a360c6c10dca028a6f4cd890fa9379e40587d49bcb176c6e44de38bc6378633186949bbf09643024ddd8a5e18cc2e8854a9bb714bc2ea8dc89bb3373440447c38fe61f0a3e6c7cd0b41375e2d087a10fba1f3a6eac09b0461374e13582c28d27198c3494dd18f36202c3b447c78eba1f1a6e7c79b1b9b202c3fd4dcb81c2040a36ac7d30da90a6e193835a85230a4430f829a82871fe43874141887e12da073c143000e0502072c0e701ca18c26c1c273059d157e298855f0b7133ee0c581ac99ef37242dc866d029d33d667a8cfb06ca33da67ac36b06e233d21f6c3ed1b060d7c1ae83e7064e0f226c1c37906f60f221f6c3ed1b05372633781f10b71371e1ce85b89b8b17d41864dc383da176c1d085b89b83343c2ff8d00995732b43508caa99d733ac3508cec9b7f05440aa82989b7b05740b082988e371fe438d4dbb83ae36ea000c009000206742e4819e9b77011c0c581be9b7301541a686cf0ebb1fdc3ae4db7885201a26dac6690ba218cc342467b9b6a19ec3fd86cd0e821f84161859d0c2936d62c785930c2a0b0c6d9c7e50fe61d126d8c05d09351f463b785a10d921f426d7c5f707fd36b640587409b5736842804da990161eb2218c6c7101910b621680610861365629385c91b29152629785489b4f1bf43f586e89b4b19b41d084ba9b47198c2f583950d261834254474f902a0c84365c6cb0e9d36866c487ac9b3f0cec0134d9d8cda10fc27183a70969366e336843f09c60e9c25e4d998b9a0bac33a4d97901a1d0e3ff87429b2b066c2a04d93880614026c8c3850b11363e331879b0f3a1b3436387fb101a19cc2c686929b1b07c416847cd8ffe1f326c5c665087612a26c4c80b101119e62e682e90cf1361e25d862f05a5361625d8445088e009a6c1c32b06c1160e02e806304c116062c080670b05) (q (ReplayFast.packedGroup 6 0x3dd637886fa9ee717bc2dc4f7183ee3d0a7b7c1cf1b091d4618581f70ea2189416a4f6d8b8e3d22162c26705b20b127b5c1f705a93da61c883bc9ecf18f434b47cb86161f2a7b2c0e902213d8e306859709513d862ec86849ebf18f47a04f5d832a14fa7adc5ef0caa0d5c2b04f598716162a7abc19b0a7d3d5613287e49ea718fc3f24f5183da16e27a7c0b301253d3621d84aa9e9717d418586ae9e930cd42a04f4783520a627a2c2ef04e63c327a1c2ef1b053b0631b8ec09e8319cc6ec86969dff108c1ce85ef1dfd3cfe2e986370a913cf62cd84a89e7701dc0134f398caa159279bc12b021d3cd60d4854a9e6719542b14f0b86ea3c2a798c5290c9a1f923d8c7b10d2d3cbe2b385628de71bcc07d4f2d8e561fea795c06700c6128a24ec43909393ca613582c49e4f04bc0894f258ace152a3e5c5f503ee1f2a791c13509463c86030817a9e3f017421a4f1d84e60a5278dc6530d5d3b361798ecc844b08942dc4f19835217542a84f179d42373c3f845918b2219ca78ac2f10d1507f60a681fc9e270bf43454f1185b6079c1634f0f84e618c2786c1f705a53c2e729841c9e13203436386729e0f17143394f0583e2360a781c43b1b1d3c061d084b49dff0d5c1fa4efd8ca217b43534ef78bb6026c1e74d8f8fba363c254880d1ded3bee3b087789df336242548ef78b2e1a4a77ac56706921582779c7a309553bc66ec86749ddf17c42b0418f831e06aa776c78710093bae24c8d6c9dd30c9c1ac4e959d2a2012773c5c7090e10e4772c335089e0ee4771c76d0f093b862f6865106fa3b7e1c585609dbb17b432885650ac2076c2c54edb9bfe12a276cc3370e9a015276bc5d10c661a0a76ac7db0cbe3b4e3d587ec867b174c19e85489d6717447594ed1866a38fa767c6c70fdd3b360f882d29d97121c723c7dd1c8d3b2636882538e5206da128c25104a607d40df4ec783ee0b3a762cd0f0cba3412761c56b1bab171c6ea4e3f9c7e1fc2760c1a905253afe4068dff0fe13af66e786749d77173433a47dd9bfe1b1c3ee4eb9866a3ade2438eb58872113a085c10b0df21b12759c6330a913ac603f8e389d5f01fc0534ead87221efa755c5f51c513aa62fa86ac9d4f14f4752c44f1d471e1c3de4ea18b9619ca74fcdcf0ce53a761d384b49d3717cc7144e99891a140274bc47109413a5636485009d23175c3414e6d872212a272fc5f309c21a9a72ec1dd0365393e0f085849c9b0e542544e3f889e38d63be879e9c23123432f4e0f88f611e4221810e9bab0cd429e4d878916197a405c1e10b111ffe2f986a68ee71dcc3c6846887ef16b41fb47f99a52155c6b147f7864e0d723f9c4890cbd1fc61c88d8a8c8b17bc32247eb80823a423f4c0291cd91f9e3368e4c8fc3198433d4017802e39723eec6611c1d1f6e3258e348f9719ac3e543ed80920fb23e9c66f1b0d1f3e01e8e5e8f93199c72747bf8cca38fa33cc6610cf11ee62ed8dd48f6f198c70842c78cce0b1a29ec5270a7903ee01580fa8ab314a42ac419f805a067a0cec02d03390ce60178338866f00bc19b409180520242046c0290119023e014808e812700a4049410b807a042a084c03d0211041e01e8106814300ec05040a38076028a0dcc03f037106de01f81b6837700fc0dd40fd805603f21a7c041069d0d460208350869b01041a6435380820d4a34bc6630d2d156e294855a8e5f1ffc39747818ffe1e023d9c7ff0f6d1cae405872a8e2f202c38b46d790161b5a3d5c80b0f7d1e26405878880271f4c00947278fa61c9a38ec7d30e391b863e986e08dd71f4c375477b8fa61dea3b1c7d30ec51b0e3f586c28eb31fac3ac47258fd61c9237ec7eb0df91bce3f586f28ec31fac3b043258f660c923c7c7b30f1d1e1e3d987868edf1ecc3b747a78fba1f3a3ccc7dd0fb506263f981888f071fcc3f8473d8fe61cf23bec7f30f051d6e3f987b88e9b1d343ad47678e9a1e623abc74d0ef91d563a687668db31eac36c47538f561f22394c7ab0e511c7e3d5871e8e731fe43ab47078ff21c1a38ac7f70e2907ae3fb81ea8d7f1fdc35f47378fee1e9a391c7f70e4518563f486148e6b1f9c30a472b8fc21852192c75506491c5e3a9832484e31cdc13847158e6a09c236cc73904e107ae39581ea83131c5c0c446d78e2a062202ac6d900a91b4636b80548d9f1b4402a46c58d9e0152009c6c500251b0e36180129bef0cd42e383bd011208c40ca85408f3b17842948df6896320343ff879d0961384e3318e128587199c16142c58cce0b12164c667059119ce33086728d37198c34d44ad8cca12b2258c665096112a633284a88957199425544af8cca12ba29fc5270a7d1506293854087c701241f140818086020236ec0450db938e60218e389b1b19bc6c64e2f8bea38ba714c66b1c51372e0198dca8537012414d4def8cd237ba6f9c5eb1be5050633681409b0719bc6c14cfb83ae33ea0dfc047037d0d76024835c86c301241b0435b80920d6a1acc04906b10d7e024835e8d5719ac35546a98cd61aa2356c66b0d591a9e33586a68d5f19ac35741ad806a06b225cc66d097112de33684b685ab19bc16a44bd8cda12f225ac66d096912ee33684ba8d0f19a434341938a6a064a196c533065915962988564822301140884113808a044a053c043014d0276018809c820700cc081410f808a) (ReplayFast.packedGroup 6 0x15ac2b68b38a07f36b439d4b93977a0a1c5c94bd18a762f4281ec11902112c1e2978531160e15ac582503b8c4218ac298853308fe11f41f3835aa073315c32e8c4aa06f1a8435d503597b240ce61d84ff18893a9e2e383351d4d40c6260843d095540be2978533068540b6298853308e20d72815c381068140a61538ba4a03f00cc80f502797e20a1c5d1502587020d0a811c38101960f1421a5021863e303a623cbd9063e30325dbcc33188e11845db501f81c601e46fa501d8712406e0688432a0330bf480bc6330d1540560a58147004d404e2f1863d1bc103b631b80ec81df0214077814e8dab1b542494efb86e613e41eb834d1df6106a808c5d50a91403e1938342a01b0df424f500b874e0fea804c31f192d401e38790058de203ea6e5c12b1b95400e0c581aa9f1f10f47c741fb84f207ec16750018aa2077c2a44fff8ba60cec2a84ffd8bb608c27fdc3a109713f3619a8fcc9b1f10ec2688d8e9ff319246f04e47891a391a3edc5290fb504b609681109fef373c2574ff58ce6373c7264ff39b523a627f8c6731d9e197a7f7c4e50d5d3fb67ea86009fd70d2420083f49dab1794294856d1da91eae3d587fa9fd310fc23c4fe786ae195423c4e798c8e39e27f2c5710cbd3f8e72488151bc1135e26b81409fc33ecc29f4fdf860e37827eec5690bc237e27edc4d71e013f667d9865e9da7197c76985589faf37842cc82c29fab1e0c3ec4fd384b208226fcc5c31bf13f462708efc9f9f1eec3d04fcd8a7a0ee47e5c76f0f793f2626d86a69f8f077c0d94fc58bc60c146cb4fc38bc6170420886009f7f079c1614fbd90221eec29f819505253ee631282929b8f371c40847b38f661f5a7dbc5710a793ece3d987ee9ebb1eec7ae4fa7826a033c0bd4f399b12378279ac27701fe0a52775c5690a79371e3cc86029b4b0b8433a46ed887e3692076c5d51e6903ae07680eb0c610f4e1ce85f71f59003e007800707b2028c1a687550dd90f2e1e985a7079536e613c81fb05a51bde1b2832301fa1bdc19b41b98aae06e26a3c5d50a9534e61a1833f0ba6371a682c6f9020d33f624c84a300c63ce42c44cf9805202dc3624c718b5216dc1e747f98c6e1542381c7550e050ff607a8287089a0a5c50643f787ee0ff212dc5ed0d5d044e6bf8fa71d563bf427b87f904b631c40898d011b8213e4682892f9f7e1622089ceab0ff23e9c6388bdf04b6096477e866b09ee17d424c8d0519f2017c02e8589022624ba67cc4f7086610d41ce8fad1f5d31c618f87f884b71fe47d38eab09ee096c63884fd1dd531c66808dc109f20e2c682425b86c61fe412e825b1f4e0e1c1bd838118e20c7c6828cfd19f234e40948041064600bc6dc4d399a0a116c67e4c718ff2096475584f707aa131c261842d0cd617d43538929113618846e147f99d561fe426388cb056224ca3fccc7108223e9c7558d4700ca044c7db838707120dec3fc8d3909f633b23fcc5f50d5a3bf411c87f909f624be6878fb319891fe66be8cd51ac61fe44974fb79a0213ec7db8d6c9a8f31c420883b11f4e3aac27b8d471f6a3404775c4fb1dd53ed606884349a8f13dc6768d3509f610d46d88d3898e33e9c755866b09ee31c47dc84fd09f617d435386ad0c423ef47e184a11a7e017411a8583043a3ed418d8d469f8734e46b680c9046a3ed27dec5f50d4e18843568efd0cd63edc69c8d6d047208d47ce838906f623fc3fc8d7c9f6f019408985f5070e0df469a8d6119a63edc23383fd12153ee627b8ced1f72340427c8fbd1a093f060338fbf80c6126a7decbdf1dfa19ac2fa86ad047208d46738fbd094204bc2c18cc504420a9c2dc88c5073a231a7dec06507160df40898d0f19fa33142ab892f88ce24ba7dcc0c917be3bf433585f50d5a08e411a8ce71f3a10d41c4837b070e343c67e8d050aae116c4974fb59f3a10d2638cfa71f6a05cc6768c7101563edc6494fb59f723ed27ddc107001a06da7dccfb718fe1c246504fb78bea08fc3564fb59f4e3aac27b8ced09f6126469c4fb38cba117c4994f21826a3c847d54fa79f4e3aac27b84991afe35c427c8d789f63168c2d683ce9f4f3aac33584f7019e3e9c2f987ff0c4205ec0328063026a10d41ce8fad1f62098469f4fb184b235e47d7cfaf091a122c4db4faf9376121c4e14fad8bb63d4237bc74d0ded3eae09a84a09f5315a45934fa789ee3812048c06b01221b6c37280a08d8301c43604ded8b7e37b27d2c36b0da53e8e2d385b704553e862ec8f9f8c6a1a2a7cec3c1078e16e27cac5f707f502fe05f8f949f3703bc3184f9988b2126a2a2c54506851c2603587088dcf395c3734f7581f63dd40844f9786ae1622384c0a31f2e1b9a09fc0db027e042437e87089f2f395c0474f8580ee02fc05346959b1236b434a4d978cce182c3d3874710221a52305c60b0c2237846cb82c2835f07740d74ded9bda19ca7b9ce0d1ee527de08c8f8501b61ba437e810892fb27dc16d897c93330b9416c89989f2b01dc04e4f93873a3bda7c8c7810fdd3e3e320848b098211a27c6c58d1bc13e2e321864114c93e2613587e09f0f036c0834f8580e2028a657c02b005e00b46574f8386e630fa3a9cc2f17f6155c624457f8da21d4c2bf47f786f21fda7c0c783101d3dfe10d81ac9efb0ba416e82e712d93dee21c84509ef304b40894f7781f6))) (q (ReplayFast.packedGroup 6 0xe4425750f98e561ed287bcfcf0a8143d6087810105290ca619485b8a1e7168c2d683c896af0ca41a24a71856229c2517ca2f056a2d5a842d08505a543c64eb82b11321367e2e985491b3e152a877c259115143567fc90d5067d43b6194833ea1d7174c257838d0b7143a602a87570835439e35890d0a1bf437c4b350e58266040a76fc49f201a3b7a871c401079543860f08260a183430425a4b458ada2d1286fc2b5056227b286ec43b095d3e467c8865ea1b7034413050d985ea405a86bc33f200340042c48548a1ab3fe403383850356152a868d0d112c9434e2e1820aa1a30ac446c4d918a9636442a850cf870a202a866cfd50cbd432e06182609b3f06946cf4ff98aa240040d54edb860e3fe273cce79087a133c76d880c9ebb15c42de8dc72026095c4088f5d04553ee630b8fb8a19307dc6c1411181c20442863c4df1d55111626d8444a18b18f43248a5ca17b171429f4445875a07bc13a81a1032608e47d190bc875b0eac80a84b70972111c1d68026875711141d584b4a1870e8404d85db07a1430631585b8a17f09cc7664db7885636da85ed0bd0c5e12d285ec4b9096a187422282930342405285dc3191b8f178c2de90130ae2371a85cc2d90b7a42dc3668fbea16f066c83bc1e71fa51e760f685e10ad21e7429f8603036a065412b907704990dfe1bf83589f27108c7c94fdb887e3f6a0d7c5db1ffa06bc11750a1897e1a9a778cf81202537867788de09f7f099c16f8fbe961b15c45864cfd871633f27b9c5311ee5191629886448b6b16d48504f098b7e3c2269cc3791a7101f61b2807c9f2f0dfc7cb4fe38c923f8a0f9c2f703e542562df90948d2b0b6c34a407181b601c272cc0db1cb1416608c8174801f02c4007492f871624ba305c5950c153b2e2608eca9c7f10ec71f4ff98bc63fe238bc37120b1083e08e820e8e1302ac38441b9839206e2296c52b0e2d062629681888daf14b436b43258a560c9280cc5d3203142be06490ae86b70dfc1ad50878712202a7cfc2fb1f3d416e17890869f6f04d482d4e9b8ca63a6a7bfc5bd1f6d1f6e2f487da9d3b07747bf44d989b23a723e7c1170f9d42d601d8ca0a01f0de480750b3870640ba12dc65104b53c6631b8f189dd30de477443e386f60f8a14dc379053533ee01a8cfa9fc70c247f18dd2a14303c4042814e9e133c247fc427784ee4282725cdfb0f4a051416943c39f5a0f0c11647e7813614bc1d087e707a216e40a3814b0676392a7ffc2fd0d1107ce31b81a90f723ffc0f981ef004e09dc07f82988e971d2c16450b18716128a857c1dd04360982856c373017a1b12855c387093d42a62eb868a8abb0d3400580a286b715741ad50a7818a0fac75750a58bee0fe2851c5af0b6e0ffa76ecedd0b0141de2d185af04551c6e38d9076a14309d4013509f8b960e441dc4f0f8cde3c3a84ec27504ee383284dcecd1b9242660a481451be9425e1c783b8a12b096433c90939bd61812848c37b06b5423e49b8919099a2512846c66b0bea1a9c31085b8a11714a42f08e0285a307dc168508989be138448550178ba2405a843cd830c6a42162d4868aa107068c0c94eeb8b7a3baa840c0c11d5d41fe21f84e509693b5632584891da941f66c28797092934e677483271a713e6e72b906081e303c47cd507b80d602ac047425384a61c024fbc17d036d04fe017836d1b0901c603880ad023227dc09f84c31cb141e61be80688287050c04750778e1e05d283ac51102f541ce1a9875500a941c66c2871302e908ce23a8498845308a42d48232a0df1c0c1a85007a00e05d2836c385068541ae1bf835ca0d30e0c24f50678716127a832c06b0141418e1938379067d4186036808e9f43194c2748fa09cb3046472c8108a0bf01ac05580a2a0bb0df41ac46ad8be61ab282dc3870a2a12827d2c0411f49005600a801900d13b6602e8061094501f602083231db101ee03d807d0b71400e23a8f648a8b0e142a241d783ae400a82cc3230aae0d3a7b2c12f1ec9415e1c3851308693e862f986ae9d3713a47a54695860a079c34a42f989d23a6a121c2f91f4108de11b82430b71083e2308108840f081c2c9820ea0ab04bc23a81109d9305f401f8ec8a0a70094010834300ca040a36ec0e90db936c60308db0a0a300bc1b78d84a09f01c4050504d86360c54608504b88c22ee2602c31b063e3012824c07f1be9411e82388f10606236a823c305060e230a822c8ad060a2302820c0ad17093c4e2ec861b1e252c362b68b0c9857045c06a810696230e1c2514adb8f321e82510c53114422c4419a8add144715a456d4a218ae215ac56c83351625287e2978531143e288c2b68a20984f309c615836d187d39be8208e6f17e12e7e093811f173d410e01a803104613ea6036808c9cf714bc29a81ae965302f40578b84945b14bc2988b291f522c8a515ca2d14550a161448a0c85070a145cc8283172d0a161428e7aa083073c0e48be0984f0dd41b88c269cab05f472a4b6f82463982584c0b301762dba583cb07161140b61be902c9df71bfc0844b25973611845c84b158a5e14c458f8b270ae22c92588c52f0a622c5c560cb110ad22c5255fcac3158215ac55f4e65821239942494ab388b63bea558ca2b144628b62b48a2c955b2ac455685691565050e0a18174967719746224b3996722cdc2b88b3a9673) (q (ReplayFast.packedGroup 6 0x1d362f0856d1bf226220dac1b50e4f136c18587fc8e33194c7f441b58b7e19cc40187990f8a0ad40da830b1e0a1c644fe851109c2281c19c8e268e333c1412d8a16836b07c42df85e10ada18fc2ad8603036a095c2fa830b04991c567ed886310c208f2379c5f50d5d196e33a86790cb51b660a68ffa8cb70b5c4c48837107207f22fdc5d50a99129e2fa8f1a84e316fc3394187882a02cc30285970775028e05181859cb605d2005c74b0b7e13dc21d8673100620043fd87330f321df470a88c307620ac46e4800b04e20ae415d8185097e138473f84a910be129c4c9418585760ae415a843b0b7e19cc400877d1b92201c36587fb1c2a200c3cc87c50e661984424898105d2096425384af030a28fc12d83010642050c86985990b3a42546fc80bb0af619640c386c4828701b40598142894f0964174859f0b2e0e5486990951bf202dc2bd90e884e3002c15888c307621d2c2df86730ff6385421d84f704e2387c25f86a10a2214242548597067237b432e8d55062a340a19cc313063e33ca138c5bf0ce61fec70a88010efa200c3cc8733087612bc255859f0b2e0e641ca84bf156609c4174825921a642546fc80b70ae215ec32e841b0eb2113a138c98d0ca23d2a0f5c5d30a91002e15888c30e9616fc33987fb1c2a09c400584bf09c239fc51b400b89ee1c9c15d82b9056a10ec2df86730ff6200c3e28799100206140ff83b1100e1b2c70a877d0f7619ac3308a3f109217b412d830100160ce430186090b2e16542f28d8b03d602ec19082d7094e17ec32d872b04c6037c7608a3d217a401c0c087150e3117ee2278451065e03d478c8291032a42f451e44a79f2627ba19cc43b0b7e19cc3fd88030f8a1e64400818510920aec15c82b50efa37241d886610ae215ec32e8659089e114406b83390b7e129c30285e51555129e2068aaa891f3ddc083433980aa1b443a686d90671002e29882bb05720ad421d85bf0ce61fec40081ff076238543be825d001607ac254838d1f5907ae2df867310021e0c3f9843b0efa200c3cc81eb091e113c228836d0c02179425387a909a9129e06b86f283d7129c2df867310021e0c3f9843b0efa372440187bb0ff6198436280551b0a1b443a686f50e3e17ec32d90e30bca401c0c3852b067207ac22a41878e56380c06f81870e29401e3308527217a1cac0c0819c8bf716fc33988010efa10ec22881eb81ae03ea005c43b1b9216fc33085710af619742fd86c500aa113c3a683390a56002c008839903d6380a36cc52b00221b643954f6b81ae047c8034dc9805600bc22a4aab95560e7451b47598ef21d6419c4727876216fc33987fb1c2a20043be88030f3210ec25784ab0b2e0e5439386410cb2196c6f68601089e09741b691088e4f10ec1d885bf0ce61fec70a84af0b2e0e641ca84ab15660e34400878310061e646e487f31bda1804393865e9b9312fc555472784ba123c88442718562372409b90bf2265061633085290bc215b431f855b0e56061415a82b901be06dc39382709b93230c2ed874b0b7e19cc3fd8e15087612bc255838d097e17d47b58dc8956716fc33988010f06200c3cc87c50ada18fc2ac8ded0c02197c12e8ab2955715c455551098836379626a87370ee92aae2fa866b1bca3eb4298852f155537962fa8de51ed718847a549dd8cd628f4194c52f22123c642ea85f503da0ca2461c74b1ed644bc15888c313ba04dc3a585bf226219ca899c2b5115544c63fd8e150fe212fc70e512f8b7e19cc3fd8e1521f644b615889dd856a27727b5d12d0562230c09b82731ed544b62df86730ff6385421d90fb095612fc1588a3505de3862895c2b111851f9e51a911b147908f61d0866d0bb6026c8618ef70a1a10a478083ad07560d0c31781ef03461f9c116823d032544a680783f4a24f101484b50e78c9e1f92751cea30a811d2e873874b12cd449619a8527072217043dd876d0f4e37542fc83b8a24703d42285121862a33a2794c3031e51447e7e58f68a1c71cdc26a4ff9804a0cec7fc50cd8b861eec39987991efe082c304832f0112438a38dd0cd1bf1067e38d819ea23b167c164511b866a3dfa3fcc3430795114e3fc832f08a544662eb8f9e88a7152c14b856701ea114a3f9c6410fe5396605d8e58a22f01947c8c0630b15114e7c88452a19f17942b885bd066a10147bf87b38f6618023a5d0e707870ac446d41a78e9643ea076cf1901da433c1e14101813604040d351158bda19442b14fb98912114219fc383067d07ce0f99110888b0bdc2fa84db088a0eb435781a11f71410e2ba8375082a048c83e4ffd89b60eb26fdc2f70bb6026c3dc904302d205ac0d481a10a3203fc77b83cb073e37ec02d834282030bdc0bb8101220516be1ca84ae834f176c2d78fb11ffa410c0d38db6a227136c72143c383da44442ed81ed0a5e3c640d483c2a22314bc2ea8f1906524422887c1f5037a064a0fcc5b501e216e40fc814e87670ecc302510d89b63fea885c4290685442678c80ed070a0cfa883c7431e21008e011814e91df23bc16d88a69e8f18dc7a34f558c863d52882c0c9013908c60ab8230a207026c0b64f0585da3c12713c5e51c4d44062b6860285a30c2c1684b518ae22d4287fc62309793dae1858f6aa1ef0cd487b90fb887643ea87ed0fd12d137de3dd876d1bed43f612190dea1f7) (ReplayFast.packedGroup 6 0xea4221827721a91e7615888908e3717842b6863f0e35154631985d10aa10ca619487768e0f123488d85710e0e1eec30687f50cbd0ca636c848d056210ec38388d1065244ca3bbc00b0eeb0ac446747598806130c3a6c79b0fe11d2e01b80350aa11c9e15888c48e330c2c864471585622342383c3351d4a446a194c66b06511bee6d487f08de7130c73f46c18ace3d6a34ec43b1da119ee21c8fb88cb70e841e7464f829a3d1231dc5291ea507ce0f9844e80171d2c338800b0d6918461e7910b07a1152616e8661060609ac327867a89af16c431842c784d60b1a253c3011d8d09de13b863088a7167430882c2858f10e416344458d7e1b6a1a1c4cd1cfd07ce2b3832f0a91078e3608774836b0484228400b8016061e1dd895e81db391433c400b8e96002c0c380ed0606235a076c2dd0b7e19d43fd8dad1c2a200407684bf09be136c46b82dd0cc209ac720859d0b3e362c58e843921cd03b616e85bf0cea1fec6d681e301da235c16e8f2903e604dc21c9113094e2c72076c25b05ba16fc33a88030f321fec40386cb10021df43e287330f7619ac330843b1b9207cc42c8a7b0bea1784357863b0fc2099c4f580ed131e079c12c90d3041242548458321039a049405b8391036903b653d80ed05ee1e7453a41f384d61f8431d86f283c7235c0f1869f0d3a0b742df86750ff636b47948e41026e16644a0826b0b7e19d440187991002198425c84b709ae0e9c21b87e11e62193c0f98ae5164e21e443b84051ffa18040de8f2e858f193c3f041f3a21a135c56441e38d3e0b742df867510061fec6d688010efa1db43dd843b11ae09ac73a8f291c821f84452813703c6193c0f982c5855e22fa0f9c82d105e20c421d8dc90cd613dc6fd81f31206254c19a8dd5213e1154821844e833f197c2258f7e8327011c0248564830f002c3a582dd0b7e19d440087830ff60ac470a81870326067c16282dd0b7e19d415888030f32096c44888d304b208f62f091008327061c3a5800b05ba16fc33a88010f06064c181823d033f067c26d88cc833f096c2fa819f0d5d08f618182dd0b7e19d43fd8e15047a0b1625f84e11cfe231a11ec25b0de60c0c16e85bf0cea20043c1819f8ca6234c0cf88ca8327061c3a5800b05ba064c158823d0a12137c26d8a610912350c15a82f713c508f62fa825b05ba16fc33a8803056220043c187bb0cd61abc311865303da08f41628f010df6292c76a8a44858b29ac0cf8a60847b0b742df867510021e0c40187fb1b5a0ac412d86af0ca61eec1d8911b119a444c2228137058a08f20c9c1870e96002c16e85bf0cea1fec70a88030f7610ec2298192847b27844f3819f8ada1fca0c9c66b0bea07b432d8e7f097e133435786531195061e3a5800b0d421a7c11e830109ee067c1588187119a0b742df86750ff636b4400878310061e643e287330cd61c640c985710fe60b1c0f382591e22433409b84d714890b1e4c18fdb130d061e18084f70562061c4484193858e260c426884f1496079c12c83ad058608240fa81bd04c606540c942c787423fec09b82c70f92078c4c585d32181067e1808342830f0b742df86750ff636b47df88030f76446c16e85bf0cea201c36587fb1b5a200c3cc87330eda079c12c82c3064208240c382b9057609b40cf434385ba10ec22985bf0cea1fec6d688070d9620043be88030e66224440f81e704b23c448698fbf06420ae415d80b302ea3dac389845120a2115211ec69f0e96002c16e85bf0cea200c3dd834305621b6411e911b076244cc222c1ed0cd6444442b8855088908f6462881d104208f237dc6fb0e0e3e4c1d38a490baa4302383c85310a208f452046fb8ae23dfc3f9832f218629046ce8a448db30ac446643438d3e19ac3a582dd060210ec22985bf0cea1fec70a88030f7607b432d8343026e44cc410881d03e637ec46890cf1189196e410881d118e3e4c462911b11a207cc89944538c863e22005c00b08a6257a2d7c6fb0e0e04f2229c00b07770ac446a4343887616ba0d2c5cb07220eea005c74b0016069447641b584b2167c2cb839b21a637e4302808f06ea39820d2c7270b7e0d0c185867310061fec3cc8e15034a29b421d845304b6387409b81b521f62932229c4bf09c239fc52a4447a24234c20d2c2af03490d0e185834311ad10a63bb841a86870abc78288be836b19ac4c78a7b1fba17d40fb8f4b1c3a29d4310813721d506960fb8f43117d002e3a5800b056a0ac40d281b51476136c7ed8f011ff61874311862b088e0d0c335884b108e276c4c08a390cf220043c187f30ace15c42b68a3d147e174c6cf85490bda3bbc0418d388687136c780862f086e18741d585db0742430c77b8715006e10a43208489047a0d0c41e81a908a506d60d282b1056a16fc0da86d91006196a36cc1a50db20ad415881b50e9a1a843ac47a98bc215b431f855a8eb33dc44f141b5836a1b6626d86d8836b0c2c78289e2834b0ac415a85bf036a1d64339880310021eec3e287990f061ea426d8719147e136c425884713b61f9c1d68275034a443a3d4c1b5056228ea3acc5bf0eb2200c33947598f7628d44ed911b13b906d62df81b50ce6200c39387588e3317842b6863f0ab237e432f87f30692121438c89868eb31e6415885bf0e9a1384523898914a60964713474d8f321d34185825b14d5)))) (q (q (ReplayFast.packedGroup 6 0x259c58986370c2e1dac3b88acd066a10446af879d1ae11dc678388030eda1eec27b85c5108e10b44818335082237547968d5d0ace15a4807856115f11dae56e8203162617144b3861715fa2cac5688847066a2bbc89385e5080a0e3c3b587690eb61dc46ea85670ad22cc459e4afd92ce185c72f8add04062c4c2e28afd15d22b342f28405071e0cd484b876b0ed21d6c3b88dd50ace15a45978b319dfa158425f8dc295fb3d444b34add84062c4c2e289670c2e2b74598882b10061db4417884715fa3cb47a88b3e905f18d47f9482b9e0e2c4a101c95f08762c4c2e28661105e20ac48183351b9e3c1c40188010f761db4892877d1eda375484f8f6900e6115422785750ae610541018b6f01191b56400877d10061db43dd843b0b8a198419a91251eda37547b48455089e05fc2ba85730406048c0ce86d509293fe62b48efe9feb10ec2618ff4962718dc58989529fe7002c35e41018bb604027f8c1371b9f43ec6e78ea0820304043f34dcd897e3c026c5c43b10021fec3be8e1508a23d346c580d701f601d46e686ee9ea3187430b84db1ea23f22534c2b114d12c4e31b87148f5718fc2df856d1fe11ea62df87a90f5619ca587c5eb09a21a4a586cb0f162e15ac5894ac1961a2b027f7c57112493fb6346800a9fd315b42b48b489fc734fc72e8d1c9fbf1fc47e78f6c9fb317cc1fa4fd786fa0d727eac3a709ce12d27ddc0cd04c1387e12c8e1e9f7313243238e2a9f6718f43494fad898a3c0a132c2650fc53e463248fde9cab070c72a46fd8dfa1c947dd4e5b815a416472d904e9f1b03241304f899baa0cd488f4f7f8876113a7bbc9c51fb6272a7bac00b0d6d3dce009870b02793dae85e8e671e0d03b60768e748a9310f42a44f5d9bba075c2b14b378a5e2cda51bc62d146d201e84488069eaf174c7fc400f86ce003a794c5c91ead1f4e17a814d05a6187c79487d29d9300b47644f538b8e3cb27a8c5ad09693d2e2ec8ffe8ac319442b04f4988020f3a7a1c4db1e0137163538dc50d553cf621185208e430bec3904f398d623b5a771cee307793b5624687e31da911b6020803d08d93b3e7678f069e6315c4784498d8c6a0bec4c64f2d866a3cb2797c56b1d863ecc7084ecf8ad63b3a13bc38f04ed3cb620190969e53169c3454f1b8b7a3c662b88fe51faa3c22777c5e10ada3bba0f9c1f30f3d3c262f2840b0c013bfe2f086009d9f3b3c70841f38ba218cc246877d0f0607ca77ac32f0ace3aca777cfed1c213b5639587ef0efe07ce0f98e109c4f03547ba4e1f8b82389a1a0c6551c3d0c9e19383409da3102c3024ec18822170430249a98b8226a2732c11d1cc93afe2d683d08e4318d434346d58ece1c82207c40f082a1b5275dcf5d14192ae6205841115710ea633483a89d3f122c2804e61861a0932722c4c51cd91f6e2b687da9c6b12343ba4d938996364a70fc357090538762f584d10d3537ee28f90ab0a41377e3018601215a197a6e1c34907c136be26e8efe9b533d6c4744a4b812e0e8c1e7458f8876163a1d4c5f70751214627383a721fe211a2c7ca4b0b1e1654428867286ab149c7968f06865b0d541964d9f874242a430e84b4833f067c8094d9b83ce3f8a6a1c12f216134e640087fb0fca385479e46dd8bc63c22271c43f09c61b746cd4a3b83ce0b8c51d8e45058534c62b88fd91efd1b7632a83571fce1b742414a4b8cc21f8c3f2880d1002292a2acc56d0ab133ee31e8e2a90b31994349880f10b2203259bc5310b02315a58ece731d0d2b9613381e703360b2481f828a95671f943cf84a89557114471a84a8833f15c4293863d0cc6204440787bb0f06067c3f24a559b5a1ed2342c63505f61a12525cf8d0ce524ae267892a8b2337fc363859121b9291674f8e7e947f15c459b4a3d8c82122421c878d0f0611a477a87f294770b8c75d4a398182029a51bc61b0a5e33ec1494a35a0fe16b441b412b8b8e04aa50bc6530c6127ae34a872c93c31aec76b498f8b9e263a3e6c38107e9114e3a184530f99277625f8f4093270d5c6d7498f8bd60e3c6cb498d8d16169c83f498b8bea115a4c4cdad1f7d115e3298fee82570cd43ad877d1e9237540ca865d052203d422b4111825604424c3c2f1130318d446148cf9d7e1a5a461c6bb0d0d10c621887f090f30b744a648778f461fc2431c5d710c31aec344485f89a239fa42cc7e51bfe3cf22cec6630b39215e2e18dde90ab133c78148538bc616fc6f048519e721fea3a2c6bb107118562e485408c171d14305459d8b3a18543f28e490c17203c7eb459d8b3a182a427c94f127213444874385870a40ba426cd0b063e34fa425c3a120fd212633585f51b85211e27387fe907b12d431186ae9073175c17a8688906f13947144807921e13a449547fd84e60bbc3a647e785ee09cc0f8909b0f720684725479d87020d1a247c0d5022e123a38cc2f10e310916005879d04891f8620584c31fe61bca3e8c71b111d1f2609a817a8f3b1af42eb8f9f056a0ac44554777a1620e2c7c8474d86163b1a122c2450e4d15862f685608e97170c83b43a98bb23c4c7a84245848a0eea194c383068d09de3e89096848b002c19487770db21c1c208848d0d7a1d3425f84c109861e74158871b11a218cc2e8874b0a5e17d433588cb118e208446986531f420d5c2b281bd049609146d78f73074a) (q (ReplayFast.packedGroup 6 0x5c40ce827f162606d420c87750b8a19d416b80050c3a12245b787271e8620a4413867905ba227408088e28833122421c8641098e3c1c40082b10efa1e34228848f09390a7e5898171033a06d41ea8005166218d430e861708421dd420c90cf053e1c9a20cc4891666106426d85ed1ab910865898171033a06d424486410c6a3c6c4b04419969a05fc57f42778a4e09da0dac1b5077605c20dac1b502e22c4c0ce8005166218d47f984190896431c3ba84210225112e1588a64884338d43ba84bf0ae216f449a84e908422bac53786431e31108621d89171c9a2b6c78444198c6a2cc40ce8ff3036a00140b88b130c2e211c2fa8fc9106e1dd471a8ae71f163c6a0dac19d000a2cc431a8ff308323d440b88005033a06d431a8b311fe6106486382b114c1106631a8b31033a3fcc0da8171162616f400286170eea3c1c40187991e620ac42fa88cd108e20dc52841b5833a2cc431a8ff316260674783880110061e640b885710b7a001413f82b108321dd40898f09097e06d220cc19d000a2cc430b8e5f0bea431c4178a50866700fc72a429f9e86250a100c3330aee14f20e5c9171cfe24420dac48d08761df4227833308a21a742e28f071c8e1f743fd811f0f5e1f5c70a8e991e9a12a405d80d70b2e03ec37a877b083a15c418f8602833b05c40c0c2b1119105fe320834b0bd22cf209fcd0b0d42341a006c6411b0d00165988927166218d44b48b131e0e2cc44b18171000a190c306829f1d6a2c4c2e28dc310061eec29e8333217a00b440087830fe61df459886370c6a185c00685df0bca06040ce86b30eea38d409f8579036a25740bf83571eb615940ed858b08420e2c6b68d63083241ca0dac5e51662295a0cec5e5166205fc48c8daf12b905fe5988936801b05c440187991b862c4c2e2800d1e121dd43018601017a1eec85e81cb000a183475a853d06660cbc01688010f061fcc3fd877d0cc22cc4293827f030220cc368871f02fe380c1ca8945162617146e1860108022cc46f9819d0bb63dda0cecdc31bf105fe0e5820102fe0672006c171000a190c3068dc310021df440187990f762c4c13f8181027e17143018601017a42f40e5853d066600b459586d30ef2106c246800c830312440da413f9662216a006c5c50c06180405e90bd039614f4199802d027e1b4437a871f1bf20674228800d01f5001614f8eb5162617146e188030f7614f41988333217a00b40b888010f061fcc3cc87fb16561984598852704fe197c7088e350922112c2bc8355030236cc2ad8ded0c0202f40028a67083621c43bc887b0da5001685e81810af200b400286d10e3e37e40ce4871883621c43bc8daf11061b4a533c65f092219844198601017a00b46ef86d10d7e1c7c1cb819d0402380a438c41b10e2394a2adc1710562370c14f817110021e0c32f8e351d6a1fcc5988db30bca295c5338daf14f90a7e598829f0bc2258a14fc661162605c440087831b86200c3dd85c50c7e14f432f844b06aa124419987990f8a2cc42ad829f1d8618044b14ec382e218fc6e188030f8a156c58987bb0af242f45988ec9017a37b44b14eb59626370c59587269cff18fc7674e6b9baa1eec3fa848d1c2218347534df387420f22595cb2b1ba9374e2db83c89b8705c458985711b672cc44b14da38016249a393c72702e1362e26f8d5d80161a9a6a1c30711892cfe31e8b3e901320242f34b3182e22c4c31a8cfb11b22cc446a4cfb856205c25b7c3351d423bb475a4b3f9de23f9259ec56b1da52cc62e285711e0e178c40187fb0f323624301831320252cae7338ea0962f38044844afd814a0fda104c20d016a08222bcc579039a42f257cc1371e192bbe70a8ef8901320247614add860e2362568c3011ee129fe0b882b10c6a236242ac63d19f63e047f247b7860e1eda424c4871ef50d061a08d431eb520ae75e8e7e84ef0cd42e382768f3b018436ac06502f5136621d833508a912d672488151c2509de2018276858f0cd488f8f6c84d7198c1358db31ba505c649282c712821b5425f861d1e02257c3ce8b130b8a136433988030f7605c436a84c9096a245458989331206138c6ea876b8ad2256a26cc4d9129512d636a84bf0c3a12d41d0890316261e743b5895e8dab18d44b28b131e0e05c44af85e30ff6362436a869289b305c44af8b1309b21e74415876b12663f6c481476b8b7a0cd43b58ea0905713646f9880d0d8e20aa26cc9150c3a1362163c171058e1e744248b17167e3eb43248a7e909305c41638849098a252a424c84902e21e745898f070ff636248628e2a90931e740b88f030dab192446b46198b7a0cd41c887f1082239aa163c63512ca05c427b8b1304fe21247838855058e257c36a8902858f2b44163895f16263c1c6d788030f32186c30c83d312b63f744524ad182e2212449988558c8e2152424c171162e297418386dc858f05c4589863512ca17146d189148407178c34c417192ce080c48a85f3124a2c4c3ce85c50c6a09fc30b8ff30ffe397c17c88470d5212fc4a5893312820c0433984871d9605c46c582dd058e235a101c79d0406259c30e861b12be179456889411e86252c205909510922292568c9250f3a259c2fa882f9626171431a86171fe64284522479d8c6a2592101c63512ca080c492477181a210ba3b5cdf1224d080e4178add0406) (ReplayFast.packedGroup 6 0x14bc2998344911714bc80748878a223102441cc4d1862119c5da485d987a0f6461941b5976e06d422d845f175d06d66178467176503a602280e90369211e1ee83df185921161be8a56907718843158045009211fa234c05900b611a21aac35512951f760218f3a8af304cc1c384a089af256c499834b12290d562978531167103860708df481c7010c07142eb8a6214cc26b42cf9cae3ea2100c4931c6a12520dac5350a6600c410040d781ae06d2126c28901f506e62d885a5043a0f2405f40118372155c0088350845f02ac832422d8c5a186c41b82951cf506d608f80fa810f15ac2b4895e8033006435a88828037180c6f5841880333c4c043801905f62304157801a8033006c00c83010b6618b416781b5055e27e20dac5ab0b6618b430d8a37052620bc126408780320c0c00dc88300361adc0058a5e8037006c7898087036a006c789882f132200642978a7717e20c3c0cd8579183506d62988a7d0a5e1f7453b401b8a6229f42978a770032006c3ee8313181d006e00c83010b5616cc00d824c803314c400c8a7d0a5e29dc41d8567045e0b5c1758a850b8a3a0c4018799045a095c0da8a80845b16cc2d2852f003229dc1758a851076159c11782d71d06200c3dd90bd032a0d541168161188d0d56297801914ee0bac542883b0ace08bc16b8e8310061eec85e81950c5a186c4c880871e5227b414b815f188d0bae00c822f15060ad42bc422f9076006442e852f14ee18b429a861b05d62a14789899106aa0a4c4f6822f1ce10bae2b3853114fa14bc53b8f6b032a0bac12b8a810bc237b241dc531003229f42978a77189e1f762b58a828af30bec4f642eb8a5e29dc2d9862d0b4a186c115829313220bac4f6401990761f744218019106e18b430d8c0321be0a9c14b85791775210e298853503b206fa41dc83b0d691f763ee8843061a006415782ef11811f7641d85670d6a1f72071c0330a6a14cc03f80e3004d210e2d585b3049a006c60f483b80320bec86f4585856228c2043c58521c1006e298853503b606fa00cc0191822006c18680871cfa2582043c0870036210c4b040878c5a14c430d8293052a36ec5a3401b808a011c5a240198a5e021c41d801900ae006c4228103050520ee043822f845e3c4c41d884312fe0b6c4b089f890770b9416c883b12c2266a117c22f111628cc16c8961156d08be1738a6e836b1784301409597522ee42ab8bae810f14c430d862d052636ec2d585b30a5e14d4043805b00b2010c0d6824f1e26393c44386b5108d021e316861b052a06d42d985a516960b4c04a867105ba299c53f822f1e6a021c54d823f1eea308204ac62d0b662d2c16985310c360a4c6dd85ab012a2adc789882f1cc102565a5861b0b4a0b6c345862d036a186c79a8df50a620a4c6dd82950b6616944ec8095010e08bc11f857917ea0a9c5d64b4da0522f225a5c62d036a186c14a80e31bea14c41498dbb00fe16ac2d99099061a09525a3c579168b2eac1538bf296672ccc5e94b3d967a0ddc1ba8c38967b3e0c6244b339792155c5ee4b3180ca40ba595cc250a762f9a537c84305d20b745374b1397d611345cb4aff92b22f724b0c5b30c5a258252acf2914aa3efa575c38b2162018c2344ae783c211a2417c52f0a6a20ba53fc0310b6618b480f82d314ce025407f8df494df16ac2d8862d0b4a27e4422909b12fd299e16e82e913352996414902e94c30e2c234405f80be018c0bd4a578a6214cc23b835c94a32f8429d8bf685d70bac73849d393ae15ac4e94a3d870240ba4b0d09905a525665e88bc6892316c42d2849090f714d4299887a9287099c39549178b4a186c0b0868a910714bc29885810fbb211c3ee45858a5e14c4030805f0b0921ee80a8e3690e340845ee48478a62315c42385710ad22d4a423c52f0a622d145a548378a5e14d410c882f83ba06b2414c5b10a5e16942998381104f0f3c1a247dd8a5e2d1c2988b4f0b02257c2b58c4e8f5f03a482447798a5e14c42c047759db20e1c21946ab89be1aaa3a0c3871ca11c9e3ba894a8e3f342c6b884fd1afd1b466858d7909fe35c2359cd731ace0f64651465f887e3c02051c653087e028a322c5f3073a0ffa31bc05b00ae128231ac5eb1f6516762f686510325161e31f8f2e81470114024848280d701ac051457981c23cda2b2c04920f1156e1828fbe8a7b0e747ca44d786f60d7225ec66d09ae12f2263c4390c8e1672259c62309661a9a248c09707a111be71282c888d314c429785868897079c17183050e8110662df867486ff15942b1832b06fd0d560ef81ac8687001414a42a18d023c94301420180f2009a0e5c2db058506d6002803500660a5a0cec46f093105c61ce8644800b2c4c598800502e206d40ce8641087212240e5866514fe17147838355100620043fd87bb0efa1e343c18e150402113c228865f1fca0d0c19880d9024215ac14f84c10eea25642108912853f11a4718834f05421c0c08341cb853e10640b8819d036a1224589863519f6072c3938b6f11b1072e0b8819d036a001458986350c3a185c7ea81cb122e17b478388011b9a28f20e5c171033a001430e8f430eea18d47ea81cb162510860058fd088331b640b8429f962605c40ce81b509120a7c13f84190eea2dbc002861d0e4e3d0c22588010841112e24486410f063f9449f4421853e))) (q (ReplayFast.packedGroup 6 0x2ec45c28c39187e0fc461e845f020a2f040718b9d089a2c1a082c45f006e14bc06d8e65125a0cd447b40e985d600d61bd903a8067010c01986210c56143c219887b070e11fc276400180a600dc05980ad053600045848b5d061a08ec5bb8b6700e62db41918557006a2d840748b6301b6041408483510e0640f2084c07316da1164233846116ea2dc42838578820b0004059803516c22c240568b5d053608ec5b3830d16ee01cc5b685570c5a14c430d8b5f045a0a5c5b28287054e279a074c03700e62db419180e3214e2d7c5ba846720de1f3a01ac0b300020a6c584830d16ee02b45ae823b16ce01cc5b68557006a010c3d780e8806b00dc2978531006a041443f40e9800202cc14d80ad16ba08ec5b38b09061a2ddc0398b6d0aae16cc316853116c603a45b482d311d20afc11f8b6a820b14ec5b240e9800202cc14d80ad16ba08ec5b38b09061a2ddc0398b6d0aae00dc41b8b650a7614bc2988950800302ec000829b006e147419781b9182a08fc1888c1c800302b40008b8880e70fa402540018002010c074803100ee37d4069807302122ed2073c2891c4d01ce14d80771c71014601b832f1656155c528400180ee0a6c0008e38809714c4299909080030414021803100ee37d4069829b04760c3429a852f1d3a012c027805300a200dc01786210b5614941ea83eb07d20e140868c35177230045e28bf116b60c8c070823f02fa2e8c3578c1f00321a3c348825f01f61bbc37a875d0e0a1afc38e834d00ea01cc0008463099e1e9c07382c10e69097e29a852f1d3a409a086c535053614bc74e830d020a0f541f583e9070a18b430d86210c5612f411d8051006e0cbc2d585b30a622ed411f86af05aa00640868a510a762cac38b8be50aae1d944748729061206ea086c3e907d6010c01880771bea1884315852f1276133c262892d128e11e408684230e82097c05f4385853608ec01b852f0a622ffc5f78c3318aa14ec2ab8950861b0e2457342a386460d32082c29b00ee010c0188df50c5618b408280f3047e0c34069829b0476013c08382a705462fd2186c29b047e058c11d85350a5e3a740288701061a0a9c5fa831117e50c36394830d06222f944fb8bf4861b2fcc4fb8be284a7094c0834109820a013c029803707aa0fac1f488831862042419186ff0ec60d3214dc0b9181900de61490b3006d0a0e7cd86ce81c301140704037985214bc299906d185228f401b41e3824e04645d9409f93f230c202dcfed0d6900de614828300b6027c819816f006e078c291903912950a0e033902e80b716c429785350a6606b477b8344806f027c28e8125167a40cc614803717162dfc0ea802d20e201044458b82806f027c0928037013e147459e9033185216c429785a50a660a0c02d8157104d0a0e2b5809e80b700ec5e28bbd03aa00b48384037813e147459e9033185216c429785a50a6a25fc5cf83cf1dee40bc807805b00ce06b45c4803b0ad60a0c5e1829b0c5a186c14b85a5185225fc52580371bea034c2d88ef7079e027c28e909902b61a2c1c2900506190a0e141815b172515ae0c2904e8a3b02ec82043858d9e39bc826823918090c362d885ab07f22dec5cd8b99173a0f644ec429b805600b45cb41e3813e30a401b85b10a5e14d4021902f00ce078c4bf88291dee06b418687af02de059c2d9862d05360b5417a830b0d690a6e627862d0c360a5c297853105360e145608922870b40cc0b785250a5e14c4393851d097e3e1426e84e10032198c59d895f145a178c21c86470d26203c3f2826715590c360218c29006e16944bf8a4b1bea18b430d85350a5e40bc03385b11dee06b414b88290c5603cc0ad82830536313a0f1cc290086222c01b809f206605bc2d8852f0b4a14cc0718345079e3bdc0b1838512c2372c0f1904d061a14741aa430d8d420c320f1cbc5187e2ee472c80c19892412c61a409f9852078c5ec80c1013d107628c86bc870b18b429785350c360a4c81780670359030606085ab0b6214bc598902f201e0e044148f8520ea0fd2155ca2d162a15b42b58b20853714c450f86d5010e15c4514409f813e2e22126cbcf178e08ec5e480d3172a18ac3168ba501e60aac0ad8d05179a1bbc12641e3813e2f7c61490b318520e14614829b171a10743088b8d03c613741f89039186e312c62b8a2d08c23de45dd46d58a6228ac50f461181821b54817441d8b5616c4297912903c50a6e51e8c2883c72e347c28a64813f30a42d8862d0a5e169429885350a66186c04f83d50536078c817834520da42cc0338381083a211c42e879d0a2218445198ef702c206b414c903905062ac23cecc290f3a40ba20ecc3f07b230d214ac3d50996213a0f1c53107aa0a6c5e983d91415027e614852f052a027c8078bd2813f30a451e8c290a5e14cc8368a31013e16ac2d885b30c5a14bc298888b07f230d44cd897f0762054c04d8161122e2efc60982d3083a078c57d88e905c626c220ecaf7135e0b8c54941e386ea02c42b481e3083928c6297900f18590a566148295146128ce0ae899a946328f461d4a0b947a2f5214acbd9052a30a24fccc4508c22ed214ac5b1069216ac04f840107f2266c2d885b30c5a186c0a9891702c205741698c19174225fc77b82950a5e14d40d88bed051227664f78a0b05c625c24cdc5b10a5e1694299882692ff) (q (ReplayFast.packedGroup 6 0xa401783910b823b8c39a475381ca4392154c2a908d51d067e58d948e6b10ec6e4464b85163a0410645e9805a00bc2a043e1854e123a073c64b069617a42668395087a1dcc1f040e181ce0382394c0e712c11c76073887a8acb039c2b2410181ce040238bc0e70fcd1c0e0738db6875b039c1d6470181ce392a37cc0e7213907f607381fc8def039c74646ef81ce38321d7c0e71be9009e073802680d3039c034405186ca0142042c085075d1bae3358a16848b1a3412241318262379a199c02d06651b563468d8a8a4b172429242958d1a0a521bfc5ad06fd108634684208d57171c7c442c78b8e0b1a348c2df15c91a3e2e390f68c7300146df450f822e143a151c3650545110632986aa865b11041964629800a3c72308c0051e1d0a4e00282928b6b001431c40a389ca028a2bcc0051f7915ae00290f48abb18fc77745338cca34e2292c2d9216d14762e18fd2888f199489243398672111a28cc5b10b6901f6017807c8a2f288401b450f81aa03ea276c3b70699134e08b80d508ce12f61d18efa893723bc16e82e91125124e1ce90a488c70cd46ad44298c2e187423f441d90420ac441843fd8ba23e7a1f8c8a1112e0d2c44d43eb8fe23f3c6ea4297800a0a5a11bc2371c6a252c2438932846f247c48d848b1249030e1ea8295109e130c4a2409184c207fc04840a78186029c1ce8236850700a414143e7815a15aa1d1c6eb0ec615721c2c4d312510d360599060864f16f4320848b1e310c46320848b1fc90c262088ead098238543d68e9e85ab0ad458d409583ce02541898a5485a7039c31487a51c410b060168f6e857f38d4393848715410a6e0738db71ded0a6675e90dc850b007c1d18a4b204a0f42138cf531ba21bca060c5c9018109ae1ca8dd70de5097e32384c90d2509367158dd904e106e619a81b8845b178c30142278bc637e20dccd991cce36520dac64904d5042e01e810a834b3764750417d9b26368431a417b8c1a38aa0a9c4cb0c6903a607483d0821b149c3f241058b7e291207ec1f70fa503a61ce843281cf20b4158881c81c718fc2b68e108183149c701872d1d0d025679482df163901ce19a8d9480a741ec1ec842880a30c8c02a87551f320d32027c379064d012e0b28167044e0272021c5671b5100d62e38fcc806300c45da403387ce012a018c033000200c40ae8bd8806300cc000803102a62f62018c03100022f62018c62b0c5a03cc01a8033009e14bc29a813502c200c405880af187614541c3849b08b2303474e8ba11832039c5f6403180622e2201ac05100a62e24316803300a2014c039809502c218ac2d884bb0c3614d42978e9d1b7a245c0588c3b188a14d4019852f1d3a022401a82eb061a2e8401b832f0a5e11340218c3518262f9c5958284808703542308042812b0004027803717ae2e545be844d01aa02c407e8bd50dde00d417586f9041e2f4a039c5350a5e3a7401b832f0c360004316815302b62f5c5ca8bc716fa2f3414c844d051202c45068bd5061a2bfa029c535006614bc74e8001009e18ac316803101e6054c11f824c80a318ac30d80330112000431685a500a22f2c5eb8b95015e02f406a8b7d17aa01cc018803517a603cc0a3846102b61a2c0214051806616c4315862d02a6245c25d80f30062014404a8b8708c2014a04ac459016202bc6048c0b05d61184603405180a2014c0578c0c80a72e045c180e9165101463158033011218841a4847f181a02bc5bd80d5170e02f40214031806214d429987dc8087013c01b852f089a1bdc5828b0b1606171c3398df1034900ce5b980b5181a04341868043006a0bac0298b730156000405485311086038c0be803317662ee404a817a8067210c186861b006a0bac2d28033020a014481c841d02be1a2a028c52f0a6229d453d8a6300a203020bec53117ae2f74599817b8cba29ea019c82f1e2608b4421830d006a0bac298841d207229ec531875308c206d45c183eb0065038e4218b4d01c6379a01ac6210c5600d423f40e390860c340328131207608b4175810502f600dc316852f0c362ecc5dc8b91174e038c1fe417b82f605f40dc82a7180106e629780e3124105f601b852f1626113471a8ba3164a14ec591417b854e2fea082c0370a5e14c40be8b1302f61d4c0828c4882fb18b430d82970a5e14c452c8a5b13be0144813417b806e113471a8b2514c50436021805316e602d405580b7000202a401b862d0c362f545d88b85181230e411d8bf9054e05ec0988b9d045a0a5c2268be9050e277a021cb73016e010c0008bd5026a02d460480531bcd041629d8a72808702a402987c90085038e01b832f0a7629441538ba680870e1c0298b73016a02ac00080a916fa2f2c02183eb0865010e0398001061a08ec5998bdd17a6010c5d28037065e1884315852f0a622f6c2418467163e21cc4ac81dd045a04cc3a0405396e6000402980e30a2a2f62071c0b700022f5428b8c4080a72dcc05b80010c4218ac029847f08fa1374025888717a9014e5b980e3020a043462280531769043601b832f021316c42d283d080a713dc05a80ab0002013c02980370a5e14c40848b7d17962f4c186823b064611845998351158e2c7c3ae83350f22124a084c51918a104165b980b71875038e27b8b73015602dc0298037065e16c42d285310a660bac8358361079a) (ReplayFast.packedGroup 6 0x3afa10cc219145a1264285816702d204cc1f8421b843617ea1f8ca51093e0e2c52d8ee100ba018433582610bea295453941c3881a34746858cd71a5a070c08c9070840b08141f8459d92fe276210cca6f00c21674099849f00ba12145288a2d09321384770838b0706058c13082190bf63d2c17b85b514e923fe481856d11fd29d653a9011142e222c0bf4a758ea20bfa539c76b1b0129be2ce813320ce28b4533ca5114b528c66398c810bfe31ea4d4c9a9196516762ce849900c2142c0b28a311f191676516849909c2142c24c84f700ba018452881651f0a296c1c5859d022a342c65083e719bd29962858faa945b0e1c28384a18dd212824d4ccc30bfe32f2482ccc51956339c1f08ce291f30bdc4d4888b1ae228b44798905105623e252dcd711a7e17fc6c04a2d9212101447a49cb863e32b2318ca2d139516ce6e08cec8893138424c40f184b22262041c083049e07d41d64083849e020c2d980f0851b01e404e41ada1662082072c0e5051a06b431880250891296618a8d56904316942d883c885230d0c410829094af15841958ee9144103ce316862b01e5295685782130bf6243e033887a84fb274413e8405121d0dfe11c837e94a3126451fc68d0703002c0c0c181124900f601e838080cf0e0c876406180ce28fa02ec06100ba127a525c38b0b1228fe031849e947b0eac00f4a1f99ea1fa210fc239047e44541ae4211843e084220bca1f19fd10262048417121d28de2ea900087f340b41fc455f91a615a4468437d95722bb455c8405159d0d7e2b8856d15a50cae770832a8237049408d422586fa0d7a10ac21504490cce1438332865719ac88a85610656157a519c5bd1fc23f924bdc5f5049d25ae12c897b056225aa518c165043a059a516ccb1050e34424d4c5bf0b8626a201fcfe916a22d0a01dc041007e00ec64a4a29803a28a2515c38b1c65162e015802f005231821c0c0410701046e090811b194d09f64e888fa80470e2c2c58edd00c628aa00fc01f004506460c8827c92a30e1c074435d87ee0df41ae476b8ed6254c2b6895094570df474b456f8ae615ec2b78b408ed715c43b54a298042053a510c5a91ba503ce07983ae943f33a42ff8d0884ab00f412a49f7a25a240a1aec5f307f60fdc1d2835c91fb00f44fb417f920623fc47e817f11ed285e48a8a0b856a22c212dc25b04a317d4128432b86560d624fcc149004d0f8614383e093ef010401f8cc684ab00fc01d8c8683af077410c81ab05fe075c0fa85f5059a09520ecc21d1f1a0bfc2fa81d903ee0c2c12a40838106053a4f5c0b701563272269c4d3135b26b44a549af817626ba48bc1d5122d272e4e58cb093cf17d40fc49d999da0c6c69749cb99920f8469049b3936635d41b58d6093670dd41b38d688c13182464680ab18d9105620a89cb13652746208840b11e5272e05b80b118b126ce63780ab191d105605980bb015a3172008c36b0021103620a840d11e526c669d84fd1a6526be0568c9c935b15b451f44d389a615c455c4609816602b462d460782ee05e4034458d8c121634303401b8b7e006a074c0e90869266e12c88a492ff095c18c8e8a92c30c7c680459d8b121674034437980920de4034495985f61af24a3c5710ad227421c0c03b191102d605780b518b103160628380927731a4631851318c9020e041824e926f36ec12a492d84364412495c1c703aa07446914917838e3392477cf9d013923a621d81c489a7257c208840b15750f7e1ef84d290ef0f7c43b488b9ae231fc1db8d5e8d671acc1ee83d71935216662f83d918ed1b360f382db1cea1b3428e425384a621621c0c3810869221e27086ac910717043cc876d07723bd4300487f83da21ee29785d50b710b4e31682d290ef02ac26947eb86ee075432e907c842f085c0c6c18d03550fe62d885ab07f11186230811d008200a405b8cf920fa1fac3ae856d06a50046391875d002121ce0028f1490bb066c7438e731ed9211e2438fb9099236aa341c5a50d05210e20189b2905b20b426284c9137920b64e584c113891f3620888428e8320b4423894e868f1eb428142778bca09da027c04f0f9a0d1a101cdab04050a5627b8294884f3d4c19a8740884b109c2128068908f24ac49c4843880a26b2417ccdb19ba17fc67042d585aa2842416c82d128a130449b482d899213144944829993a08bc63d4295852a1314486457f8a760dc42bf424984923a242dc4827800a09cc1789084904309d40d6481d84ce0b6416147e78eb614fc0ca82928df71bec74c47dd8b82104430447d388760e4419a8f6d1fbe1ebc3de84f90ede0ee23d7c3351d4a3db237ec0870f663baa1d9c5e303ce096418282db0d2a1e746cb87d50765131e13384c68dd3019478f469b8b82104477f469984ce04320f7c1ef21051a4e31e84c50d2505f6265817c8b2b0e442f18e7884a7165c2ca8ab2838b1e942628ef281431e942628876801313143d286970d321e8c7b14007838a1bf437480a1000e002412941858156061411742658c921e943d184c50cc610ec25485970b361a6c132880c8f4b13144098f670406257a3cec1e70bc609644f590d28ee7149c144828121f21502353c5a30d4d1d961c88ff71d411d8e6d3905e85db01ec04e4231871210d20d4c2ed217e07c41398f470baa06a4118443381a2407419e84328eab))))) (q (q (q (ReplayFast.packedGroup 6 0x10041e2809b1f0a02440ad8def003e38bc24d40919dfa3fec10f889b1142225c073889c810b29440e1402b94a20054003805d004200ac1c3842e8057001c7c28a51002a3bf4112805d0a4224bc13e802b135101fe77e81ad0d5901765288015026a001c02e8efd00c2292c24f8f8d0706086c539405d800e031c3e485150319007e6a88c9919e232d46658d4f1a8a007c05683de807b3cf424c402b936632746b08cd31ae634d405783de804336c40658520800f001c097808500fd001e003811114a2005477e807f14961264030805d0a4209847178ea9046a176c6e2823f211a185c1df81eb07623bf43b58d0f194a32040568090800f044452880151dfa01fc525848509321484211822500c214840b2840100563bf427b8521084610ac75780b5007a37ec08a8e2f1b8a188c7808a29037e24ac003817520e24024388818500423202088c07f026a3edc088402b805600a449d40219f4a15ec01088d680ff01fc0ab8a51002a3bf410287ff0d5a17cc30b81ad070e421c11f816d02ca0b3451e8fd707fe169c86b8a72835b08fc1ae417f893214841c38770829f243c808407f82ae06b40eb821302ae294400a8efd0cd608143ff86ad0be6185c31186211faa08641f483e50492292c6fd811502da059403f82cd049628f40a7833f01a6162c0bf82fd04423b5c10a821f84b234fa10ac947113d05fe10f85dd03fe0854110856f1a7e09740bf421f91fa24ac80882ff04fe087c110ce931a81087e00f8d3f04ba1b3c37880fb13950866102801514a21ffc3118fd50d5a055c77e806102da05941668a3d14523f5c0df90a312f5084e1c384a0840b075c1c3805d085d075e5288157038700542908498835b3d940b2415794a2005477e81351f6e292c24f900d070606ac754823f1e4e087c0ab888b0d662aec1588a4083573edc0c6ca51002a3bf45258a5a82ff34746608d2d02420cca0abc9b319a631ec65e8d611ae621dc64e40218042349208dc5bf2126106205ac0b50c11008e1c88298803f0dc41b58d58802b005400f81570046007c0998085893e42ac042406b870e0f2a011c01f002a04cc24f838b1dc2294424c84e100ba3abc8068a2d0045007e00f806b08923e12035ca51002a01ac1c58a65003e018402e815b0236026c130859c823701ac52586510bda294471680611eb21264270805d002a007c335828d0236084c1bf887a823701ac00a801f14a2056c1c58a650b3903960c685b880d7007c03580611f1a12642838a6680d701ac04d801e80d7005400f807900d6017404e406b94a2007c24c850709c2296c109822100d60cac112406b803e005403c8a510932136c28585071e96296c496866b00d61a9452a8329195e16d4110815b09c213dc4d98a51216a1a8c00a90030cd608e43e580e513cd01ae24c850709c229447168225004732846c08d711aca0f6426b856d1221007e00a801f0932138408d401f803e0054528806b0716292c5328e2d02da0b340bf8a4b0ca217b4298866b079606b401181ab09c23ba20d6c3cb0ba6150c32d81f880d701ac0bfc507093101ae528801f076201ac0bf849909ee0f2c2708ee90ac210544d9876b1aea320465280531ad105fe532808587060f2a035c01f0762005480184bf14a2174c24c806100ba13dc26d84e10a16141c52b816d18e23ec41e583cf07da0e0c24f80850d460b3428c8a290a8e06fc4d98115082a01ac482826102ea07fc386870f0e261b9472b877b10523d3c42c841a810b1aa430b89371b2101ae2d98a31125600a4128401f802a01ac24c84db09c2007c82e80851e7205fc0d5c38b1db905fe00a8a2d0932136c270806b003e021479c8a5120ba12142b0833f111605fc47940858932142c0b682d709c2005403584db003e28b425f8a510cd606ac3528061067e06b47ac88f902da007c042887f05fd06b624c8a51145a0174030850b02da06b424c84e1002a01ac26d801f20ba400c5288a2d03560174757803d0a160cfc2c586a502da021427b866b05fe296c11c81d70422309c07241ad85ee098452d41ab8932005403584db003e0cfc5288e2d1496142c516888b11fe2964687406b8932142c270801502da0bbc035811b80ba3aba035c50b145a105452884f7002a400c4fb8d0b194231fc6b88cd7080a046403540e58386310205cc0ad0166317a010c2a7199d001e6768c93023633140038ce6802b086424c84db09c2141c00a813301721a8c352906702662944335806100ba403476f849f035a0e0c1e58163013637bc13080210b6a1dac3a980e5040900862e9854d1e7e06ac01090e4840b35046a88d1f040a35a219ec0c901360982128c03d136604944d79070823733141538ce68173126400a81330a0e142c270821901723e14088d069079502e65288e2d1496044409984f7093e0e0c87986a90c2e0cf404cc76b194a33846878e5b19b100565288219093213dc28585070bf613847c2806101363e3404c84db097e094408d9055025e00541c580b88237026c27b8f8500c23e340b382d714a202e47ac811b1e720f9c4b082590bfa2264453889d1056225a1f3cceb19b60f9c64b40b9905e16cc4d4811f07ce327405c8c9684a3294410c84990bf613847c2806101363e3471682508bf712642858164817317fc65240b5817202d2206c16702ca026c17f43f18b46) (q (ReplayFast.packedGroup 6 0x112a079cd4919de13ec6a540e981e603a427d84fd1ad503ce6818d0709f233fa077c1cf0afd03a66b784ff1aed03466858d7909f635fa065c39509622c3a061c39509623872058c6b71a1635e427d84ef1afd02be05786b70e8213bc6a740af90f22392051c3c312cd02661588a46812300dc197809b021101fe262843b04a501ee06588ee80ef17340f3846e80d70e0c0354071806e0dc41b28c3480b310ec5554057896a156a028c93f0986244a025caef0f5900fe1838264803324042018912801f003c00c8f1300ed006600785b10b4a006401b832f079214bc298803f0d7a2cdc17c84d3188100fe29785310d72310404c8b368033015c00780191e26053200cc05701a20e1c007901b00323ed401b832f106e18b42d280e90096056c0b182971d36103200cc2d700ae003c01f838720363ed41ea830d01a2100401b832f0b6214bc2d2825700321ae42f18f13014600ac86d80e90096124430280590382056c0b187d501e6362442280510a5e14c476d855e80a301445ee403f870e406c7da830d080214bc298861b04ae0be474880190bc6315c08d803e801f003c02b82fd0299019e0a083ce803f41ec373822e801f015c0078067003e3e8435c807107e60fbc03b82f30422411c6114077829a015a007c01f00e211c423a80671f421ae402b816100f611641ea800e80e3007c0338fa10d72015c0b0807b0e3e1c9a033c05702c2007c1ea807b08b201c423a847109d21ae411f800fa14a124c0338ca11ae2335c6858d5f1aca02c41b683a3001e1bfc81e407180ae08fc03d801f00e21ae4329866b0d3e01fc02b8161015e402c1fd809103b21d4c16580ef02c901c602b816105ae11642fb823f20160fec1fb853d071a11dc38f8ca119ae342c6bf8077123e24e44a680710b820a62057c0050d721a7c33580ae813326b42088014803f026403d86bd003d026602b807b08b2030c21f884b0742197c25d86b908ea11c40ad8eb102b20262061c6bd00ae058403d8459018612fc23a847308e213c42fa86a9047e35c4650813f19ae359420480b102320f6400784bc81873aac0614161826a379a0a6c5831db238ec2514141873e1fe204ccca11aca35c41ec80988187030c6bf407b80ae0e1c80d8fb5073a01ec05184a2823f1aec74840eb846a09042dc40a38752160a03dc057070e406c0a08fa108020b5c03d84bf04ae12140758969129a2b74101407b80ae0e1c80d8fb51b3a3e9c0a08fa10802028c08f82d700f5047e11d8e08814736747d0839d00ae0b5c4c9807b81461ae412b8485023e046c03d83151a19050602b838720360f547da83b10d7a2c442c1823f043a0f4c5bc8709171d047e051811b00f625a4101894c81d716fc33a8803100a1e6436486050a02178c4a740a38bc617844ae4051800200dc0178ba3186a047c02840838eba0d42028c04100a102061ce8fd880f73a144b440778e3e23ea02bcf23109a015c76c87c90a6214bc2c0876b10e1015e02b866d087e36744ac86bb0ca641fc05184e51db216b40a0808100fe051c0a686eb0322020a02bcf2300ae0ce2031c9150562231a02bc6bb12b20584350869f00fe1af434080eb0cd60bf476c86530ea60bd40fc816505da01ec3938167071642c43bb806300ae3d5c2c48171142e01dc37b819d037a33f203bc40b0ca61bac241818f06b601dc31884c30db2266a075c6530cd604bc07541678e4e105c18f89b082c30e1c4ac86bb0cd6194c251877500c604cc09a86e91f4213a42f9839d00fe1af417a868103f209242dc81650c8a085c81183571f2e153c3b58d09063e34f2075c0eb021d030e061884f052a246204bc0970509014e1b3805282030bdc08041578b820eca0a7c4d10709044632986d4810b0fe404240e7874a0cb2067c613053d032631982a0818f02cc1414053816e014a05fc5db0e2d02d62db8700815f0fdc04883fb00921be2056c2fd017d027630d8682813331fc6608ca119ae1d8c3e7409187ee39dc042c5b10b560fea03fc67f0d7901e63d9853e80ef349c65d8d1907c2334200ac35f002901866f18de90459017605880ab18f1012e067816112a100f60679056805716f42e1889e802f0a440d9401594462b5a003ca51002a001c24c81331bf6294400a802b000e04cc24f838300c23bf400b8fbb1c5e371430b901114e500ae24c801514a2001c09981ab1bf5008634386890c2e1a9a00fc27d1ae1001e7938006802f0e2c405400780ba294400a8021007a008400a8a510ffe185c003801f0192017477e802b0a42421c00b8079051a24b46a38a72802f007c00a8a510042017401580170a4100ae109807e8043001c00f805d14a20054010804b00561482025c021000e007c7e0833c80570f041e38ea9046a4232010ca51002a007c02e817e803f01745288015003e00f4003805d003e00ac1c3801514a21ffc31085f30d5a008477e866b002e056c14680770fee012c1248e2f0baa28f481540778c2e294400a8efd146e292c539404b8ffe185c2f98efd0cd60ffc8518fa31456053c5394017802a29443ff86210be61ab4003805d004219ac00b80770096092200bc01514a21ffc02e8167042613dc1c386170be6001c0108efd002e027402582231496152c04c402b802a294477e8521125e296a00fca51002a001c02e8efd090a08940158a4b010a) (ReplayFast.packedGroup 6 0x92c7fd40c185b2199c0f38259018103263998799019106fe6da8f61113d06c669790cb1f1a326400f8c74835b096444a415f848a044a03ac641093a199421c8dff0f0201d4254812f04ce166c3f14075887237fc3c084ab095219ec03a80db0b5e30aa067c0cf02be290a0b1c2b512d5057e06788f71202350c0af90d9149a29242448b3e82bf240446e815f1a8623dc3238de31022203440a87330f321d0c3658163035a21a40638243133d06b60af8d4311ee10e412183fd035a085c4d341ad8c8e378c40a86cb101a1d0c407878d10221e6439980c710d61974236418d85f626020b1c8f70c8e350c6f1880f0f0620443cc88dd02be089c121899f0fe6269a063c5e30b860b6c0f3803704b23c4428e8605064207341ba8125018d057e4578d4311ee0b6426382b51585057631e8852829f10ec09ac4c5043d04c629385710b4104be260843d093a121c247845081d70c1c44840c98a3a065406440e58b96039407581a913f9049e6e78b1a823b133c45a410b8b96171456a40b9a11e02e4847814f099e242a07fc2e9111d03be17389fc81d7172c2e28aca81cb17342e589a081c30bbc31440d5828a27e2069cf5b1229033e15889028173053c486400180020392058c00101d502b60008248814f0004053409f8002381a04ec00107a502460008610810f00047ce4085800233da041c0010b7101c6268821280b7379420f404994e22cd2023c63f0081011618288e2808317842ac403d8d62258a01cc089017100de16d879c806717c405840318c1e033a017c36708c1000602d802f15d6313c0008037065e16c42d28c51006205741e88b73007a021c1db8c3a8063313c1aa8001026a00dc1978ba11db23cac25184990aca0e1c22c8c31104230ec043841302420102017c05b0002094c0af8131046900065ec800100b6021401784590c6d00be234804900e201140188047007200dc0178bb517fa30c4627811903920c8c2ab80830d8900065ec80010066016c01b832f0a5e14c424c8ed91e5611645308c4f035a02440348565070e30c461d824f04662ed408c804110420272020c041006e313c1b8802f08060edc1518b730eba1b140e981cf181a42bc5f6409d810e313a048c03714c2313c1b8802f0a6214d408a8133025e2e845da80d503aa042c15381bf17f900ce01b832f013e016c298852f013a06b481a87790a6a2f6462284fb189a00cc618804104a211345d0809109220ebc07080d301fe06c408e409f80b614c4297809d035a40d401b86210c5616945ec8c4509f63134019809f01de0944243844d1c6a0cd45d08b23015a11fa077c05b0a6214bc04e81ad17b2311427d803701de38d419a8b491e2e1c7459640ef84a2027204fc05b0a6214bc0d6903517b2311427d8c4d006630c40208127000200dc01786210c56097400a818d089a38d423f8ba101de372c5f6828f041d02763bc8c4e810b20ec2348049008e01142988c4f17fa30c404f822e80b7016c04e80850a1a144c310862b0b4a094c12b82eb08fa02b67cf8dca810b016c0b1809d0a1200dc19788210a6214bc30d85810b4a1a2c61d8c4d189e021c1db8b73015a2e2404283dd0a2e14bc2988af115ea15b4579416380b6186c2d2868b006e0cbc41085310a5e160461d8c4f04a6021c1db816316e5021e298852f002a2b540438ad884bb14bc2988abe84af3134298852f0b02313c62286210c5611e4618845b0555016e62885310a5e1604627805b04a1094e298852f0b0200dc6228c4f17421134128c52f0a622b042978531161908d660c83191819083e18d8c18823b08d408e8031188a2fb46278bb518620b0437f820e846b08d401b41e39efa26644be411d83c60472127cc4d187613f45ec411d97ae04745d2407b893201ea117c55710e9006600c822e849713c437684f2835706ac11fc8ab056222fa11dc23b0c8619244b3423b91ae18f446d423586ca0dbc617422f84fa2522112c89105622292111c36906de35620efc373092903967e381df0ba60392110c2af056a2972109c21310bd087e5778346843b0ac4535421b887a130429942198c7a093203cc5bd00f1085610a89e30562286a0f5c64703d5085615a821483d719240f542178ae2227a10aca1b055e29b2109c7a3102618d2108cae90562294a102c137220d080e2b88a3283f33f143028089071a3d220fac23903c24452058c1f50161013e5ab804e83d718f453141d994d22cb20ebc297032a08220e1c5711e51006e2b6801a835b2ce44a540b9817202ac64941ab856a067615788d6831f224c1818890831b06340c741919532122c54b418f957a1234564401993a200620c6c48b090e2b0a0c2c5710af105fe4d187cd139905f669d8d3709f633a20b8c3a1074e10b20b3c433085905962fb887e82c3178437e40b1837a093a057cd551aa613fc679407b80f61ca40b080b100f6186c2d2868b015d02c603d861b0b4a1a2c05881618e3a01ee03d872682b7149c333826721f236520acc6670d310536243869c8237104442340d1891a05f203dc07b09de1aec068407b80f6046a0a0c8e1126223dc0ab889a80f721842eb85d90b52168c33488c30d76187400286d100f605020a5c8df11ce0cd446e407b8dd2052c0a3810300f605b20a0c4bb096e0e9c279413f8b7e178c225411b8d7208dc6bc41098b9a))) (q (ReplayFast.packedGroup 6 0x230401a8dd50f6a1ef4753837309f21e1c70a90fb00da136407b804d00261c2c0cc81c1097e14dc0ff81b3024605b470185df1a2e013c580416da1f604c60f3813c8247385487d83910cca048a009c0b700521dec370841f011a0f6c1eb8e03064a0794009412387b604f40f38e0281e310ec19a84d90246113a071c1e700e621743da8313131102ce2f2813080f310ec0f3826705921d243d184ae806f248c08a803721b2248202ec5e30722038c02e4037806e01e458d82b114bd01e603c891f0d620bd43e54079806e13dc03c8b1b056a261c5084079923a226403c82f50722096470c82d1097e04dc25687a10f323fbc3ee40798bea23d42eb82f501661d3201bc91d006e13dc2f1868d124a1aec349857110221e647e1883911e900de2de891d124a15c4078822d0fb205a403c803682d30bc413987e680f3178c31e85710b2a22cc44c88251046066c03c820302520adc20740cd819a436c2914167a25623b20afc6490cc60a7403f41218822157208cc30511d9045e751844e822b17647cf81aa822309144a0410f897e057a041c6f315b6020a081c2cf0f25040611c822a80eb1e2403a409f89ee027a042c2450d7500de47a808502061a3435d85d7223220e40808037056a27c2080c68d010a1aec47a8f4b22320404081c68d0d76040c7a589ba8207175c41c80371531021647a81030442043c0428111048627c418281ed0bae406417e8eba810b175c01b8084822344644b9410f8bae22fc54c8243006e26ea081d0d9020624942eb8873056a283417a90a91b8e187c253410384b2040c00889ba820709642eb88730022040615a897281c70e44208888281bf261415889ba815b16fc3ed87c10f861b1c3ec8419063208f2008c0ad0021031e26e80688037178416e801a80d30d5c03440bf893203a2008c41d0021007620e801c80f7107403d40b3883a0b4a056c41d0201021e20e80be810310740fe4053883a1bda023c41d0ddd009e20e80268083021c074401f98fe007c65040339d5a10443cd403191ae00c446c88c90082001c465848900661ac42708421041e35ec4698f790ada33543f98467008e1fd2019c8d711920104465803111b21c9c02988c506122334273803280a7235c01888d9056a4464455404191ae232401888d90be619ac2748fa102221c9c71a805311a615b431f80e30e361fd444887c50f321764020869b0692231404080ad0c89014e17c84e3048900c634686710062232c05982f88063235c33086711036207c2f9868d00a6235c2df8673100a1b243fd8e1510021e0c3c6864107aa12fc27084e70e4e2334006848b04361efc818856d0af6140c06f8399024a00c2029c05311a63bf4059cff31191014e2df867310061e643e285290bc215b43d487ab0c7e08f405980530c0204a41c690ad0f4e1c8c0c181b6816717842b680411fd61802023c7c5008d02c62de8ff88097012c28040ab8bae00da053c31b1a1501962e38064814b1f5476040939d2a19d2019c03311ae235438380a711a100ce1d584f707620ac4418895f075a170420880a712a60d1419a816108c6085c21681cf0126029401940a787fa06aa041c5e51da101a603483411eb642c42218e090caa17bc0c9808307ea06f437740838c4e3d6c70485ef222e1ba41ce85d307fe091c04140699eb60e2c70481db0caa17bc0c98497084a2bf4034409f857e0642049c43504620732042d11913e101ae88c88be80cf136c25c84b70b5a188c7e4406588760e44772405d898a1e84408817b095100de2f185c304b2079c34a82db006e1f540fc405383a20754301403b915a0ad44764039860623aa017c5e3060a031c6fc40238b96008a012c1191f0d007617980b102ce027c008801d01360094702816c804b0bcc0588167013e07c42ed8011003a1ee40d18e17013605b403380651bcd00761798e1703e21ee40d1809b016a040c829806520360f2a008c0b1003a07c41798db9016a176c0b38085013e385c33780a703f61ee40c581a3004a07f404d83b1005e440c6e5810320a643941e5911700ca00441ac8f3307c5004608a825509ee07fc18580110a1a11ec05c8c7d0072024c72b870f02ea245c50f4039816602ac648401189ee07fc28f84f508b231fc01c80930db600ec6948d63002235f201dc0390126395c38786df0f2a088c24a81751d8900be17981f10f7202c40b3809f03f6176c6dc801d1c2e19bc053818b004a07740fe809b02ee0544303870307961514185817902ee0bcc0f887b91c2e077404d83cb06f200ec035836309ee0ec405a81ff021e00bc8548f4b0852144405c821f00a6045c69581c7193e01743f48c7c805f00ec27b86b5005e071c696402f824232a40908cb91986321465f8cbd18d20f640174121824231fc4f587e882cf0bcc0588e17048207ea06ac2411c2d02c605880b584f6051476640b185e602d470b85db0cde03540588d8c81ab026c17981f1035e035405a8e170bb619bc0a48027013a02c419d8ec7079a187c0b340d585e602d46ed81f10f72385c0ee809b053605dc1f8816906760352113c58513d9014e6458c6b199a014c668421f996e319c65d80531905085e158895a842717cc42884b31fa9083e17c84e1000e147a0e7cfb5071207361bd8560818b0ec4197906307720e341ff80c507e9031e0ab80c68393) (q (ReplayFast.packedGroup 6 0x21c00e40558cca01fa01ec00b12ad00d61918365066d00062f98000804714a4293836b00461f1c2be40238a5614a41b5834e803f0c140f382db131d004e3f780750fd9003e332826a8017007c00780130bae249c17a883900162182007c8c1001e0ad455a401f801e23c4009801d1182249c4b485c505ce19d440088030f7610ec2938665003e008c4af401f855e007a011cf551501007e4c881c31505003e00f8a2f21de230400f88a905b2099c0098927003e28bc2de843b0a6e0ec40cd8525012a1b3439885730aea0acc3ad877d0e7a17a46ca828b089a008c00780a910b601ca011c00b1fc5003e1d88537001e008c43186b8801f00d401e800f1f8100f669b8e5d1a3500d60d982611a2500b615a895e804714dc69f81b11cba078468a8d510ae214ec22a8287117d007e29b892721fa171416e86750ff636b4009809b0bb60ec446082670566008c01684f71f26368c04b8c7f003e050c51c8d0a805b04544a786b91fea2464629809c8047447414c4013924e00d40ff80131182241c016803d0e6a43f44198022807b0bcc0f88115066a171c1c8843b0ace149c33287850efe1df43dd876d1bee38544008f6d1ed2168c87d8195011204dc1148ecd1b1a098c312872b0472158c01e85690c9a2a0201ecea116a900b648388c1006a04540168ab7002621940ff8867004500b601a8013118200f429c80550ff600b408a8da515c500b602a87fb0efe1da4009803d0a7623040cc8539005a099c01a81ff0722016c16a843b1ed21364078844f077202dc144837700ca1b3c72b8fa9011a01bc0d34065822a223202ac2d51182004c01a803d00aa0e4470a853b032e14e4016826703fe149c332843b0fe243ec3958139027601b403c846508ba14b4032844f0f0a1df43b688011ed2016c05b8fa9111a111203cc06d1182004c01a803d00aa385487d813b0272099c293866508761cac3f883910a76065c29c802d03fe01e4032844f06ea1e143be876d10023da402d80b71f52223436f87610d8614b41eb855306a501e6460801304ce00f429c853b006a015470a87f10a4e199421d872b00da0e4432b807907721db4401805b16b101e60098377118200f40cc802d025213e424a87910e6e1354203888920f901b608a803480ab04542938ac5087614ec29c8ae305c219d4400877d089e099c332843b0e56195c570403d9182099c00985270cca015401e8ac5087601e4395403d80aa00f42cf85931182099c01a81ff00260b54293866508760cd43e9868f1eda0b1c7ef872b022e1ef422e86570ede1e1c1dc80f1016e040c0ef403d807a10ec16a403d9182099c293866500aa00f43954055806a23043da80551eda0b5202dc2e10cf9015602a811515c501561708e22807b241c00985270cca0e442e38e0305aa0cd43e98f6d058e3f7c3d787bd06ee11743b783b9016e17e41ed805a806b004c46085270cca00d416a843b007a21bc43689ab151e17240cd826705be079c03680e31d0e082410681d300e6015404780f90dbe0a2c34887250e7e1cec09c87bb1b5a1cac2a08fbf06621b0c36b82ad0115038e21d873102b201e632c8ae080e7079c16f82670336172421d86d30d8a1b7c391807301ee01e410687310e5a1d6c0ac8dad05923efc09d82a5011615040c483310d7d022e2aa81ba80f30154047407383ce0b7c133819b0b921a44325813b011d01b62bb8ae080ab0b7c036839b00f100f601a82d50876004c46085270cca0e442e3833501c613dc878819b037201cc1638fdf0f5e1ed43de8029011612fc24283770ede1e1c1dc84d901e2100409e8131007a048c02a87730ece117432b81de807b1004433803d03ce17e470141318aea00f2091c0730f7a1e1c26c80f701e2171c1c883350ede0ee421d819b0f5e0ddc163808b0d1e01b401487b51fbe149c67c80550e0a1d5c091841f0bfe04c442e413d956e22340ad845d0fd5038e2b380e3139e09c44da813d1eb6274a09ec4a5138a20b40a640e38b8e066c3e98aa905be038a01ac907124e004c01a89d70ae22752011c3350b8e0e4417386750046200c40087bb0eda1df47b683bd213e03c40cc806d06ea02dc7314035918206e40cd80730d1e0b1c3de813701121e1c26c82af01ea2a1417a816a8027241c00988c10a4e19941c8892708761d5419a86ab07d6375475387b50f7a38543c390fb09b201b407b80350912116c22e83250e56099c13488891ee500d649388c100260ad421d83eb1d4e0e4401a841106e637543de878701e2101424a90e30f21013626e80c71fcd004e58c8adf08762304293866507220cd42e386ab07d6375475380350f6a1ef41b984f91c2a1e1c87d84d901e201b407b804d10fa004c3cb870b040211744a1813c809b23046ea87bd0f0e136407b86ab0f6a385487d806d066a10ec078875b10020fac7538391006a13e42008373090a12fc05b80290b8e149c332804d02da366401e888d002639a43858122807b00f428d416d9baa1ef43c386ab0f6a385487d843b01e23a9c1c8803506e602dc0148fa90dbe2214369404d918237543de878709b203dc35587b51c2a43ec036833508760fac7538391006a13e41b980b70052171c2938665009a004c385816d1f521b7c3718757083e0f6c1eb813d1c060c940f486c282db1994293843b07220cd42e386ab07d6) (ReplayFast.packedGroup 6 0x205c44788ad117a079c16d86670bca102c12c88570b861f5c3ef87430e5e114c3658f110586434c1c78393072e0c84137826d088a0d3200cc05700421c9c01c80170e4244644c6842d0032017c79082371ad5017e010805f0d421264057405f804202fa02bc05705f6437c00b805705f6285c07e811500421c9c01c84cb1c2620343a1805f111e22b400f8f11115e04dc0e4405f856a22947df88ec80af005c010818d00be12fc27990df01fa045401087270072005c04382b5122a229402b88ec810f223c45688b1117e007c0a988af101a0814376405f8042063480b80fd022a1c9c00b8d9f00be021c15a888f115a22c400f88ae810f24544528903003e23b202fc9191152255c16a88c1084e241a01cc05f00720bec00782b5115a0c0c455405f85ea00e601c800521520ff407e8115002e008400c818f02ce199c18181e711aa234446b88c7011a231201cc039202e005c010872701fa00b482288b11172139445a88bd064e22fa007c00f12bd00e607e9047007200841808727002e367c21681151c86262c24c80e900be42047dd825a80730bd401c8301208e025441e403985ea16b41808021208e1abc22b8623096e05c40aa80d301d2001c01c88d4802f3674016802101fa005c393808713e62a8454f8a9722320ff447b87071539021e0108727013e22b447688eb22320ff4320814b1a62239a00bc0fd1b3a005c04380a900421c9c88c8115114622a444a8141023602da054c017005a04544474087822a367401683a709ce3f5425c888f0c5e008439381151f5e126488c82fb010e03a471e817d01e60c74681408785f605441a14017822a367401683a700420b6c04384e71faa1c9c24c84b90c5e08fc1fe82fb01e6017c31c8151002d021e6ce802d0042021c054818d1181021e0168021031a22f2016c02d00c30ad4007402fa08a0ad408c8966802b234476d880d0d8e00541748418802b2554017868d0042005416d8086802b008412c85c30bc61a3446882af1db61924183881100c21e6442b8015143a27d47608745140100562b3802122320df407880cf1eb60052078c02108221c9a017c5e305ae03c401788d1055e366c51282f513e900be17d80f701e200bc8098b4881ef03c418282ef155d00be40a86cb101a1d0c40887990e6603c417d82ef110200bc55740f185ae23442e185e30c920c1c6f040a58bc2422c05240e39c6a3dfa009c4c10025034e0108726819304cc85540c5835a2692010c021035502de49188df02ae2262055c1151151008601087208057179c4504021870200ac010895e8153055c05580ce8057045405488a3018a405c05480b7022a0c14809889f005603040c28263033e037a05bc115018a405c054889f019203ac05b40c9818a405c054889f0ae200ac00290a901d6404c6e38811101e06b43dd816922362652062c2fb022a02a4060c2b5111d02de0b18dc6815302a41dd40b381fa00da054c2b101520c0451f82b5208e416c45540a984b202a46e388d10ba20ad486c8f9f13b502a6158830503ce0eec2f182592026371c40888d1202e170c16b80c8813b1ad451f86bc80cf019c4b3800f12ca16fc05b867280cf00844a5809d122a102c2f281ab00ce003c35e811312ca425445280e305ba23b402d86a51e0902760d58067001e19ac4b2809d11ae229433c87fb1b5a39d43fe88ec80cf00844a58903001e259435e8113097e019c010894b1206104400786bd0226139c272842d000e08dc6b6406792823c5c492400f8356045445280211296019c4818411001e259c2f1885701661f52007c115114a0964010894b00ce240c20885c105f6249405482db03ce305c062898d018225040078914818b08dc24c8d6b1c7a34da060c5f3022a22940f380211296019c4928903082217046ce84e91282235c3668e75032a1d1c3b68447018a15444a940a98e3223b2010c0c112ca00844818067a232019a010c0c112ca00844b385e3022a22940ab88ed21b203f44a083911cf224cc05488110f3237e470f856701a61daa054c0210152259a060c0c10042386a060c0c1117e1c844b280f105de193c6a6892512820ba44528011217e3fc448140f18042259c2f180c1117e1c844b288ed02120b7445280e385ee3532060c0c101c60bd408a8d4d05ca2292071c0c10042259c08c88ed1dae254c85c8115114903064b2802112ce0b9c20c80b78ff602ce6c480a99db6235a010ca3f004225943908067833a22fa010c02109c224540338941097e16fc060402180ce250451f80210166245410780310152259405b87510a9223b2010c06712820e5451f8efd12b6178401089650b7e431c49984cd0183291449240b782aa05446a682dd05ce23b431488be80cf28fc26d8efd12b6019c51a82130756051c0038933122a0d8428f834b1ac6359c096845f199d02ce48a82f91265008608a87211e72229445f802112a6030417a88ec81531c84162409b84ea0684149409985de0544314409785ce22ca04ac5f5208d023e71a863d098a015421d826315de0d0c3bf9122811b17041c780b280db066c036408b8822210a044c0991599021e35d8d4c80ff18f421d81f31c89003e2f2800e80f3284c17c8a0880eb22a444e84cf113501ce03988f311ea01c448140739e2e2c5a037c2ff03c63532036c5c70fa501962df810a80b7)))) (q (q (ReplayFast.packedGroup 6 0x408a8017113900364c1803f12dd002e05580018302003c00691190026008439385d7056a00540058003001a008439380130bae446415a80150002190c00f803113d1007e00680210e4e004c88c82b5117a1f844584001856a008400f87f50fde1ccc3cc8dff0f021bcc071832f0046000415a91190bae282c6fe8401117a22e412c85710b19000688c90d9202e3acc2a882d7032a000401c874b1411000608a8669073a0002011d119001700844f0800a803f007c15a91190fc222f200fd119003e38440108e350ace0ad445a8f5b11761c6c45e401f856a446445840159c6a10ec038863d098a015409a8aef009604943bf87ed080202ec0718dc908a23844197836d01b203ec0ea8dfd0dea20fc6c240138046003601087270026000c00b8059002a24a400f82fb1b6a003400b8110803f0bec00f8167002e199c0f382db1a9a09145668b2d12be173c19a841102c22cbc012827715d1009632984e91eb60d5c03491171c1d007e00b803703ce0b6c012860d0c26012402281d90112007c30581cb04221d6c7248dd5102a159c2f38f5b043a2cba01bcaa515122a8c55380d10b0e39ac0218a90804b0bec00b81e705b6305c024804503b2022400f8211036a29b44048e6b0d82087200ac013006e0162009c0130b9e034c00a803d004a01040078057005e0ac453c4057804238d400b8121048a1d642c3868505f21744579404180ae0054012803d01a6004c2e783910cca000c17d804112be2c9c550825903ce029202bc0150e32009600980d3002a0094051403d8026034c00a8025007a028a020c017048a00bc6a682db153d00f600b800f048a008471a86851dfa174425f869d0e2900de0108719130d009634680a115a2411a00ac0d30026005401b82b500da00fc01288d0806f034c00a8013117e131405080211c6a057c34e807f13c9005600a80d30026000c00b8021006e089c45f8e35048a1d6403c4037856a257c00ac0d30026005401e802f001d00560698013002a0184019c8bf005f104400b810f0df50056069801311820ad454190d9005e2ad2009c0150026000c47b88af00421c9c17d8033006b023c4814033801e0084393801700662a3c12282f915161f84543403385f6005c16d8d4d048a241a00ac013002a22ba014caf911d1005641380210e4e1ff421d813705ea07dc6c18301038a241a009c2b51205000e0168029000622fa005c00b144d000e0698003002a00d424380290026130408a82fb006e0104390895f0066269c6a48d7705b61a8482d8a8c8067121c2608032808311640108498806f00a40018966806b034c0018013006a11640108236806b005447a8ead1c2a1eb400a88f50982140420889228053004c0698003002a00a44808ead0f3e1df43c689230c820ac409740298916005422c830911ea005c0108499010a35e2009c0d30006005421e84c10cca116408a80210bae446401a86331dae00a4035864109161aec00380370bda19447ae856711661fcc6bb8c431daa1fb481b87891aaa0aa40094037a23222ec88c848b022a1f4201ad119117244642eb83b101a6000c00a843d09820454014806b0c82122c18883271a621fd43f787ed065e1e643c087891f1e11ac1b28323006e0d3c3af86f10e72143c4248034806f02c438d84011bfa25c2014d1191179005600a8023a232016200ac0290046045400b8015165a2724566895f0822247475c8ee70f0a165c3cc8856802b008435d8017002900a600b87210429008e0118028805f0b6c0f382591c821b343a381950f3237742b387dc80473b5c00b8015002e251200ac2451239000e069800300460054014c017128100563198029002a3a42014c459019e009602e895e8047034c001802308b20094067868d004218cc08f402589921a3401280b3005210f473687a3005e1e92014c025002e2472012c2b5002e01fc08d8a188047000c2e88685002b1a34006c0210d75000e0018021000a1a3417d88c2800700dc06984c9022a22fc245800310aa0052001c037117e034c26480410562008c21e80031cda1e8c0064023802e2862001c0d3006e010445f8057004a000c3c7800d80521e92001c43d0916191c26481151f1e11ac23680290d2e1e94408880f0d921eec3998783001a0aec01182b900be141405e800280bf1d3c34b4025822a00944b94029860a276a012c2db13e1000e1b5807d0006041c37f8d85058220d430a88408007000c06d80cb1e15008e15d82b906d6198c0b9831b062a0c7c34b880f00521bfc083802501ba030c01187e4805336141608029040e20d202bc43d0c8e132457780570efe04ba020c8bf0916191c346845900420bd4059843900f605bc09a8017116d00de06986470992198c08a8017008200dc16c8267060a182c34b880d0e86156c44f810d087a247201bc0d30082005c01b82b51531015e3c5878d1bfe203c3df859704bd010632384c90d1a116400b80210cd2121c21c8057019e175c02f814f00962bbc0b784010efe3adc1978a21079637f487984eb0932010202fc27f00b3005c10a40578872121c13f86470992045400b82150722015434e814f1c7e0164467843100962bbc44f8317076a0edc14085990901005600a889e807327bc15a8a94803305fc045899d0816269200bc0210e4e00e400b802d022a03f400c88b11032) (q (ReplayFast.packedGroup 5 0x2d43378031008e0592018c5d503e209e40fd81a3020207ba00ec2e7004a0024010801101ca004c05a82d704e642fc78281a9013602640018301004e00742fb801f03d62774017c0150a3e14840648342803f137402780e6803b00847828301004a0024139800305ae026c173801101ca004c00e805301221954705893c803b00847828301004a0024173801101ca004c34681eb01723d0200bc5cb1c021d947af8e0b086e047445d804d1161004e0128021005e2514004801105ae004c85f81a9026e01943398801002e0ac453b8a4f0256297a00bc12715c1004e173822680130b9c0128017005e002400988bf13fe27f4502863d003e280a009c02105ae0ba41738025002e00bc00480310026007485f403192de26844d189a71356023c47a4009805e004c01080091e8a00760708151014d0026017872705ce009445b830f05ce3a843fd8d890012230200bc021003a005c010801d0ffa007401282e9113a1c9c01882e905ae22a4262808f043226e2018c2e91149007601082e705d200744474017802e3c12017c2e705d200bc447802f0042007401282e7116e025c01082e705ae22bc6e7813705a100be3fe8020805b0c1c455402985ce03fa012c02105ae0202010c2dd02cd003651f8ea91c5a1104010800d000a018c0008187015a019a006c00d1235008e3fe81aa804328fc443401f898a093200ccd8f11e9005e06a805a80030004868401580020272009c0010d71003e3298a3f09be3712006c00109ee12fc26d84df100e24a449881051269002e000806e800b085c469400382923b32000c0030002045488c80131149000e0028001022a000c00689a480070014001800b002e0be44af8245030100360108727030200140008115002e00844e3895f0032014437d4005805a00140058001022a005c010897712f225cc006803312dd00360008005002601aa002c001022a2264002800b00020454452801704890016005800305f200140008115002e446417d8685037e168c2dd8e29097e034c00681810e0e18644e4400d8002045400b88f513420314041899c8007002c0008003022a005c01089bd137e27040068975223223dc4db802f138500360018001022a0ad44e1400b80421c9c000811501be003c005800d060a1e943d184c500020454010843b01420024254880d0b3e1d0c40e801f117e25bc2eb8014803f008488c82fb00690036007800b00020454010800d132e0ad44b682fb011e2652009c11501810036005800f0166007c00982f50002045400690a90c3e00a4000811501d5007e000811501d60282009c2f5000204540109119011e269c56880a0801f) (ReplayFast.packedGroup 4 0xc33b88050d92200c39981e70b9a002c51d83010d5e12fc0498503062e035c10586f50dc213b2006c00101da0af4309843b087228ec46688cb012a0c0422b400983fe0af40044007830e005c0068a3f03fe0af400082591a7e003c003801303ea005400240178002061c09f80a2802b006c0334013819a0982008c0151a99002e171807680130054005400385d20094001889d0042002400182e9004622a2004c00305d200240088d8f002d004631e88a48013008400881450d1a000c004802505ce0ba416b80130032223c139889101d615ac3db802b097e01d41ab80c708f500660088137101a164400bc00305d22262009c00305d2225a008c00300423d14014400380260b9c00188bf0c7a007401080111d9a363413183010b1e277c36e8a0e80230b9c00188bf003a004c0048021002204dc0168017115d000e00c801d00261a3401080b50012004416b8273217e3c140d4809b0132000c09b83010bee009c11d87b1003e12fc0174019803a004c00480210022006485f813700e613444798dcf1211006600e80130012008400882e7117e00c431e801913f500c6173801d00263804458401d802600840048011004a0b9c00e89e301de00c450385eb034a3e42018c013004a0b9c00e89e3060e22fc01082d70062285485d8a188063))) (q (ReplayFast.packedGroup 2 0x89417b8010800b005c000800501da2322002c00d0002001c07680090bea235c000872701da207c001867710021df46e4878310061ccc13f81e70b9a38d4227845101ea0014131860f1c2207540eb800e800b0004001867710021df4228844f0cc218ec00586510009003e307826f1c220dc415d8e8e8017) (q (ReplayFast.packedGroup 1 0x1401180a30002001c001806702ba0c1c45582b500cd001600380050075001e002800711da001489580078002000c1778010800b06ac0008003000a) (ReplayFast.packedGroup 0 0x30e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21563 : (runProg 6 (evenMask 217) (s21563,get4 s21563 0) p21563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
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
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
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
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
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
  intro h15 h28 h32 h46 h58 h64 h78 h79 h87 h91 h96 h106 h110 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s21563 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3876,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1077,Z5357,Z1077,Z1077⟩,⟨Z2030,Z6442,Z2030,Z2030⟩,(R Z2880 u64 64)⟩,⟨⟨(R u65 Z214 65),Z4687,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1294,(R (R Z5505 u91 91) u120 120),Z1294,Z1294⟩,⟨Z2240,(R Z6883 u64 64),Z2240,Z2240⟩,Z3199⟩,⟨⟨(R u78 Z478 78),(R (R (R Z4998 u15 15) u79 79) u120 120),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1553,(R Z5749 u120 120),Z1553,Z1553⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7478 u64 64),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3428⟩,⟨⟨(R u1 Z819 1),(R Z5088 u91 91),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u68 Z1857 68),Z6054,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2713 u120 120) u124 124),(R (R (R Z7851 u46 46) u64 64) u110 110),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4064 u15 15) u79 79) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1118,(R Z5404 u120 120),Z1118,Z1118⟩,⟨Z2057,(R Z6598 u64 64),Z2057,Z2057⟩,(R u121 Z2936 121)⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R (R Z4916 u15 15) u79 79),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u28 Z1344 28),(R Z5556 u124 124),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R Z2293 u124 124),(R (R (R Z7033 u46 46) u64 64) u110 110),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3247⟩,⟨⟨(R u28 (R u4 Z560 4) 28),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u28 (R u4 Z560 4) 28),(R u28 (R u4 Z560 4) 28)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5803 u120 120),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2504 u110 110),Z7572,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3496⟩,⟨⟨Z895,Z5130,Z895,Z895⟩,⟨(R u117 Z1905 117),(R (R Z6154 u46 46) u110 110),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2736 53),Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4289,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u87 Z1164 87),(R Z5443 u91 91),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u121 Z2123 121),(R Z6670 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z365 68),(R (R Z4951 u15 15) u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1459,(R Z5667 u106 106),Z1459,Z1459⟩,⟨Z2402,(R (R (R Z7169 u46 46) u64 64) u110 110),Z2402,Z2402⟩,Z3318⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R (R Z5033 u15 15) u79 79) u124 124),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1761,(R Z5854 u124 124),Z1761,Z1761⟩,⟨(R Z2585 u58 58),(R Z7687 u64 64),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3589⟩,⟨⟨Z970,(R Z5161 u120 120),Z970,Z970⟩,⟨Z1954,Z6270,Z1954,Z1954⟩,(R u53 Z2756 53),Z3786⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4386,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5473 u91 91),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2198,Z6740,Z2198,Z2198⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z4970 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1507,(R Z5706 u124 124),Z1507,Z1507⟩,⟨Z2435,(R Z7397 u64 64),Z2435,Z2435⟩,Z3376⟩,⟨⟨(R u78 Z692 78),(R (R (R Z5052 u15 15) u79 79) u120 120),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1817,Z5962,Z1817,Z1817⟩,⟨Z2660,(R Z7822 u64 64),Z2660,Z2660⟩,Z3645⟩,⟨⟨(R u68 Z1015 68),(R Z5318 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1998,Z6350,Z1998,Z1998⟩,(R u53 Z2807 53),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3880,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1098,(R Z5369 u120 120),Z1098,Z1098⟩,⟨Z2036,Z6470,Z2036,Z2036⟩,(R Z2885 u64 64)⟩,⟨⟨Z228,(R Z4727 u124 124),Z228,Z228⟩,⟨Z1305,Z5524,Z1305,Z1305⟩,⟨Z2245,Z6910,Z2245,Z2245⟩,(R Z3208 u110 110)⟩,⟨⟨(R Z515 u15 15),(R (R (R Z5002 u15 15) u79 79) u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1566,(R (R Z5758 u106 106) u124 124),Z1566,Z1566⟩,⟨Z2486,(R (R Z7484 u46 46) u110 110),Z2486,Z2486⟩,Z3445⟩,⟨⟨Z833,(R Z5094 u91 91),Z833,Z833⟩,⟨(R u68 Z1863 68),(R (R Z6086 u46 46) u110 110),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R (R Z2717 u120 120) u124 124),Z3716⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4092 u15 15) u79 79),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1123,(R Z5408 u120 120),Z1123,Z1123⟩,⟨Z2067,(R (R Z6614 u46 46) u110 110),Z2067,Z2067⟩,(R u121 Z2941 121)⟩,⟨⟨Z334,(R (R Z4920 u15 15) u79 79),Z334,Z334⟩,⟨Z1353,Z5571,Z1353,Z1353⟩,⟨(R Z2316 u46 46),(R Z7052 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3259⟩,⟨⟨(R u28 (R u4 Z566 4) 28),(R (R Z5021 u15 15) u79 79),(R u28 (R u4 Z566 4) 28),(R u28 (R u4 Z566 4) 28)⟩,⟨(R u65 Z1692 65),(R (R Z5811 u120 120) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7626 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3505⟩,⟨⟨Z908,Z5136,Z908,Z908⟩,⟨(R u117 Z1913 117),Z6182,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2741 117),Z3753⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4315 u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z1169 87),(R Z5448 u91 91),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R Z2131 u106 106),Z6682,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u68 Z372 68),(R (R (R (R Z4956 u15 15) u79 79) u91 91) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1472,(R Z5677 u124 124),Z1472,Z1472⟩,⟨Z2407,Z7232,Z2407,Z2407⟩,Z3337⟩,⟨⟨(R u78 Z633 78),(R (R (R Z5038 u15 15) u79 79) u120 120),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1765,(R Z5860 u124 124),Z1765,Z1765⟩,⟨Z2607,(R (R Z7759 u46 46) u110 110),Z2607,Z2607⟩,Z3595⟩,⟨⟨(R u4 Z980 4),(R Z5169 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1971 u110 110),Z6298,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u53 Z2760 53),Z3799⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4475 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1244 57),(R Z5482 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2210,(R Z6747 u64 64),Z2210,Z2210⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z4974 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1515 32),(R Z5729 u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2444,(R (R Z7430 u46 46) u110 110),Z2444,Z2444⟩,Z3385⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5056 u15 15) u79 79),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u4 Z1827 4),Z5990,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2667,(R Z7832 u64 64),Z2667,Z2667⟩,Z3671⟩,⟨⟨(R u53 Z1041 53),(R (R Z5323 u91 91) u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2010,Z6378,Z2010,Z2010⟩,(R u53 Z2818 53),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3884,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1104,(R Z5381 u106 106),Z1104,Z1104⟩,⟨Z2044,Z6534,Z2044,Z2044⟩,(R u57 Z2927 57)⟩,⟨⟨Z251,(R (R (R Z4906 u15 15) u79 79) u91 91),Z251,Z251⟩,⟨(R Z1335 u92 92),Z5534,(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2258,Z6943,Z2258,Z2258⟩,Z3231⟩,⟨⟨(R Z543 u91 91),(R (R Z5007 u15 15) u79 79),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1609 32),(R (R Z5776 u106 106) u124 124),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2490,Z7506,Z2490,Z2490⟩,Z3471⟩,⟨⟨(R u65 Z851 65),(R Z5101 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1879 53),Z6102,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2724 53),Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4112 u15 15) u79 79) u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1127,(R Z5416 u124 124),Z1127,Z1127⟩,⟨(R Z2080 u120 120),(R (R Z6638 u46 46) u110 110),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z341 4),(R (R Z4941 u15 15) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5578 u124 124),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2321,Z7112,Z2321,Z2321⟩,Z3293⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5025 u15 15) u79 79) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1720,(R (R Z5832 u120 120) u124 124),Z1720,Z1720⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7656 u46 46) u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3530⟩,⟨⟨Z915,Z5143,Z915,Z915⟩,⟨Z1924,Z6210,Z1924,Z1924⟩,(R u117 Z2747 117),Z3762⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4326 u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u87 Z1179 87),(R Z5455 u91 91),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R (R Z6698 u46 46) u64 64) u110 110),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4960 u15 15) u79 79) u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1497,(R Z5690 u124 124),Z1497,Z1497⟩,⟨Z2415,Z7280,Z2415,Z2415⟩,Z3352⟩,⟨⟨(R u78 Z679 78),(R (R Z5042 u15 15) u79 79),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1789,(R Z5866 u124 124),Z1789,Z1789⟩,⟨Z2611,(R Z7768 u64 64),Z2611,Z2611⟩,Z3620⟩,⟨⟨(R u28 (R u4 Z987 4) 28),(R Z5184 u124 124),(R u28 (R u4 Z987 4) 28),(R u28 (R u4 Z987 4) 28)⟩,⟨(R Z1975 u110 110),Z6318,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u117 Z2784 117),Z3808⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4551,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1256,(R Z5487 u91 91),Z1256,Z1256⟩,⟨Z2220,(R Z6792 u64 64),Z2220,Z2220⟩,Z3158⟩,⟨⟨(R u65 Z431 65),(R (R Z4978 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1533,Z5738,Z1533,Z1533⟩,⟨(R Z2451 u79 79),(R Z7452 u64 64),(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3413⟩,⟨⟨(R u32 Z777 32),Z5077,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u4 Z1834 4),Z6010,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2677,(R (R (R Z7839 u46 46) u64 64) u110 110),Z2677,Z2677⟩,Z3680⟩,⟨⟨(R u117 Z1058 117),(R Z5330 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2021,Z6394,Z2021,Z2021⟩,(R u117 (R u87 Z2845 87) 117),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4059 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1113,(R Z5393 u120 120),Z1113,Z1113⟩,⟨Z2050,(R (R Z6554 u46 46) u110 110),Z2050,Z2050⟩,(R u121 Z2931 121)⟩,⟨⟨(R u78 Z269 78),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1339,(R (R Z5548 u106 106) u124 124),Z1339,Z1339⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z7000 u64 64),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u4 Z551 4),(R (R Z5011 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 (R u28 Z1617 28) 32),(R (R Z5785 u106 106) u120 120),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨Z2500,Z7554,Z2500,Z2500⟩,Z3488⟩,⟨⟨Z879,Z5113,Z879,Z879⟩,⟨(R u53 Z1888 53),Z6130,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u53 Z2729 53),Z3732⟩⟩,⟨⟨⟨Z88,(R Z4132 u91 91),Z88,Z88⟩,⟨(R u87 Z1160 87),(R Z5422 u91 91),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u57 Z2086 57),Z6654,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R u4 Z351 4),(R (R Z4946 u15 15) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5657,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R Z2345 u110 110),(R Z7157 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z618,(R (R Z5029 u15 15) u79 79),Z618,Z618⟩,⟨Z1735,(R Z5839 u120 120),Z1735,Z1735⟩,⟨Z2573,(R Z7681 u64 64),Z2573,Z2573⟩,Z3560⟩,⟨⟨(R Z940 u23 23),(R (R Z5153 u106 106) u120 120),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1945 u46 46),Z6226,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u117 Z2752 117),Z3778⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4359 u91 91) u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 Z1197 32),(R (R Z5467 u91 91) u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2189,Z6716,Z2189,Z2189⟩,(R u28 Z3061 28)⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4964 u15 15) u79 79) u91 91),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u32 Z1501 32),(R Z5698 u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2429,(R Z7292 u64 64),Z2429,Z2429⟩,Z3359⟩,⟨⟨(R u78 Z684 78),(R (R (R Z5047 u15 15) u79 79) u120 120),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1813,(R Z5872 u124 124),Z1813,Z1813⟩,⟨Z2634,(R Z7802 u64 64),Z2634,Z2634⟩,Z3635⟩,⟨⟨(R u68 Z1002 68),Z5192,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1984,(R (R Z6334 u46 46) u110 110),Z1984,Z1984⟩,(R u117 Z2788 117),Z3828⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4612 u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1279 121),(R (R Z5499 u91 91) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2236,Z6871,Z2236,Z2236⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z456,(R (R Z4994 u15 15) u79 79),Z456,Z456⟩,⟨Z1544,(R Z5744 u124 124),Z1544,Z1544⟩,⟨Z2459,(R Z7467 u64 64),Z2459,Z2459⟩,Z3422⟩,⟨⟨(R u78 Z799 78),Z5081,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u68 Z1848 68),(R Z6028 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2681,(R (R (R Z7845 u46 46) u64 64) u110 110),Z2681,Z2681⟩,Z3691⟩,⟨⟨(R u117 (R u87 Z1065 87) 117),Z5339,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2026,Z6426,Z2026,Z2026⟩,Z2865,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3877,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1082,(R Z5359 u120 120),Z1082,Z1082⟩,⟨Z2032,(R Z6446 u64 64),Z2032,Z2032⟩,(R Z2881 u64 64)⟩,⟨⟨(R u65 Z218 65),Z4707,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u28 Z1299 28),(R (R Z5507 u91 91) u124 124),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2241,Z6898,Z2241,Z2241⟩,(R Z3205 u110 110)⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4999 u15 15) u79 79) u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 Z1554 32),(R Z5753 u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z7479 u46 46) u110 110),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3430⟩,⟨⟨(R u1 Z823 1),(R Z5090 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1859 68),Z6074,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R (R Z2714 u120 120) u124 124),Z3710⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4081 u15 15) u79 79) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1119,(R Z5405 u124 124),Z1119,Z1119⟩,⟨Z2058,(R Z6600 u64 64),Z2058,Z2058⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z303 u15 15),(R (R (R Z4917 u15 15) u79 79) u120 120),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u28 Z1347 28),Z5560,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7035 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3256⟩,⟨⟨(R u4 Z561 4),(R (R (R (R Z5017 u15 15) u79 79) u106 106) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u1 Z1663 1),(R Z5804 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2506 u110 110),Z7576,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3498⟩,⟨⟨Z897,Z5131,Z897,Z897⟩,⟨(R u117 Z1907 117),Z6162,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2737 117),Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4310,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u87 Z1165 87),(R (R Z5444 u91 91) u106 106),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u121 Z2125 121),(R (R Z6673 u46 46) u110 110),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4952 u15 15) u79 79) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1469,(R (R Z5669 u106 106) u124 124),Z1469,Z1469⟩,⟨Z2403,(R Z7172 u64 64),Z2403,Z2403⟩,Z3321⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z5034 u15 15) u79 79),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R Z1762 u106 106),Z5855,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2600,Z7736,Z2600,Z2600⟩,Z3591⟩,⟨⟨(R u4 Z973 4),(R Z5162 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1957,(R (R Z6278 u46 46) u110 110),Z1957,Z1957⟩,(R u53 Z2757 53),Z3787⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4388,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1235,(R (R Z5478 u91 91) u124 124),Z1235,Z1235⟩,⟨Z2200,Z6742,Z2200,Z2200⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z4971 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1509,Z5707,Z1509,Z1509⟩,⟨Z2438,(R Z7410 u64 64),Z2438,Z2438⟩,Z3380⟩,⟨⟨(R u78 Z695 78),(R (R (R Z5053 u15 15) u79 79) u120 120),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1818,Z5966,Z1818,Z1818⟩,⟨Z2661,(R Z7826 u64 64),Z2661,Z2661⟩,Z3647⟩,⟨⟨Z1023,(R Z5319 u91 91),Z1023,Z1023⟩,⟨Z2004,Z6362,Z2004,Z2004⟩,(R u53 Z2808 53),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1100,Z5371,Z1100,Z1100⟩,⟨Z2038,Z6474,Z2038,Z2038⟩,(R u57 Z2920 57)⟩,⟨⟨Z244,Z4730,Z244,Z244⟩,⟨(R Z1313 u58 58),(R Z5528 u120 120),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2248,Z6914,Z2248,Z2248⟩,(R Z3209 u110 110)⟩,⟨⟨Z517,(R (R Z5003 u15 15) u79 79),Z517,Z517⟩,⟨(R u87 Z1594 87),(R Z5759 u106 106),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2487,(R (R (R Z7485 u46 46) u64 64) u110 110),Z2487,Z2487⟩,Z3446⟩,⟨⟨(R u65 Z840 65),(R Z5096 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1864 68),Z6094,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R (R Z2718 u120 120) u124 124),Z3718⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4109 u15 15) u79 79) u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1124,(R Z5409 u124 124),Z1124,Z1124⟩,⟨Z2071,Z6622,Z2071,Z2071⟩,(R u121 Z2942 121)⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4937 u15 15) u79 79) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1358,Z5572,Z1358,Z1358⟩,⟨(R Z2318 u46 46),Z7079,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3260⟩,⟨⟨(R u68 Z574 68),(R (R Z5022 u15 15) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1698 65),(R Z5820 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7627 u46 46) u110 110),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3517⟩,⟨⟨Z911,Z5137,Z911,Z911⟩,⟨(R u117 Z1914 117),Z6194,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2742 117),Z3756⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4316 u91 91),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u87 Z1172 87),(R Z5449 u91 91),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2138,(R Z6686 u64 64),Z2138,Z2138⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4957 u15 15) u79 79) u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1474,Z5681,Z1474,Z1474⟩,⟨Z2409,(R Z7256 u64 64),Z2409,Z2409⟩,Z3339⟩,⟨⟨(R u78 Z634 78),(R (R (R Z5039 u15 15) u79 79) u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1782,(R Z5861 u124 124),Z1782,Z1782⟩,⟨Z2608,(R (R Z7763 u46 46) u110 110),Z2608,Z2608⟩,Z3596⟩,⟨⟨(R u4 Z982 4),Z5171,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1972 u110 110),Z6302,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u53 Z2761 53),Z3801⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4503 u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1248 57),(R Z5483 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,Z6761,Z2212,Z2212⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4975 u15 15) u79 79) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1518,Z5730,Z1518,Z1518⟩,⟨Z2448,Z7431,Z2448,Z2448⟩,Z3386⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5073 u91 91),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u4 Z1828 4),Z5994,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2668,(R (R Z7833 u46 46) u110 110),Z2668,Z2668⟩,Z3674⟩,⟨⟨(R Z1044 u23 23),(R (R Z5324 u91 91) u124 124),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2012,Z6382,Z2012,Z2012⟩,(R u53 Z2820 53),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,(R Z5386 u120 120),Z1105,Z1105⟩,⟨Z2045,Z6542,Z2045,Z2045⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z254 u14 14),(R (R Z4907 u15 15) u79 79),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1336 u92 92),Z5536,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2264,(R Z6945 u64 64),Z2264,Z2264⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R (R Z5008 u15 15) u79 79) u120 120),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R (R Z5779 u106 106) u120 120),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2497,(R (R Z7508 u46 46) u110 110),Z2497,Z2497⟩,Z3472⟩,⟨⟨Z859,Z5104,Z859,Z859⟩,⟨(R u53 Z1883 53),Z6106,(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R u53 Z2725 53),Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4119 u15 15) u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1128,Z5417,Z1128,Z1128⟩,⟨(R Z2081 u120 120),Z6642,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R (R Z5581 u120 120) u124 124),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2334,(R Z7117 u64 64),Z2334,Z2334⟩,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5026 u15 15) u79 79) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1726,(R Z5833 u120 120),Z1726,Z1726⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7674 u46 46) u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3531⟩,⟨⟨Z916,(R Z5144 u120 120),Z916,Z916⟩,⟨Z1928,Z6214,Z1928,Z1928⟩,(R u117 Z2748 117),Z3763⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4328 u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z1180 87),(R Z5456 u91 91),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z2160 u58 58),(R (R (R Z6700 u46 46) u64 64) u110 110),(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u121 Z3037 121)⟩,⟨⟨Z387,(R (R (R Z4961 u15 15) u79 79) u91 91),Z387,Z387⟩,⟨Z1498,Z5693,Z1498,Z1498⟩,⟨Z2418,(R Z7282 u64 64),Z2418,Z2418⟩,Z3353⟩,⟨⟨(R u78 Z680 78),(R (R (R Z5044 u15 15) u79 79) u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1790,(R Z5867 u124 124),Z1790,Z1790⟩,⟨Z2621,(R (R Z7783 u46 46) u110 110),Z2621,Z2621⟩,Z3621⟩,⟨⟨(R u4 Z989 4),Z5186,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1976 u110 110),Z6322,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u117 Z2785 117),Z3823⟩⟩,⟨⟨⟨(R u1 Z192 1),Z4602,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u121 Z1268 121),(R Z5494 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2221,(R Z6828 u64 64),Z2221,Z2221⟩,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z436,(R (R Z4991 u15 15) u79 79),Z436,Z436⟩,⟨(R u78 Z1534 78),(R Z5739 u120 120),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2452 u79 79),(R (R Z7457 u46 46) u110 110),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3415⟩,⟨⟨(R u32 Z778 32),(R Z5078 u106 106),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u4 Z1836 4),(R (R Z6014 u46 46) u110 110),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2678,(R Z7841 u64 64),Z2678,Z2678⟩,Z3683⟩,⟨⟨(R u117 Z1059 117),Z5331,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2023,Z6410,Z2023,Z2023⟩,(R u117 Z2846 117),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4061 u15 15) u79 79) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,(R Z5394 u124 124),Z1114,Z1114⟩,⟨Z2052,Z6562,Z2052,Z2052⟩,(R u121 Z2932 121)⟩,⟨⟨(R u78 Z274 78),(R (R Z4912 u15 15) u79 79),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R Z1340 u92 92),(R Z5550 u106 106),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R Z2290 u106 106),(R Z7021 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3237⟩,⟨⟨(R u28 (R u4 Z554 4) 28),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u28 (R u4 Z554 4) 28),(R u28 (R u4 Z554 4) 28)⟩,⟨(R u32 (R u28 Z1618 28) 32),(R (R Z5787 u106 106) u124 124),(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨(R Z2501 u110 110),(R (R Z7557 u46 46) u110 110),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3489⟩,⟨⟨Z882,Z5114,Z882,Z882⟩,⟨(R u53 Z1891 53),Z6142,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u53 Z2731 53),Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4186,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u87 Z1161 87),(R Z5423 u91 91),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u57 Z2089 57),(R (R Z6658 u46 46) u110 110),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2999⟩,⟨⟨(R u4 Z352 4),(R (R Z4947 u15 15) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z5660 u124 124),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R Z2346 u110 110),Z7160,(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨⟨Z619,(R (R Z5030 u15 15) u79 79),Z619,Z619⟩,⟨Z1744,(R Z5843 u120 120),Z1744,Z1744⟩,⟨Z2576,(R (R Z7682 u46 46) u110 110),Z2576,Z2576⟩,Z3563⟩,⟨⟨(R Z942 u23 23),(R (R Z5154 u106 106) u124 124),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R Z1948 u46 46),(R Z6230 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2753,Z3780⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4367 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u32 Z1200 32),(R (R Z5468 u91 91) u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2194,Z6719,Z2194,Z2194⟩,(R u28 Z3062 28)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4965 u15 15) u79 79) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1502 32),(R Z5699 u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2430,(R Z7342 u64 64),Z2430,Z2430⟩,Z3372⟩,⟨⟨(R u78 Z686 78),(R (R (R Z5048 u15 15) u79 79) u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1814,Z5947,Z1814,Z1814⟩,⟨Z2635,(R (R Z7804 u46 46) u110 110),Z2635,Z2635⟩,Z3641⟩,⟨⟨(R u68 Z1006 68),(R Z5313 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1985,Z6338,Z1985,Z1985⟩,(R u117 Z2789 117),Z3829⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4619,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1280 121),(R (R Z5500 u91 91) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2237,(R Z6873 u64 64),Z2237,Z2237⟩,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R Z461 u14 14),(R (R Z4995 u15 15) u79 79),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u78 Z1545 78),Z5745,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2461,Z7472,Z2461,Z2461⟩,Z3424⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5085 u124 124),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u68 Z1851 68),Z6030,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2683,(R Z7847 u64 64),Z2683,Z2683⟩,Z3692⟩,⟨⟨(R u117 Z1067 117),Z5352,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2027,Z6430,Z2027,Z2027⟩,Z2866,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3878,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1087,Z5362,Z1087,Z1087⟩,⟨Z2033,Z6454,Z2033,Z2033⟩,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z219 65),(R Z4719 u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u28 Z1300 28),(R Z5508 u91 91),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2242,(R Z6900 u64 64),Z2242,Z2242⟩,Z3206⟩,⟨⟨Z493,(R (R Z5000 u15 15) u79 79),Z493,Z493⟩,⟨(R u32 Z1557 32),(R Z5755 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2479 u64 64),(R Z7482 u64 64),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3441⟩,⟨⟨(R u1 Z825 1),(R (R Z5092 u91 91) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u68 Z1860 68),Z6078,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z2715 u120 120),Z3712⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4083 u15 15) u79 79) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1120,Z5406,Z1120,Z1120⟩,⟨Z2061,Z6602,Z2061,Z2061⟩,(R u121 Z2938 121)⟩,⟨⟨(R u87 Z317 87),(R (R (R Z4918 u15 15) u79 79) u124 124),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u28 Z1348 28),(R Z5563 u124 124),(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨Z2295,(R Z7036 u64 64),Z2295,Z2295⟩,Z3257⟩,⟨⟨(R u28 (R u4 Z563 4) 28),(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),(R u28 (R u4 Z563 4) 28),(R u28 (R u4 Z563 4) 28)⟩,⟨Z1680,(R Z5807 u120 120),Z1680,Z1680⟩,⟨Z2507,(R Z7617 u64 64),Z2507,Z2507⟩,Z3501⟩,⟨⟨Z899,(R Z5134 u120 120),Z899,Z899⟩,⟨(R u117 Z1909 117),Z6174,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2738 117),Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4312,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u87 Z1166 87),(R Z5445 u91 91),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨(R u121 Z2126 121),(R (R Z6674 u46 46) u110 110),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4954 u15 15) u79 79) u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1470,(R Z5671 u106 106),Z1470,Z1470⟩,⟨Z2404,(R Z7201 u64 64),Z2404,Z2404⟩,Z3323⟩,⟨⟨(R u78 Z631 78),(R (R Z5035 u15 15) u79 79),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1763 u106 106),Z5856,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2602,(R Z7753 u64 64),Z2602,Z2602⟩,Z3593⟩,⟨⟨(R u4 Z976 4),Z5164,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1963,Z6286,Z1963,Z1963⟩,(R u53 Z2758 53),Z3789⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4417,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1239 57),(R Z5479 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2206,Z6743,Z2206,Z2206⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z4972 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1511 32),(R Z5722 u124 124),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2439,Z7421,Z2439,Z2439⟩,Z3382⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R (R Z5054 u15 15) u79 79) u124 124),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u4 Z1822 4),Z5974,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2665,(R (R (R Z7829 u46 46) u64 64) u110 110),Z2665,Z2665⟩,Z3649⟩,⟨⟨(R u53 Z1030 53),(R Z5321 u91 91),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2007,Z6366,Z2007,Z2007⟩,(R u53 Z2809 53),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1101,(R Z5376 u106 106),Z1101,Z1101⟩,⟨Z2040,(R (R Z6478 u46 46) u110 110),Z2040,Z2040⟩,(R u57 Z2921 57)⟩,⟨⟨(R Z249 u14 14),Z4731,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1322,(R Z5529 u124 124),Z1322,Z1322⟩,⟨Z2254,Z6934,Z2254,Z2254⟩,Z3211⟩,⟨⟨Z523,(R (R Z5004 u15 15) u79 79),Z523,Z523⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5774 u106 106),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2488,(R Z7487 u64 64),Z2488,Z2488⟩,Z3469⟩,⟨⟨(R u65 Z843 65),(R Z5097 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R Z6098 u64 64),Z1871,Z1871⟩,(R u53 Z2721 53),Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4110 u15 15) u79 79) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1125,(R (R Z5412 u120 120) u124 124),Z1125,Z1125⟩,⟨(R Z2077 u120 120),Z6630,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z339 4),(R (R Z4938 u15 15) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1359,(R Z5574 u124 124),Z1359,Z1359⟩,⟨(R Z2319 u46 46),(R Z7081 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3261⟩,⟨⟨(R u68 Z577 68),(R (R Z5023 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1706,(R Z5825 u124 124),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R (R Z7629 u46 46) u64 64) u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3527⟩,⟨⟨Z913,Z5141,Z913,Z913⟩,⟨(R u117 Z1917 117),Z6198,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2744 117),Z3758⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4322 u91 91),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u87 Z1177 87),(R (R Z5451 u91 91) u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2151,(R (R Z6690 u46 46) u110 110),Z2151,Z2151⟩,(R u57 Z3014 57)⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4958 u15 15) u79 79) u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1476,(R Z5684 u124 124),Z1476,Z1476⟩,⟨Z2412,Z7275,Z2412,Z2412⟩,Z3341⟩,⟨⟨(R u78 Z635 78),(R (R Z5040 u15 15) u79 79),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1787,(R Z5864 u120 120),Z1787,Z1787⟩,⟨Z2609,(R (R (R Z7765 u46 46) u64 64) u110 110),Z2609,Z2609⟩,Z3613⟩,⟨⟨(R u28 (R u4 Z984 4) 28),(R Z5174 u120 120),(R u28 (R u4 Z984 4) 28),(R u28 (R u4 Z984 4) 28)⟩,⟨Z1973,Z6310,Z1973,Z1973⟩,(R u53 Z2762 53),Z3803⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4509,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1253 57),(R (R Z5485 u91 91) u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2213,Z6781,Z2213,Z2213⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4976 u15 15) u79 79) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1531,Z5732,Z1531,Z1531⟩,⟨(R Z2449 u79 79),(R Z7433 u64 64),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3390⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5074,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u4 Z1831 4),Z6002,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2671,(R Z7836 u64 64),Z2671,Z2671⟩,Z3675⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),(R Z5326 u91 91),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z2014,(R (R Z6386 u46 46) u110 110),Z2014,Z2014⟩,(R u117 Z2843 117),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1107,Z5391,Z1107,Z1107⟩,⟨Z2046,Z6546,Z2046,Z2046⟩,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u78 Z262 78),(R (R Z4909 u15 15) u79 79),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1337 u92 92),(R Z5539 u124 124),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2267,Z6964,Z2267,Z2267⟩,(R Z3233 u64 64)⟩,⟨⟨Z546,(R (R (R Z5009 u15 15) u79 79) u124 124),Z546,Z546⟩,⟨(R u32 (R u28 Z1612 28) 32),(R (R Z5780 u106 106) u124 124),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2498,(R Z7530 u64 64),Z2498,Z2498⟩,Z3477⟩,⟨⟨Z864,(R Z5105 u106 106),Z864,Z864⟩,⟨(R u53 Z1885 53),Z6110,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2726 53),Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4125,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u87 Z1157 87),(R Z5419 u91 91),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R Z2082 u120 120),Z6646,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u4 Z346 4),(R (R Z4943 u15 15) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5585 u124 124),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R Z2342 u110 110),(R Z7136 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨(R u68 Z590 68),(R (R Z5027 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1729,(R Z5836 u124 124),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7677 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3553⟩,⟨⟨Z917,Z5147,Z917,Z917⟩,⟨Z1936,(R (R Z6218 u46 46) u110 110),Z1936,Z1936⟩,(R u117 Z2749 117),Z3775⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4346 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1181 87),(R (R Z5461 u91 91) u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6702,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z4962 u15 15) u79 79) u91 91) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1499,(R Z5694 u120 120),Z1499,Z1499⟩,⟨(R Z2426 u15 15),(R Z7286 u64 64),(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3355⟩,⟨⟨(R u78 Z681 78),(R (R Z5045 u15 15) u79 79),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1802,Z5868,Z1802,Z1802⟩,⟨Z2622,(R (R Z7787 u46 46) u110 110),Z2622,Z2622⟩,Z3629⟩,⟨⟨(R u28 (R u4 Z990 4) 28),(R Z5189 u120 120),(R u28 (R u4 Z990 4) 28),(R u28 (R u4 Z990 4) 28)⟩,⟨Z1977,Z6326,Z1977,Z1977⟩,(R u117 Z2786 117),Z3826⟩⟩,⟨⟨⟨(R u1 Z193 1),Z4604,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u121 Z1270 121),(R (R Z5496 u91 91) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2222,(R Z6847 u64 64),Z2222,Z2222⟩,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z440,(R (R (R Z4992 u15 15) u79 79) u106 106),Z440,Z440⟩,⟨(R u78 Z1536 78),(R Z5740 u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2453 u79 79),Z7461,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3417⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z5079,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u4 Z1837 4),Z6018,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2679,(R Z7842 u64 64),Z2679,Z2679⟩,Z3689⟩,⟨⟨(R u117 (R u87 Z1062 87) 117),Z5334,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2024,Z6414,Z2024,Z2024⟩,(R u117 (R u87 Z2847 87) 117),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4062 u15 15) u79 79) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1116,Z5397,Z1116,Z1116⟩,⟨Z2053,Z6578,Z2053,Z2053⟩,(R u121 Z2933 121)⟩,⟨⟨Z277,(R (R Z4913 u15 15) u79 79),Z277,Z277⟩,⟨(R u28 Z1342 28),Z5553,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z7026 u64 64),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3244⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1620 32),(R Z5793 u124 124),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R Z2502 u110 110),(R (R (R Z7563 u46 46) u64 64) u110 110),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3493⟩,⟨⟨Z885,Z5127,Z885,Z885⟩,⟨(R u117 Z1900 117),Z6146,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2732 53),Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4260,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u87 Z1162 87),(R Z5425 u91 91),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R u57 Z2095 57),Z6662,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4948 u15 15) u79 79) u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1447,(R Z5663 u106 106),Z1447,Z1447⟩,⟨Z2347,(R Z7162 u64 64),Z2347,Z2347⟩,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z5031 u15 15) u79 79),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1750,(R Z5844 u124 124),Z1750,Z1750⟩,⟨(R Z2581 u58 58),(R (R Z7683 u46 46) u110 110),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3566⟩,⟨⟨(R u87 Z956 87),Z5157,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R Z1949 u46 46),Z6238,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u53 Z2754 53),Z3782⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4368 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1202 32),(R (R (R Z5470 u91 91) u106 106) u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2195,Z6725,Z2195,Z2195⟩,(R u28 Z3072 28)⟩,⟨⟨(R u1 Z401 1),(R (R Z4967 u15 15) u79 79),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u32 Z1504 32),(R (R Z5702 u120 120) u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2432,(R Z7387 u64 64),Z2432,Z2432⟩,Z3373⟩,⟨⟨(R u78 Z689 78),(R (R Z5050 u15 15) u79 79),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1815,Z5954,Z1815,Z1815⟩,⟨Z2649,(R Z7807 u64 64),Z2649,Z2649⟩,Z3642⟩,⟨⟨(R u68 Z1008 68),(R Z5315 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1986,Z6342,Z1986,Z1986⟩,(R Z2805 u120 120),Z3830⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4671,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1282 u91 91),(R Z5502 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2238,(R (R Z6878 u46 46) u110 110),Z2238,Z2238⟩,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z462 u14 14),(R (R Z4996 u15 15) u79 79),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u78 Z1546 78),(R (R Z5747 u120 120) u124 124),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2463,(R Z7473 u64 64),Z2463,Z2463⟩,Z3425⟩,⟨⟨(R u1 Z814 1),Z5086,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1853 68),Z6042,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2689,(R Z7848 u64 64),Z2689,Z2689⟩,Z3696⟩,⟨⟨(R u117 Z1069 117),Z5355,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2028,(R (R Z6434 u46 46) u110 110),Z2028,Z2028⟩,Z2875,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1097,Z5365,Z1097,Z1097⟩,⟨Z2034,Z6466,Z2034,Z2034⟩,(R Z2884 u64 64)⟩,⟨⟨Z225,(R Z4720 u120 120),Z225,Z225⟩,⟨(R u28 Z1302 28),Z5521,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2243,Z6904,Z2243,Z2243⟩,(R Z3207 u110 110)⟩,⟨⟨(R Z514 u15 15),(R (R Z5001 u15 15) u79 79),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 Z1560 32),(R Z5756 u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2485,(R (R Z7483 u46 46) u110 110),Z2485,Z2485⟩,Z3443⟩,⟨⟨(R u1 Z828 1),(R Z5093 u91 91),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u68 Z1862 68),Z6082,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R Z2716 u124 124),Z3713⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4090 u15 15) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1122,Z5407,Z1122,Z1122⟩,⟨Z2065,Z6606,Z2065,Z2065⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z329 u79 79),(R (R Z4919 u15 15) u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u28 Z1349 28),Z5565,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2310,Z7038,Z2310,Z2310⟩,Z3258⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1689 65),(R Z5808 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7620,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3503⟩,⟨⟨Z901,(R Z5135 u124 124),Z901,Z901⟩,⟨(R u117 Z1911 117),Z6178,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2740 117),Z3750⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4314 u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z1167 87),(R Z5446 u91 91),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u121 Z2128 121),Z6678,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4955 u15 15) u79 79) u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1471,Z5675,Z1471,Z1471⟩,⟨Z2406,Z7220,Z2406,Z2406⟩,Z3331⟩,⟨⟨(R u78 Z632 78),(R (R Z5036 u15 15) u79 79),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1764 u106 106),(R Z5859 u120 120),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2606,(R Z7758 u64 64),Z2606,Z2606⟩,Z3594⟩,⟨⟨(R u28 (R u4 Z978 4) 28),(R Z5168 u120 120),(R u28 (R u4 Z978 4) 28),(R u28 (R u4 Z978 4) 28)⟩,⟨Z1966,Z6294,Z1966,Z1966⟩,(R u53 Z2759 53),Z3793⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4419,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1242 57),(R Z5480 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,Z6745,Z2207,Z2207⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z4973 u15 15) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1513 32),Z5723,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2441,(R Z7422 u64 64),Z2441,Z2441⟩,Z3384⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R (R Z5055 u15 15) u79 79) u124 124),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u4 Z1825 4),Z5978,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2666,(R Z7831 u64 64),Z2666,Z2666⟩,Z3651⟩,⟨⟨(R u53 Z1032 53),(R Z5322 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2008,Z6374,Z2008,Z2008⟩,(R u53 Z2817 53),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1102,(R (R Z5378 u106 106) u120 120),Z1102,Z1102⟩,⟨Z2042,Z6486,Z2042,Z2042⟩,(R u57 Z2922 57)⟩,⟨⟨(R Z250 u14 14),(R (R Z4905 u15 15) u79 79),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1331,Z5531,Z1331,Z1331⟩,⟨Z2256,Z6940,Z2256,Z2256⟩,Z3230⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z5005 u15 15) u79 79),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u32 (R u28 Z1607 28) 32),(R (R Z5775 u106 106) u120 120),(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨Z2489,(R Z7488 u64 64),Z2489,Z2489⟩,Z3470⟩,⟨⟨(R u65 Z845 65),(R (R Z5099 u91 91) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1874 53),(R Z6100 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2722 53),Z3722⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4111 u15 15) u79 79) u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1126,(R Z5414 u120 120),Z1126,Z1126⟩,⟨(R Z2079 u120 120),Z6634,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z340 4),(R (R Z4940 u15 15) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5575,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R Z2320 u46 46),Z7087,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3263⟩,⟨⟨(R u68 Z581 68),(R (R Z5024 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1712,(R Z5829 u124 124),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7651 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3528⟩,⟨⟨Z914,Z5142,Z914,Z914⟩,⟨Z1919,Z6206,Z1919,Z1919⟩,(R u117 Z2745 117),Z3759⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4324 u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u87 Z1178 87),(R Z5453 u91 91),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6694 u46 46) u110 110),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4959 u15 15) u79 79) u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1495,Z5687,Z1495,Z1495⟩,⟨Z2413,(R Z7277 u64 64),Z2413,Z2413⟩,Z3351⟩,⟨⟨(R Z651 u79 79),(R (R Z5041 u15 15) u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1788,(R Z5865 u120 120),Z1788,Z1788⟩,⟨Z2610,(R Z7767 u64 64),Z2610,Z2610⟩,Z3619⟩,⟨⟨(R u4 Z986 4),Z5177,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1974 u110 110),Z6314,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u53 Z2763 53),Z3806⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4511,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u57 Z1254 57),(R Z5486 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2217,Z6787,Z2217,Z2217⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z4977 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u78 Z1532 78),(R Z5735 u124 124),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2450 u79 79),(R (R Z7449 u46 46) u110 110),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3412⟩,⟨⟨Z758,Z5076,Z758,Z758⟩,⟨(R u4 Z1833 4),Z6006,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2672,(R (R Z7837 u46 46) u110 110),Z2672,Z2672⟩,Z3677⟩,⟨⟨(R u117 Z1056 117),Z5329,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2018,Z6390,Z2018,Z2018⟩,(R u117 Z2844 117),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4057 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1108,Z5392,Z1108,Z1108⟩,⟨Z2047,(R (R Z6553 u46 46) u110 110),Z2047,Z2047⟩,(R u121 Z2930 121)⟩,⟨⟨(R u78 Z263 78),(R (R Z4910 u15 15) u79 79),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1338 u92 92),(R Z5542 u106 106),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2275,(R Z6981 u64 64),Z2275,Z2275⟩,(R Z3234 u64 64)⟩,⟨⟨(R u4 Z548 4),(R (R Z5010 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1614 32),(R (R (R Z5783 u106 106) u120 120) u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2499,(R (R Z7542 u46 46) u110 110),Z2499,Z2499⟩,Z3481⟩,⟨⟨Z873,(R Z5112 u124 124),Z873,Z873⟩,⟨(R u53 Z1887 53),Z6114,(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u53 Z2728 53),Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4130 u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u87 Z1158 87),(R Z5420 u91 91),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2083,(R Z6650 u64 64),Z2083,Z2083⟩,(R u121 Z2981 121)⟩,⟨⟨(R u4 Z347 4),(R (R Z4944 u15 15) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u28 Z1409 28),Z5586,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2344 u110 110),Z7155,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨Z599,(R (R Z5028 u15 15) u79 79),Z599,Z599⟩,⟨Z1734,Z5838,Z1734,Z1734⟩,⟨Z2560,(R (R Z7678 u46 46) u110 110),Z2560,Z2560⟩,Z3559⟩,⟨⟨(R Z938 u23 23),(R Z5148 u106 106),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1937,Z6222,Z1937,Z1937⟩,(R u117 Z2751 117),Z3776⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4348 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1182,(R Z5463 u91 91),Z1182,Z1182⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6710 u64 64),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3060⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z4963 u15 15) u79 79) u91 91) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1500,(R Z5695 u124 124),Z1500,Z1500⟩,⟨Z2428,(R (R (R Z7289 u46 46) u64 64) u110 110),Z2428,Z2428⟩,Z3357⟩,⟨⟨(R u78 Z683 78),(R (R Z5046 u15 15) u79 79),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1808,(R (R Z5870 u120 120) u124 124),Z1808,Z1808⟩,⟨Z2623,(R (R Z7792 u46 46) u110 110),Z2623,Z2623⟩,Z3633⟩,⟨⟨(R u68 Z999 68),(R Z5191 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1982,Z6330,Z1982,Z1982⟩,(R u117 Z2787 117),Z3827⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4610 u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1271 121),(R Z5498 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2224,(R Z6868 u64 64),Z2224,Z2224⟩,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z450,(R (R Z4993 u15 15) u79 79),Z450,Z450⟩,⟨(R u78 Z1543 78),Z5741,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2454,Z7466,Z2454,Z2454⟩,Z3420⟩,⟨⟨(R u78 Z797 78),Z5080,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u4 Z1838 4),Z6022,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2680,(R (R Z7843 u46 46) u110 110),Z2680,Z2680⟩,Z3690⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),Z5338,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2025,Z6418,Z2025,Z2025⟩,(R u117 (R u87 Z2848 87) 117),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4063 u15 15) u79 79) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1117,Z5403,Z1117,Z1117⟩,⟨Z2055,Z6594,Z2055,Z2055⟩,(R u121 Z2934 121)⟩,⟨⟨Z281,(R (R Z4915 u15 15) u79 79),Z281,Z281⟩,⟨(R u28 Z1343 28),(R Z5555 u120 120),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z7031 u46 46) u110 110),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3246⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5802,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R Z2503 u110 110),(R Z7566 u64 64),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3495⟩,⟨⟨Z888,(R Z5128 u106 106),Z888,Z888⟩,⟨(R u117 Z1903 117),Z6150,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2735 53),Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4271,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u87 Z1163 87),(R Z5426 u91 91),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u121 Z2121 121),Z6666,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4949 u15 15) u79 79) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1450,(R Z5666 u106 106),Z1450,Z1450⟩,⟨Z2401,(R Z7166 u64 64),Z2401,Z2401⟩,Z3317⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R (R Z5032 u15 15) u79 79) u120 120),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1760 u106 106),(R (R Z5847 u120 120) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2582 u58 58),(R (R (R Z7684 u46 46) u64 64) u110 110),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3568⟩,⟨⟨(R Z967 u91 91),Z5158,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1951,Z6266,Z1951,Z1951⟩,(R u53 Z2755 53),Z3784⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4379,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1209 87),(R (R Z5472 u91 91) u106 106),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2196,(R Z6730 u64 64),Z2196,Z2196⟩,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1505,(R Z5704 u120 120),Z1505,Z1505⟩,⟨Z2433,(R (R (R Z7394 u46 46) u64 64) u110 110),Z2433,Z2433⟩,Z3375⟩,⟨⟨(R u78 Z690 78),(R (R (R (R Z5051 u15 15) u79 79) u120 120) u124 124),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1816,Z5958,Z1816,Z1816⟩,⟨Z2658,(R (R (R Z7814 u46 46) u64 64) u110 110),Z2658,Z2658⟩,Z3644⟩,⟨⟨(R u68 Z1012 68),(R (R Z5317 u91 91) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1995,(R Z6346 u64 64),Z1995,Z1995⟩,Z2806,Z3832⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4674,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1288,(R (R (R Z5503 u91 91) u120 120) u124 124),Z1288,Z1288⟩,⟨Z2239,(R (R (R Z6880 u46 46) u64 64) u110 110),Z2239,Z2239⟩,Z3197⟩,⟨⟨(R u78 Z472 78),(R (R Z4997 u15 15) u79 79),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1548 u96 96),(R Z5748 u120 120),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2472,(R (R Z7475 u46 46) u110 110),Z2472,Z2472⟩,Z3427⟩,⟨⟨(R u1 Z817 1),Z5087,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1854 68),Z6046,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2692,(R (R (R Z7850 u46 46) u64 64) u110 110),Z2692,Z2692⟩,Z3707⟩,⟨⟨Z1076,Z5356,Z1076,Z1076⟩,⟨Z2029,Z6438,Z2029,Z2029⟩,Z2878,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21563 ok21563)
