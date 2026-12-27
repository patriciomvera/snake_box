import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s27112 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144001175697211422) (lf 972858889278554132) (lf 90117)) (node (lf 3959808043) (lf 1135024762163740700) (lf 3959808043) (lf 3959808043)) (node (lf 135804250415255) (lf 1008908577555300406) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007707) (lf 15234170912) (lf 1007707) (lf 1007707))) (node (node (lf 1253521) (lf 918836587491065914) (lf 972867685371379738) (lf 1253521)) (node (lf 11437512781245968695334) (lf 86869472100382) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1843297) (lf 963872582892437562) (lf 1843297) (lf 1843297)) (node (lf 3211543) (lf 138002668585020) (lf 3211543) (lf 3211543))) (node (node (lf 12013707411) (lf 131956428824672) (lf 972891874627551264) (lf 12013707411)) (node (lf 1035945575395639430) (lf 8053506092) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789404873) (lf 1080987070233313366) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490127) (lf 122055186137100) (lf 3490127) (lf 3490127))) (node (node (lf 18144022421519) (lf 126450682658844) (lf 114354578489400) (lf 18144022421519)) (node (lf 53331750412365) (lf 8265105211006091182126) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175177937) (lf 1044959917515800588) (lf 16175177937) (lf 16175177937)) (node (lf 3473791) (lf 78069083930638) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1138823) (lf 8926461996) (lf 972859988789903382) (lf 1138823)) (node (lf 90671650296583557193433100) (lf 125352379449372) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 66526963769417) (lf 138546787237942) (lf 66526963769417) (lf 66526963769417)) (node (lf 1720444884832141422) (lf 90166597746724) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 13624270987) (lf 1008918475777507404) (lf 14764441626) (lf 13624270987)) (node (lf 33539064504349) (lf 131951999172638) (lf 33539064504349) (lf 33539064504349)) (node (lf 827491) (lf 1080990366889197626) (lf 827491) (lf 827491)) (node (lf 3260709) (lf 138003609059396) (lf 3260709) (lf 3260709))) (node (node (lf 47832447049751) (lf 1135032459349426276) (lf 882795691481956388) (lf 47832447049751)) (node (lf 14027399365) (lf 1135019264605519916) (lf 14027399365) (lf 14027399365)) (node (lf 811083) (lf 1144046261378203738) (lf 811083) (lf 811083)) (node (lf 3440987) (lf 7674584201973245181964) (lf 3440987) (lf 3440987))) (node (node (lf 2617548835) (lf 1008905279020367900) (lf 1044942872669356092) (lf 2617548835)) (node (lf 1728595) (lf 1008905279020384308) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 124804502126612) (lf 2007267) (lf 2007267)) (node (lf 98959536390151) (lf 122055320535054) (lf 98959536390151) (lf 98959536390151)))) (node (node (node (lf 1155205) (lf 1144009971790233646) (lf 7674593214670058078230) (lf 1155205)) (node (lf 1466419) (lf 837756396002181150) (lf 1466419) (lf 1466419)) (node (lf 1558312547386998810) (lf 1144037459110920246) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3162371) (lf 1022435873809694758) (lf 3162371) (lf 3162371))) (node (node (lf 43433863667727) (lf 123154362794062) (lf 90163980304416) (lf 43433863667727)) (node (lf 12550791327) (lf 1080989265498505246) (lf 12550791327) (lf 12550791327)) (node (lf 128108474179749) (lf 9298122895628379537484) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424567) (lf 1044959922616074328) (lf 3424567) (lf 3424567))) (node (node (lf 2214797333) (lf 16107233400) (lf 1044926379994841126) (lf 2214797333)) (node (lf 14698504387) (lf 1135032458745249836) (lf 14698504387) (lf 14698504387)) (node (lf 2056363) (lf 1080990369707769956) (lf 2056363) (lf 2056363)) (node (lf 3539303) (lf 1044912086343712780) (lf 3539303) (lf 3539303))) (node (node (lf 1026919682161262724) (lf 138546787041308) (lf 999917877820325958) (lf 1026919682161262724)) (node (lf 14832787653) (lf 1008905279020580916) (lf 14832787653) (lf 14832787653)) (node (lf 8121131061) (lf 1022407285433204758) (lf 8121131061) (lf 8121131061)) (node (lf 123154362794012) (lf 675621311992741908) (lf 123154362794012) (lf 123154362794012)))) (node (node (node (lf 204805) (lf 1144013269854748677) (lf 999913476552523798) (lf 204805)) (node (lf 31339638464533) (lf 8486285987109820284958) (lf 31339638464533) (lf 31339638464533)) (node (lf 16980353229) (lf 7896125300132025040954) (lf 16980353229) (lf 16980353229)) (node (lf 3244301) (lf 127558583386160) (lf 3244301) (lf 3244301))) (node (node (lf 5435957263) (lf 117656670634070) (lf 107756703383584) (lf 5435957263)) (node (lf 125907840311491) (lf 918833285130780716) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394310) (lf 1144031961552699470) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178821) (lf 999880490532110348) (lf 3178821) (lf 3178821))) (node (node (lf 85232590957988797898440714) (lf 963857187447488540) (lf 107756703416368) (lf 85232590957988797898440714)) (node (lf 114912724033677) (lf 1135002771930923054) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 16845135932) (lf 1957999) (lf 1957999)) (node (lf 3408249) (lf 675618012652552206) (lf 3408249) (lf 3408249))) (node (node (lf 3825541159) (lf 131955086163996) (lf 3825541159) (lf 3825541159)) (node (lf 1098997070428668052) (lf 9298167918430513791028) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8523800663) (lf 15234170906) (lf 8523800663) (lf 8523800663)) (node (lf 139646432673799) (lf 936830091722489876) (lf 139646432673799) (lf 139646432673799))))) (node (node (node (node (lf 286727) (lf 98964972404780) (lf 990900779605344276) (lf 286727)) (node (lf 12550791339) (lf 1035947767908483100) (lf 12550791339) (lf 12550791339)) (node (lf 135804653068487) (lf 1144016568389681206) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056411) (lf 16844816416) (lf 2056411) (lf 2056411))) (node (node (lf 1646745) (lf 981886982274367546) (lf 120957419438106) (lf 1646745)) (node (lf 31339772813337) (lf 8043618172535514284062) (lf 31339772813337) (lf 31339772813337)) (node (lf 193520556703776) (lf 8486484160886587736122) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162395) (lf 14764761148) (lf 3162395) (lf 3162395))) (node (node (lf 945853788350218387) (lf 123154362990688) (lf 120960775290912) (lf 945853788350218387)) (node (lf 5973286983) (lf 102259816349740) (lf 5973286983) (lf 5973286983)) (node (lf 1080992019110461640) (lf 1135039061855010902) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3342673) (lf 76969035431948) (lf 3342673) (lf 3342673))) (node (node (lf 10671546511) (lf 139646432804892) (lf 127550328635448) (lf 10671546511)) (node (lf 12396644407632368042000) (lf 9371927869829187059758) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 958563) (lf 137998239006734) (lf 958563) (lf 958563)) (node (lf 95666437472263) (lf 972855590743441422) (lf 95666437472263) (lf 95666437472263)))) (node (node (node (lf 1204363) (lf 810743599364210734) (lf 82466593570838) (lf 1204363)) (node (lf 1433647) (lf 126451891093532) (lf 1433647) (lf 1433647)) (node (lf 103972048137830297584074776) (lf 131955757334582) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1720444884832141422) (lf 936838889090973732) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 42334217805837) (lf 131955086630988) (lf 936856480001851418) (lf 42334217805837)) (node (lf 68723570860061) (lf 8043744273325080887326) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876195) (lf 131953878564922) (lf 1876195) (lf 1876195)) (node (lf 3260711) (lf 124809335324742) (lf 3260711) (lf 3260711))) (node (node (lf 87421443301523) (lf 1144039658134208519) (lf 936838887815741476) (lf 87421443301523)) (node (lf 15638077641) (lf 1008923970718318636) (lf 15638077641) (lf 15638077641)) (node (lf 1958125) (lf 1080989269927690336) (lf 1958125) (lf 1958125)) (node (lf 3318163) (lf 7674593209172499939340) (lf 3318163) (lf 3318163))) (node (node (lf 11476983971) (lf 98964099989532) (lf 122059749982268) (lf 11476983971)) (node (lf 6107586579) (lf 8412553066105004310580) (lf 6107586579) (lf 6107586579)) (node (lf 2023635) (lf 124804502355988) (lf 2023635) (lf 2023635)) (node (lf 102263641554972) (lf 972855590743670798) (lf 102263641554972) (lf 102263641554972)))) (node (node (node (lf 1105927) (lf 98961281417221) (lf 1044917583901753366) (lf 1105927)) (node (lf 3557187603) (lf 981871586225520670) (lf 3557187603) (lf 3557187603)) (node (lf 9224371956933029675210) (lf 1144039658134208566) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3416479) (lf 15234170928) (lf 3416479) (lf 3416479))) (node (node (lf 81605370723245044590043142) (lf 16107216974) (lf 972868784883023904) (lf 81605370723245044590043142)) (node (lf 4765294659) (lf 131951999516702) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 1080987069562224716) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277113) (lf 127558584352872) (lf 3277113) (lf 3277113))) (node (node (lf 5972959257) (lf 139654083960958) (lf 122056931246118) (lf 5972959257)) (node (lf 42336231399437) (lf 1144040757645852716) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501029) (lf 1144039658134372452) (lf 8389501029) (lf 8389501029)) (node (lf 3309929) (lf 990906276626694156) (lf 3309929) (lf 3309929))) (node (node (lf 56628540203047) (lf 963872580610506780) (lf 999917878491414608) (lf 56628540203047)) (node (lf 16443482329) (lf 1144013269854961716) (lf 16443482329) (lf 16443482329)) (node (lf 16980549861) (lf 124804636573718) (lf 16980549861) (lf 16980549861)) (node (lf 126450682527749) (lf 81367887200276) (lf 126450682527749) (lf 126450682527749)))) (node (node (node (lf 598033) (lf 112159112134710) (lf 1044957169407819798) (lf 598033)) (node (lf 93091568007182266614972436) (lf 9371729702649489375262) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 123710025195679) (lf 918836586618650682) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211535) (lf 124807723647032) (lf 3211535) (lf 3211535))) (node (node (lf 3288604689) (lf 1026940570734198874) (lf 107756703416352) (lf 3288604689)) (node (lf 1630279) (lf 131953475354668) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 123153356161102) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342661) (lf 7231799293808627335180) (lf 3342661) (lf 3342661))) (node (node (lf 15944730714125) (lf 1134993975837704220) (lf 14764441648) (lf 15944730714125)) (node (lf 130305886822541) (lf 7896044228741662457902) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735119) (lf 1022407284762116108) (lf 8523735119) (lf 8523735119)) (node (lf 3219847) (lf 7305586271203111387150) (lf 3219847) (lf 3219847))) (node (node (lf 7046766629) (lf 123151745400860) (lf 7046766629) (lf 7046766629)) (node (lf 48934106488855) (lf 1080990366486544436) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 124807723647002) (lf 7986667575) (lf 7986667575)) (node (lf 86870478733342) (lf 1044916484389994516) (lf 86870478733342) (lf 86870478733342))))) (node (node (node (node (lf 548875) (lf 8926117932) (lf 999917874464882708) (lf 548875)) (node (lf 837765199679471754) (lf 1144034160575987740) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8191327264458147414166) (lf 131955086164022) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020088513050675347516) (lf 124809065988128) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1006739467) (lf 102263507845178) (lf 14764343322) (lf 1006739467)) (node (lf 1531963) (lf 837756400163045406) (lf 1531963) (lf 1531963)) (node (lf 15101321433) (lf 8486511182484352008250) (lf 15101321433) (lf 15101321433)) (node (lf 3490079) (lf 15235530812) (lf 3490079) (lf 3490079))) (node (node (lf 10182728842672787832836) (lf 1144037459580928096) (lf 127558247841824) (lf 10182728842672787832836)) (node (lf 7047028805) (lf 131953878057004) (lf 7047028805) (lf 7047028805)) (node (lf 1080992018976014504) (lf 1080987070501748826) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3178841) (lf 936825693675978764) (lf 3178841) (lf 3178841))) (node (node (lf 122056462221454) (lf 95665565057052) (lf 122059749982264) (lf 122056462221454)) (node (lf 123709085556881) (lf 1080990366083891246) (lf 123709085556881) (lf 123709085556881)) (node (lf 974931) (lf 1022424877082640398) (lf 974931) (lf 974931)) (node (lf 138547525812229) (lf 738668408241160206) (lf 138547525812229) (lf 138547525812229)))) (node (node (node (lf 1597587) (lf 95666437734446) (lf 972859988789952534) (lf 1597587)) (node (lf 11745452199) (lf 138554572242972) (lf 11745452199) (lf 11745452199)) (node (lf 14564384921) (lf 131956025802806) (lf 14564384921) (lf 14564384921)) (node (lf 17114734817) (lf 124809469263908) (lf 17114734817) (lf 17114734817))) (node (node (lf 81000834017453136398098436) (lf 1135019265209892940) (lf 120960238354458) (lf 81000834017453136398098436)) (node (lf 68723570745373) (lf 8265123216608507674654) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876069) (lf 1144016568390189114) (lf 1876069) (lf 1876069)) (node (lf 3522863) (lf 1022435876628267088) (lf 3522863) (lf 3522863))) (node (node (lf 7895918115861830975622) (lf 126451891093509) (lf 7674728330355460833316) (lf 7895918115861830975622)) (node (lf 5167996995) (lf 131956025802796) (lf 5167996995) (lf 5167996995)) (node (lf 1941675) (lf 1035951067651424352) (lf 1941675) (lf 1941675)) (node (lf 3514795) (lf 76969840934924) (lf 3514795) (lf 3514795))) (node (node (lf 55528894341157) (lf 112155286749212) (lf 7674737355146901635140) (lf 55528894341157)) (node (lf 1728659) (lf 9371783757939645825076) (lf 1728659) (lf 1728659)) (node (lf 2056371) (lf 1022431474555158548) (lf 2056371) (lf 2056371)) (node (lf 9060335644) (lf 999913476015652878) (lf 9060335644) (lf 9060335644)))) (node (node (node (lf 581639) (lf 981883683739484212) (lf 936831191234347030) (lf 581639)) (node (lf 12148170899) (lf 131951998894110) (lf 12148170899) (lf 12148170899)) (node (lf 1126021967331868874) (lf 1144040757645852726) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178761) (lf 124807723647024) (lf 3178761) (lf 3178761))) (node (node (lf 711647915559436422) (lf 138547391594574) (lf 3758489632) (lf 711647915559436422)) (node (lf 8338874188302428700867) (lf 1144001175227400222) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 131955086524492) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440955) (lf 639588116927201292) (lf 3440955) (lf 3440955))) (node (node (lf 14563877013) (lf 139646433427461) (lf 990910676418101286) (lf 14563877013)) (node (lf 12249124496039062568972) (lf 138546787581996) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389500973) (lf 1144046262183510118) (lf 8389500973) (lf 8389500973)) (node (lf 3539307) (lf 666610812324053006) (lf 3539307) (lf 3539307))) (node (node (lf 783718705347707014) (lf 1035930175722176540) (lf 127558248792168) (lf 783718705347707014)) (node (lf 16443449493) (lf 8265123228703135580212) (lf 16443449493) (lf 16443449493)) (node (lf 16443547829) (lf 1022431474689376278) (lf 16443547829) (lf 16443547829)) (node (lf 8053293063) (lf 122055723008020) (lf 8053293063) (lf 8053293063)))) (node (node (node (lf 1187975) (lf 123151745204231) (lf 107756703186970) (lf 1187975)) (node (lf 134702322458773) (lf 810734802398773278) (lf 134702322458773) (lf 134702322458773)) (node (lf 140202699612319) (lf 1008908577555464250) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326223) (lf 15235514424) (lf 3326223) (lf 3326223))) (node (node (lf 14026940559) (lf 1135026961791287386) (lf 14764441632) (lf 14026940559)) (node (lf 98531217785703672605851654) (lf 102258474139692) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 16107110478) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260743) (lf 747674506507796492) (lf 3260743) (lf 3260743))) (node (node (lf 33537319477269) (lf 3624239132) (lf 1044942872669356080) (lf 33537319477269)) (node (lf 8707800064226900869260) (lf 1080966176827719726) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114734831) (lf 124803965485068) (lf 17114734831) (lf 17114734831)) (node (lf 3441021) (lf 78069083881486) (lf 3441021) (lf 3441021))) (node (node (lf 11342766245) (lf 8053702684) (lf 11342766245) (lf 11342766245)) (node (lf 12618104419007622332438) (lf 1135039059573309492) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 139654554501334) (lf 16846127130) (lf 139654554501334) (lf 139654554501334)) (node (lf 963857190736281630) (lf 7674584206371291693076) (lf 963857190736281630) (lf 963857190736281630))))) (node (node (node (node (lf 1138821) (lf 126450682658821) (lf 82467130392598) (lf 1138821)) (node (lf 33538393350157) (lf 123153356161052) (lf 33538393350157) (lf 33538393350157)) (node (lf 9076798001593970114710) (lf 119852807864374) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549853) (lf 16846143520) (lf 16980549853) (lf 16980549853))) (node (node (lf 9597722763) (lf 112159112151116) (lf 118753161838618) (lf 9597722763)) (node (lf 94905178115550791936065562) (lf 8265060166213724373022) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101305041) (lf 9371954898024021098554) (lf 15101305041) (lf 15101305041)) (node (lf 3277089) (lf 1022431477776384068) (lf 3277089) (lf 3277089))) (node (node (lf 12147925139) (lf 131956697243748) (lf 120957285302308) (lf 12147925139)) (node (lf 13490512069) (lf 963882476215304236) (lf 13490512069) (lf 13490512069)) (node (lf 892971) (lf 9298185953719744233562) (lf 892971) (lf 892971)) (node (lf 3293529) (lf 1044912086343483404) (lf 3293529) (lf 3293529))) (node (node (lf 87046200935750735069642768) (lf 837768490630152220) (lf 127558247841848) (lf 87046200935750735069642768)) (node (lf 1080978823225868432) (lf 1144046258425413678) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 679987) (lf 124809334865934) (lf 679987) (lf 679987)) (node (lf 8925839388) (lf 78069352497166) (lf 8925839388) (lf 8925839388)))) (node (node (node (lf 106501) (lf 1035923578652311557) (lf 6125057705276382412822) (lf 106501)) (node (lf 1071952929991475342) (lf 1144052852273938460) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1794139) (lf 1035951066443415606) (lf 1794139) (lf 1794139)) (node (lf 2072817) (lf 91266109374502) (lf 2072817) (lf 2072817))) (node (node (lf 112159649513604) (lf 117656670355534) (lf 14899970074) (lf 112159649513604)) (node (lf 2089147) (lf 1080987066475216926) (lf 2089147) (lf 2089147)) (node (lf 107598678076771388835266596) (lf 1144026463994495052) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260721) (lf 1044959922079203408) (lf 3260721) (lf 3260721))) (node (node (lf 1677910037) (lf 1144040757645852677) (lf 91263492030502) (lf 1677910037)) (node (lf 6107521035) (lf 1135030259721961516) (lf 6107521035) (lf 6107521035)) (node (lf 1958059) (lf 1144046261780856928) (lf 1958059) (lf 1958059)) (node (lf 3359079) (lf 936825693676208140) (lf 3359079) (lf 3359079))) (node (node (lf 125906229436579) (lf 123151745204252) (lf 8560226106682844512324) (lf 125906229436579)) (node (lf 14698569923) (lf 918833288083767348) (lf 14698569923) (lf 14698569923)) (node (lf 9224480056518695862450) (lf 1044959918052671508) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 119852807454727) (lf 1044957168870948878) (lf 119852807454727) (lf 119852807454727)))) (node (node (node (lf 1630343) (lf 98964972961844) (lf 7305793441184017317910) (lf 1630343)) (node (lf 1482805) (lf 783713200205316126) (lf 1482805) (lf 1482805)) (node (lf 16980353243) (lf 138546787582006) (lf 16980353243) (lf 16980353243)) (node (lf 3293449) (lf 114357464334384) (lf 3293449) (lf 3293449))) (node (node (lf 1187857) (lf 981902375437156438) (lf 14764343328) (lf 1187857)) (node (lf 11953832472922519257092) (lf 1135002771930857516) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805324288199) (lf 1144026463994839116) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244349) (lf 6051198665889813790732) (lf 3244349) (lf 3244349))) (node (node (lf 50031738724379) (lf 1144052852877934716) (lf 107756703383600) (lf 50031738724379)) (node (lf 112713566560397) (lf 9371756733043346669614) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177933) (lf 138554572243064) (lf 16175177933) (lf 16175177933)) (node (lf 3391859) (lf 999880490666328078) (lf 3391859) (lf 3391859))) (node (node (lf 1035923583015338118) (lf 1144016568389681180) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16443285653) (lf 9298140896832749518900) (lf 16443285653) (lf 16443285653)) (node (lf 8121147495) (lf 138003608682518) (lf 8121147495) (lf 8121147495)) (node (lf 138546786828295) (lf 81367081943060) (lf 138546786828295) (lf 138546786828295)))) (node (node (node (lf 1187973) (lf 8926462006) (lf 14898429978) (lf 1187973)) (node (lf 1098977826827436180) (lf 918821190502891550) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9371954918371161194654) (lf 1135009369000886330) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3277077) (lf 108858295500860) (lf 3277077) (lf 3277077))) (node (node (lf 1543675923) (lf 1035951068523839584) (lf 972885277557686304) (lf 1543675923)) (node (lf 963880284776317062) (lf 119852807667756) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108807751456828358694338600) (lf 139646433427534) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440973) (lf 882782497342177292) (lf 3440973) (lf 3440973))) (node (node (lf 10478020865789331144716) (lf 117653515894812) (lf 122059749982256) (lf 10478020865789331144716)) (node (lf 44535523106831) (lf 7896125293534955274286) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718383) (lf 1022435872064864268) (lf 17114718383) (lf 17114718383)) (node (lf 3359103) (lf 972855590743392270) (lf 3359103) (lf 3359103))) (node (node (lf 1400875) (lf 1008923970718318620) (lf 1400875) (lf 1400875)) (node (lf 135804653084887) (lf 918836583665713206) (lf 135804653084887) (lf 135804653084887)) (node (lf 13872496543863466164280) (lf 124805710135328) (lf 13872496543863466164280) (lf 13872496543863466164280)) (node (lf 131951999639582) (lf 936830091722620948) (lf 131951999639582) (lf 131951999639582)))))) (node (node (node (node (node (lf 155653) (lf 1144001175831429150) (lf 120956211658772) (lf 155653)) (node (lf 3959775267) (lf 1144031961552699420) (lf 3959775267) (lf 3959775267)) (node (lf 122609976631495) (lf 131953878057014) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007675) (lf 16844783648) (lf 1007675) (lf 1007675))) (node (node (lf 1384593) (lf 102263507501114) (lf 91263491948570) (lf 1384593)) (node (lf 11437512781245968695318) (lf 1134993975837900830) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 53332287299617) (lf 9298122885732774887482) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227927) (lf 118753900298300) (lf 3227927) (lf 3227927))) (node (node (lf 14161191059) (lf 123153356161029) (lf 120960238354464) (lf 14161191059)) (node (lf 1646665) (lf 138546787041324) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 1008923972329013334) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211601) (lf 1044912086343434252) (lf 3211601) (lf 3211601))) (node (node (lf 17044242358287) (lf 16106487836) (lf 118753161871416) (lf 17044242358287)) (node (lf 53331750395921) (lf 8265123225404600696878) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175145169) (lf 1022399588314824718) (lf 16175145169) (lf 16175145169)) (node (lf 3506559) (lf 78069352366094) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1204359) (lf 138547391594540) (lf 120956345597974) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 1135032458745249820) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 66526963769369) (lf 139646433083446) (lf 66526963769369) (lf 66526963769369)) (node (lf 1720444884832141422) (lf 124805576097828) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 909820592747806859) (lf 1026932874152804428) (lf 14898659354) (lf 909820592747806859)) (node (lf 68723570860085) (lf 86869472296990) (lf 68723570860085) (lf 68723570860085)) (node (lf 843875) (lf 1035930176930496570) (lf 843875) (lf 843875)) (node (lf 3309861) (lf 1044959921273897028) (lf 3309861) (lf 3309861))) (node (node (lf 84022336846697872777953286) (lf 1135032459483644004) (lf 936838887815708708) (lf 84022336846697872777953286)) (node (lf 14564270277) (lf 16106766380) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 1135026961187274842) (lf 811051) (lf 811051)) (node (lf 3473755) (lf 990882087370522636) (lf 3473755) (lf 3473755))) (node (node (lf 11208532131) (lf 1026919677798285340) (lf 120959567183932) (lf 11208532131)) (node (lf 6107619411) (lf 98964100005940) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 1022407285298987028) (lf 2007251) (lf 2007251)) (node (lf 98965106622492) (lf 120955808972814) (lf 98965106622492) (lf 98965106622492)))) (node (node (node (lf 1220741) (lf 98964972421172) (lf 82467130572822) (lf 1220741)) (node (lf 3691421747) (lf 918821190502809630) (lf 3691421747) (lf 3691421747)) (node (lf 12765696388194831515674) (lf 131956696973366) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195139) (lf 124809335062566) (lf 3195139) (lf 3195139))) (node (node (lf 81604190059559036492267526) (lf 125353251864654) (lf 882795691481792544) (lf 81604190059559036492267526)) (node (lf 17114292383) (lf 9298185920734395400222) (lf 17114292383) (lf 17114292383)) (node (lf 9003074085041039229124) (lf 9371909871923351961676) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522871) (lf 15235530972) (lf 3522871) (lf 3522871))) (node (node (lf 3825410069) (lf 138554572316796) (lf 936839987327369254) (lf 3825410069)) (node (lf 14698504331) (lf 1144039658134208556) (lf 14698504331) (lf 14698504331)) (node (lf 1663147) (lf 9371981942711529554020) (lf 1663147) (lf 1663147)) (node (lf 3178857) (lf 7969876222341210996748) (lf 3178857) (lf 3178857))) (node (node (lf 1026919682362613892) (lf 139646432886812) (lf 8560262136579375169606) (lf 1026919682362613892)) (node (lf 14832787605) (lf 131953475567668) (lf 14832787605) (lf 14832787605)) (node (lf 8389566565) (lf 1022408384944848918) (lf 8389566565) (lf 8389566565)) (node (lf 125351036682245) (lf 81366008152084) (lf 125351036682245) (lf 125351036682245)))) (node (node (node (lf 335877) (lf 1144013270325116980) (lf 990910675344359446) (lf 335877)) (node (lf 33538661720085) (lf 1080959578684112926) (lf 33538661720085) (lf 33538661720085)) (node (lf 1135030266232520908) (lf 8265060181606887161914) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3260685) (lf 6644269112) (lf 3260685) (lf 3260685))) (node (node (lf 2214731789) (lf 1135024762768031830) (lf 118753161838624) (lf 2214731789)) (node (lf 15369543875) (lf 98961281417260) (lf 15369543875) (lf 15369543875)) (node (lf 9076870068535266394278) (lf 131956025802830) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195205) (lf 675616911664529420) (lf 3195205) (lf 3195205))) (node (node (lf 18143888236565) (lf 1008893184392282140) (lf 108856349261872) (lf 18143888236565)) (node (lf 121510062301325) (lf 1144009971319881774) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735143) (lf 1022398488668962828) (lf 8523735143) (lf 8523735143)) (node (lf 3424633) (lf 675618013189423118) (lf 3424633) (lf 3424633))) (node (node (lf 7046766631) (lf 1135019264605519900) (lf 7046766631) (lf 7046766631)) (node (lf 1098999269451923604) (lf 9371954894725486215220) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8523800631) (lf 6644269082) (lf 8523800631) (lf 8523800631)) (node (lf 139647037456412) (lf 972858889278324756) (lf 139647037456412) (lf 139647037456412))))) (node (node (node (node (lf 548871) (lf 8925921324) (lf 990906277163565076) (lf 548871)) (node (lf 11745452171) (lf 131956025802780) (lf 11745452171) (lf 11745452171)) (node (lf 122609976533143) (lf 112155421147190) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056379) (lf 124807723647008) (lf 2056379) (lf 2056379))) (node (node (lf 1646761) (lf 1026922978548154426) (lf 4026925082) (lf 1646761)) (node (lf 66524279136309) (lf 8264979101420431556638) (lf 66524279136309) (lf 66524279136309)) (node (lf 123710025212121) (lf 1080983769819332666) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244315) (lf 15235514428) (lf 3244315) (lf 3244315))) (node (node (lf 1220629) (lf 1135030259721961477) (lf 122060286918688) (lf 1220629)) (node (lf 7047028807) (lf 1008908577555300396) (lf 7047028807) (lf 7047028807)) (node (lf 1080992019110461608) (lf 1144046261109768278) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3408215) (lf 76969572302860) (lf 3408215) (lf 3408215))) (node (node (lf 122606218043535) (lf 810743593928343580) (lf 120959432949816) (lf 122606218043535)) (node (lf 123709085556937) (lf 1080987067548958766) (lf 123709085556937) (lf 123709085556937)) (node (lf 958547) (lf 124804099604494) (lf 958547) (lf 958547)) (node (lf 112159246352389) (lf 120955808776206) (lf 112159246352389) (lf 112159246352389)))) (node (node (node (lf 1335435) (lf 95666437537838) (lf 82467130441750) (lf 1335435)) (node (lf 26941189316623) (lf 1135033558256893980) (lf 26941189316623) (lf 26941189316623)) (node (lf 12691900407449987383320) (lf 117655797940278) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2089183) (lf 1022431475628900388) (lf 2089183) (lf 2089183))) (node (node (lf 80999653353768227677749252) (lf 131955086647372) (lf 972885277557686298) (lf 80999653353768227677749252)) (node (lf 33538661785629) (lf 8265105202209998159902) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892579) (lf 1135039059975962682) (lf 1892579) (lf 1892579)) (node (lf 3309863) (lf 124809469542470) (lf 3309863) (lf 3309863))) (node (node (lf 118207768879251) (lf 1144039658738401380) (lf 972867685371576356) (lf 118207768879251)) (node (lf 15638143177) (lf 1135024762163740716) (lf 15638143177) (lf 15638143177)) (node (lf 1941731) (lf 1026943868396666976) (lf 1941731) (lf 1941731)) (node (lf 3375457) (lf 76969840869388) (lf 3375457) (lf 3375457))) (node (node (lf 12013854883) (lf 1135006070465789980) (lf 120960775290940) (lf 12013854883)) (node (lf 1761491) (lf 1080966177230372916) (lf 1761491) (lf 1761491)) (node (lf 2023603) (lf 137998641889300) (lf 2023603) (lf 2023603)) (node (lf 112159246352412) (lf 120955809005582) (lf 112159246352412) (lf 112159246352412)))) (node (node (node (lf 122887) (lf 98964972617780) (lf 972859988790149142) (lf 122887)) (node (lf 3959873587) (lf 1008893184392396830) (lf 3959873587) (lf 3959873587)) (node (lf 1126021967399051474) (lf 131956831207478) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3514795) (lf 6644269104) (lf 3514795) (lf 3514795))) (node (node (lf 87420906365067) (lf 16106766343) (lf 120957419438112) (lf 87420906365067)) (node (lf 97322144410151951708749891) (lf 1135039058096914462) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9003074083391570215076) (lf 9371954907919625748556) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309881) (lf 639588115048153100) (lf 3309881) (lf 3309881))) (node (node (lf 5973155865) (lf 138546787581957) (lf 7674728331454972461094) (lf 5973155865)) (node (lf 44535388872717) (lf 16107110444) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 9372081021903331885156) (lf 7315693645) (lf 7315693645)) (node (lf 3359083) (lf 122060555780108) (lf 3359083) (lf 3359083))) (node (node (lf 88858040197222780681601030) (lf 981886979388424220) (lf 8560262142076933308496) (lf 88858040197222780681601030)) (node (lf 14832836757) (lf 963869284357554228) (lf 14832836757) (lf 14832836757)) (node (lf 2072821) (lf 137998776107030) (lf 2072821) (lf 2072821)) (node (lf 126452897726492) (lf 936830091722440724) (lf 126452897726492) (lf 126452897726492)))) (node (node (node (lf 598041) (lf 8926117942) (lf 3221487642) (lf 598041)) (node (lf 93091568025196665124454420) (lf 810734799580200990) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123710025162911) (lf 9298077849736501100602) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244303) (lf 124807857881144) (lf 3244303) (lf 3244303))) (node (node (lf 5436088337) (lf 1035947767908483077) (lf 108856349261856) (lf 5436088337)) (node (lf 47834058006599) (lf 98964099989548) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 1135030259721961550) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 999881590043754508) (lf 3162439) (lf 3162439))) (node (node (lf 33537051025429) (lf 1144001175226662940) (lf 14898659376) (lf 33537051025429)) (node (lf 130306960629901) (lf 8043618181331607306286) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735087) (lf 124803965386764) (lf 8523735087) (lf 8523735087)) (node (lf 3375485) (lf 990874390923231246) (lf 3375485) (lf 3375485))) (node (node (lf 3825606697) (lf 125351037091868) (lf 3825606697) (lf 3825606697)) (node (lf 12618104419557713788998) (lf 9298194940028278063156) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17114783975) (lf 124808529051674) (lf 17114783975) (lf 17114783975)) (node (lf 837756401169678366) (lf 738671706507608084) (lf 837756401169678366) (lf 837756401169678366))))) (node (node (node (node (lf 286739) (lf 119855693643820) (lf 122060555845652) (lf 286739)) (node (lf 24741897609229) (lf 1026943867054456860) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798002144061571222) (lf 1135019264605519926) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711436586065756220) (lf 15235514400) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1812045835) (lf 1135009369605242938) (lf 14898561050) (lf 1812045835)) (node (lf 11585104750433446281258) (lf 9297996769550045495326) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 15101321425) (lf 1080987068354265146) (lf 15101321425) (lf 15101321425)) (node (lf 3178785) (lf 127550328954940) (lf 3178785) (lf 3178785))) (node (node (lf 10182836929063844724740) (lf 1144037459110920199) (lf 90163711967268) (lf 10182836929063844724740)) (node (lf 5973352521) (lf 102262634922028) (lf 5973352521) (lf 5973352521)) (node (lf 909421) (lf 1008926171352268890) (lf 909421) (lf 909421)) (node (lf 3211609) (lf 972854491231813644) (lf 3211609) (lf 3211609))) (node (node (lf 53328528793629) (lf 1135002771930857500) (lf 120960775290936) (lf 53328528793629)) (node (lf 132505178579089) (lf 9371981913024715604014) (lf 132505178579089) (lf 132505178579089)) (node (lf 974899) (lf 1022425976594284558) (lf 974899) (lf 974899)) (node (lf 139647037456389) (lf 7674584203072756809742) (lf 139647037456389) (lf 139647037456389)))) (node (node (node (lf 1597603) (lf 981880385204600878) (lf 120956345647126) (lf 1597603)) (node (lf 11745452175) (lf 139654083887132) (lf 11745452175) (lf 11745452175)) (node (lf 15101272265) (lf 1135026961187029046) (lf 15101272265) (lf 15101272265)) (node (lf 2089201) (lf 1044959919126413348) (lf 2089201) (lf 2089201))) (node (node (lf 112709673787531) (lf 1135019265344110668) (lf 122059749982234) (lf 112709673787531)) (node (lf 11658900734477227884572) (lf 1080983767940284446) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 57731139018789) (lf 9372080998813587701818) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178801) (lf 124809335406672) (lf 3178801) (lf 3178801))) (node (node (lf 963853893275631750) (lf 126451891093511) (lf 7969876235535350530084) (lf 963853893275631750)) (node (lf 6107537483) (lf 1135026961187029036) (lf 6107537483) (lf 6107537483)) (node (lf 1958115) (lf 9371981940512506298464) (lf 1958115) (lf 1958115)) (node (lf 3375461) (lf 882782497342423052) (lf 3375461) (lf 3375461))) (node (node (lf 88253503491431971867082756) (lf 5234933788) (lf 7969885260326791331908) (lf 88253503491431971867082756)) (node (lf 14698602707) (lf 918833285265195060) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 1022435872601735188) (lf 1859795) (lf 1859795)) (node (lf 117653515763719) (lf 990910674807488526) (lf 117653515763719) (lf 117653515763719)))) (node (node (node (lf 1171591) (lf 1008905281503756340) (lf 972859988790181910) (lf 1171591)) (node (lf 12550824099) (lf 86869472018462) (lf 12550824099) (lf 12550824099)) (node (lf 15101305051) (lf 16107110454) (lf 15101305051) (lf 15101305051)) (node (lf 3211529) (lf 124807857881136) (lf 3211529) (lf 3211529))) (node (node (lf 783705509597364358) (lf 138547525812302) (lf 4026925088) (lf 783705509597364358)) (node (lf 1613893) (lf 9372080983420424912926) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 1135039061183922252) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473723) (lf 999877191997177868) (lf 3473723) (lf 3473723))) (node (node (lf 118757524684948) (lf 139646903238776) (lf 122060555993126) (lf 118757524684948)) (node (lf 114912724082885) (lf 139646433427500) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 1135033558257041510) (lf 7315497005) (lf 7315497005)) (node (lf 3285391) (lf 666610814203101198) (lf 3285391) (lf 3285391))) (node (node (lf 8486285992611741450374) (lf 131953878056988) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16443482309) (lf 8412697181293080428596) (lf 16443482309) (lf 16443482309)) (node (lf 2007221) (lf 1022435872735952918) (lf 2007221) (lf 2007221)) (node (lf 9060679708) (lf 1044916484389945364) (lf 9060679708) (lf 9060679708)))) (node (node (node (lf 1253511) (lf 125353251864630) (lf 114354578259994) (lf 1253511)) (node (lf 99517749035156) (lf 9297969747952281223198) (lf 99517749035156) (lf 99517749035156)) (node (lf 140202699579551) (lf 1035930175722340410) (lf 140202699579551) (lf 140202699579551)) (node (lf 3178773) (lf 127558583386168) (lf 3178773) (lf 3178773))) (node (node (lf 14026940557) (lf 1144034161046044762) (lf 14898659360) (lf 14026940557)) (node (lf 98531217821732469624815622) (lf 112155286749228) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500754985) (lf 138554572243022) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342663) (lf 76969035382796) (lf 3342663) (lf 3342663))) (node (node (lf 33537319477261) (lf 102258474057756) (lf 122059078811696) (lf 33537319477261)) (node (lf 8707854109071898132620) (lf 837765196256067630) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194287) (lf 137998105018380) (lf 16175194287) (lf 16175194287)) (node (lf 3473789) (lf 78069352316942) (lf 3473789) (lf 3473789))) (node (node (lf 15637749927) (lf 138546787237916) (lf 15637749927) (lf 15637749927)) (node (lf 122610110882003) (lf 1135006070466347060) (lf 122610110882003) (lf 122610110882003)) (node (lf 66528305946681) (lf 16846143514) (lf 66528305946681) (lf 66528305946681)) (node (lf 1035914782559158277) (lf 990882087907393556) (lf 1035914782559158277) (lf 1035914782559158277))))) (node (node (node (node (lf 1204357) (lf 126452763508780) (lf 82467398828054) (lf 1204357)) (node (lf 59927477755949) (lf 1135030259721961500) (lf 59927477755949) (lf 59927477755949)) (node (lf 1777753) (lf 123151745400886) (lf 1777753) (lf 1777753)) (node (lf 16980484317) (lf 127558583386144) (lf 16980484317) (lf 16980484317))) (node (node (lf 11476770955) (lf 112159246368844) (lf 14764408858) (lf 11476770955)) (node (lf 11585104749883086422042) (lf 1080976071358775326) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101272273) (lf 1080989267377553466) (lf 15101272273) (lf 15101272273)) (node (lf 3326241) (lf 1022435875822960708) (lf 3326241) (lf 3326241))) (node (node (lf 12147957909) (lf 125352379449349) (lf 122056796930084) (lf 12147957909)) (node (lf 14027399367) (lf 1026932871938015276) (lf 14027399367) (lf 14027399367)) (node (lf 909411) (lf 1080990369036681306) (lf 909411) (lf 909411)) (node (lf 3342681) (lf 738667308461096972) (lf 3342681) (lf 3342681))) (node (node (lf 10625756950164884652056) (lf 918833285130780700) (lf 936856480001851452) (lf 10625756950164884652056)) (node (lf 1080987069898653840) (lf 1135002771931463726) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 111830139851395718072385586) (lf 138003608616974) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 9060057116) (lf 936826793187737614) (lf 9060057116) (lf 9060057116)))) (node (node (node (lf 172037) (lf 131953073365038) (lf 7231862349700968775702) (lf 172037)) (node (lf 11215841098488869093392) (lf 783713199668428830) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 50033349713947) (lf 131956428505142) (lf 50033349713947) (lf 50033349713947)) (node (lf 2072801) (lf 124805710315558) (lf 2072801) (lf 2072801))) (node (node (lf 112159850864772) (lf 117656804573262) (lf 747687700647411744) (lf 112159850864772)) (node (lf 1433759) (lf 1008893186003435550) (lf 1433759) (lf 1433759)) (node (lf 130307766132933) (lf 8043744298613848326220) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309873) (lf 124809335472216) (lf 3309873) (lf 3309873))) (node (node (lf 2214797335) (lf 1144040758115811430) (lf 1044926379994775590) (lf 2214797335)) (node (lf 13758980291) (lf 1144037459110920236) (lf 13758980291) (lf 13758980291)) (node (lf 1859787) (lf 1135030259722158176) (lf 1859787) (lf 1859787)) (node (lf 3408231) (lf 972854491232043020) (lf 3408231) (lf 3408231))) (node (node (lf 810740302977712260) (lf 125351036895260) (lf 999917877686108228) (lf 810740302977712260)) (node (lf 14698569875) (lf 9298077846437966217268) (lf 14698569875) (lf 14698569875)) (node (lf 2007157) (lf 124804636295190) (lf 2007157) (lf 2007157)) (node (lf 119855827861532) (lf 675621309711040532) (lf 119855827861532) (lf 119855827861532)))) (node (node (node (lf 57349) (lf 98965107179572) (lf 7969885235038023893014) (lf 57349)) (node (lf 33538930286643) (lf 8043564129339985739806) (lf 33538930286643) (lf 33538930286643)) (node (lf 139103053766861) (lf 139646433427510) (lf 139103053766861) (lf 139103053766861)) (node (lf 3326217) (lf 124809065988144) (lf 3326217) (lf 3326217))) (node (node (lf 1140973581) (lf 1008923973201428566) (lf 14898561056) (lf 1140973581)) (node (lf 11953940559313576148996) (lf 1144009971319816236) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 135805324288167) (lf 9372081008709192351820) (lf 135805324288167) (lf 135805324288167)) (node (lf 3350935) (lf 666609714691473420) (lf 3350935) (lf 3350935))) (node (node (lf 50031738740763) (lf 86864371630108) (lf 14764408880) (lf 50031738740763)) (node (lf 121509793849485) (lf 95662746550318) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980484325) (lf 139654083887224) (lf 16980484325) (lf 16980484325)) (node (lf 3424627) (lf 675618011176157198) (lf 3424627) (lf 3424627))) (node (node (lf 1384489) (lf 963882476215304220) (lf 1384489) (lf 1384489)) (node (lf 1098999269854691524) (lf 9371927873127721943092) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8121147479) (lf 15233974298) (lf 8121147479) (lf 8121147479)) (node (lf 138547525812252) (lf 81367618813972) (lf 138547525812252) (lf 138547525812252)))) (node (node (node (lf 1253509) (lf 138547391594550) (lf 127550328406042) (lf 1253509)) (node (lf 1098977826827436180) (lf 981871586225602590) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1144037465621479582) (lf 1144016568389845050) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3293461) (lf 124807857881148) (lf 3293461) (lf 3293461))) (node (node (lf 1812111379) (lf 1035951068658057312) (lf 120959432949792) (lf 1812111379)) (node (lf 1035937878814244998) (lf 123151745204268) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282196222757367775272) (lf 1144052852273938510) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3457357) (lf 936825693675929612) (lf 3457357) (lf 3457357))) (node (node (lf 1302559) (lf 119852807585820) (lf 120960775290928) (lf 1302559)) (node (lf 12322920481182758551622) (lf 1080976072432517166) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175194345) (lf 124809334849548) (lf 16175194345) (lf 16175194345)) (node (lf 3383707) (lf 120955808727054) (lf 3383707) (lf 3383707))) (node (node (lf 3154485291) (lf 1035945568885194780) (lf 3154485291) (lf 3154485291)) (node (lf 122610110881943) (lf 102259816349750) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496543863466033208) (lf 137999849668640) (lf 13872496543863466033208) (lf 13872496543863466033208)) (node (lf 86869471903749) (lf 81367887446036) (lf 86869471903749) (lf 86869471903749)))))) (node (node (node (node (node (lf 90119) (lf 95666437472300) (lf 1044916484390223892) (lf 90119)) (node (lf 3959775243) (lf 1008926169741606940) (lf 3959775243) (lf 3959775243)) (node (lf 122609976631447) (lf 102262634922038) (lf 122609976631447) (lf 122609976631447)) (node (lf 2072827) (lf 6644269088) (lf 2072827) (lf 2072827))) (node (node (lf 1646737) (lf 102263641718842) (lf 936839987327189018) (lf 1646737)) (node (lf 11437512780695877238806) (lf 1144001175226859550) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 193520556769360) (lf 9371909862027747311674) (lf 193520556769360) (lf 193520556769360)) (node (lf 3277079) (lf 124809065988156) (lf 3277079) (lf 3277079))) (node (node (lf 12013723795) (lf 123154228772960) (lf 122059749982240) (lf 12013723795)) (node (lf 4899528773) (lf 139646432886828) (lf 4899528773) (lf 4899528773)) (node (lf 132506789388489) (lf 1080990368768245846) (lf 132506789388489) (lf 132506789388489)) (node (lf 3244369) (lf 738667307118886924) (lf 3244369) (lf 3244369))) (node (node (lf 1288047087694594062) (lf 8053424156) (lf 14764441656) (lf 1288047087694594062)) (node (lf 12396576851988690042896) (lf 1080983769014026286) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1085498367919587536) (lf 124804099424270) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3539327) (lf 882783596853854222) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1335431) (lf 138547525812268) (lf 122055857225750) (lf 1335431)) (node (lf 90673421238057828838834188) (lf 1144039658134208540) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12691792317210438467608) (lf 1008923970718318646) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 210015244730486) (lf 1022424878559035428) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 42334217674763) (lf 1035940071326973957) (lf 127550328635418) (lf 42334217674763)) (node (lf 33539064438813) (lf 1134993975838097438) (lf 33539064438813) (lf 33539064438813)) (node (lf 811075) (lf 9298194943326812946490) (lf 811075) (lf 811075)) (node (lf 3162407) (lf 1022431477910601798) (lf 3162407) (lf 3162407))) (node (node (lf 84023517438318590189256710) (lf 1144039658134208517) (lf 120957285367844) (lf 84023517438318590189256710)) (node (lf 15638012101) (lf 8053702700) (lf 15638012101) (lf 15638012101)) (node (lf 614443) (lf 1144034160576233562) (lf 614443) (lf 614443)) (node (lf 3490139) (lf 999889286625263628) (lf 3490139) (lf 3490139))) (node (node (lf 11476967587) (lf 1035926877187244060) (lf 1044943972181000252) (lf 11476967587)) (node (lf 5839151171) (lf 1144013269854765108) (lf 5839151171) (lf 5839151171)) (node (lf 2007219) (lf 124804502323220) (lf 2007219) (lf 2007219)) (node (lf 9060139036) (lf 122055320600590) (lf 9060139036) (lf 9060139036)))) (node (node (node (lf 1351813) (lf 837768495663366196) (lf 82467399008278) (lf 1351813)) (node (lf 3959857203) (lf 86866653446174) (lf 3959857203) (lf 3959857203)) (node (lf 122610379350227) (lf 125352379449398) (lf 122610379350227) (lf 122610379350227)) (node (lf 3227907) (lf 138003608813606) (lf 3227907) (lf 3227907))) (node (node (lf 81605370651179753903570950) (lf 126450682937349) (lf 91263223513120) (lf 81605370651179753903570950)) (node (lf 17114194079) (lf 1080990365010149406) (lf 17114194079) (lf 17114194079)) (node (lf 9003074085041039229092) (lf 1080983771027292236) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211577) (lf 16846143708) (lf 3211577) (lf 3211577))) (node (node (lf 5972893717) (lf 139654083944574) (lf 972868784883204134) (lf 5972893717)) (node (lf 981896882577490058) (lf 131956831207468) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9224444023323630321834) (lf 1135039062794535012) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3211625) (lf 8560172032700990390284) (lf 3211625) (lf 3211625))) (node (node (lf 1368103) (lf 918836583665713180) (lf 122060556255302) (lf 1368103)) (node (lf 14161584277) (lf 98964100202548) (lf 14161584277) (lf 14161584277)) (node (lf 8389566517) (lf 124804636475414) (lf 8389566517) (lf 8389566517)) (node (lf 125351036682247) (lf 81367081893908) (lf 125351036682247) (lf 125351036682247)))) (node (node (node (lf 598021) (lf 1144013269854748679) (lf 999917874599100438) (lf 598021)) (node (lf 64324987297813) (lf 783713204634501150) (lf 64324987297813) (lf 64324987297813)) (node (lf 123710025195735) (lf 8486421110491804434490) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293453) (lf 15234203704) (lf 3293453) (lf 3293453))) (node (node (lf 3288473613) (lf 1135024762902249558) (lf 14764408864) (lf 3288473613)) (node (lf 15369609413) (lf 963869282075574316) (lf 15369609413) (lf 15369609413)) (node (lf 8781695141208057757862) (lf 1144034160575987790) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227973) (lf 675616912067182604) (lf 3227973) (lf 3227973))) (node (node (lf 18143888236557) (lf 131951998779420) (lf 114354578489392) (lf 18143888236557)) (node (lf 130306155323533) (lf 7527109347266800336942) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927759) (lf 124803965206540) (lf 7449927759) (lf 7449927759)) (node (lf 3449251) (lf 675618013457858574) (lf 3449251) (lf 3449251))) (node (node (lf 3288670245) (lf 1144026463994478620) (lf 3288670245) (lf 3288670245)) (node (lf 1098999269854576788) (lf 1026919679140855860) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7986798679) (lf 15234203674) (lf 7986798679) (lf 7986798679)) (node (lf 86870478651422) (lf 120956211429396) (lf 86870478651422) (lf 86870478651422))))) (node (node (node (node (lf 155659) (lf 102263507337260) (lf 999913476418306068) (lf 155659)) (node (lf 12550758563) (lf 119854821228572) (lf 12550758563) (lf 12550758563)) (node (lf 135804116066455) (lf 963882476215304246) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 124807857881120) (lf 2072701) (lf 2072701))) (node (node (lf 7379454317793767374980) (lf 131953878671418) (lf 114354578391066) (lf 7379454317793767374980)) (node (lf 11511025036863824265240) (lf 8486340030305348829214) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101321437) (lf 9298140900131284402234) (lf 15101321437) (lf 15101321437)) (node (lf 3490077) (lf 16846127164) (lf 3490077) (lf 3490077))) (node (node (lf 29139004497941) (lf 1135030260326170720) (lf 1044953867785797664) (lf 29139004497941)) (node (lf 5436416069) (lf 1026922976333217836) (lf 5436416069) (lf 5436416069)) (node (lf 1049465172316979368) (lf 1135024762164019286) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3424599) (lf 76969840738316) (lf 3424599) (lf 3424599))) (node (node (lf 14966579351) (lf 95662746484764) (lf 120959567183928) (lf 14966579351)) (node (lf 132505178579145) (lf 1008901982096457774) (lf 132505178579145) (lf 132505178579145)) (node (lf 958515) (lf 78071969841166) (lf 958515) (lf 958515)) (node (lf 9060335621) (lf 122055320403982) (lf 9060335621) (lf 9060335621)))) (node (node (node (lf 1597579) (lf 837765197128482862) (lf 82467398877206) (lf 1597579)) (node (lf 11142328842871013457934) (lf 1144040757645852700) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 15101272279) (lf 1135024762163740726) (lf 15101272279) (lf 15101272279)) (node (lf 17114833137) (lf 1022435873675477028) (lf 17114833137) (lf 17114833137))) (node (node (lf 81000833945388945089052676) (lf 112158239719429) (lf 120959567183898) (lf 81000833945388945089052676)) (node (lf 68723570810925) (lf 1080981568916996126) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859779) (lf 1144046259230720058) (lf 1859779) (lf 1859779)) (node (lf 3457325) (lf 138003609075782) (lf 3457325) (lf 3457325))) (node (node (lf 118208171532435) (lf 131956831207429) (lf 122056797028388) (lf 118208171532435)) (node (lf 1663051) (lf 1144031961552699436) (lf 1663051) (lf 1663051)) (node (lf 2056429) (lf 9371972933313251541088) (lf 2056429) (lf 2056429)) (node (lf 3408225) (lf 936825693676109836) (lf 3408225) (lf 3408225))) (node (node (lf 12013887651) (lf 1144013269854748700) (lf 122060286918716) (lf 12013887651)) (node (lf 1794259) (lf 837768494790950964) (lf 1794259) (lf 1794259)) (node (lf 2056419) (lf 1022424877485293588) (lf 2056419) (lf 2056419)) (node (lf 8926117916) (lf 122055320633358) (lf 8926117916) (lf 8926117916)))) (node (node (node (lf 188423) (lf 98961281417223) (lf 120956345843734) (lf 188423)) (node (lf 12550840499) (lf 1026907583170314270) (lf 12550840499) (lf 12550840499)) (node (lf 1126021967399051466) (lf 126451891093558) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3547567) (lf 15234203696) (lf 3547567) (lf 3547567))) (node (node (lf 96217938911371) (lf 8926462030) (lf 122056931065888) (lf 96217938911371)) (node (lf 13356277955) (lf 1144046257351671838) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 1080989268585513036) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 6051171644292049518604) (lf 3359035) (lf 3359035))) (node (node (lf 10268893333) (lf 138547391594616) (lf 990906278371524646) (lf 10268893333)) (node (lf 12249124497688531386436) (lf 138554572242988) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315693613) (lf 131956831354982) (lf 7315693613) (lf 7315693613)) (node (lf 3391851) (lf 5534689832924518449166) (lf 3391851) (lf 3391851))) (node (node (lf 88859811084653856798556166) (lf 1008908577555300380) (lf 122060556337232) (lf 88859811084653856798556166)) (node (lf 16443449541) (lf 9298122882434240004148) (lf 16443449541) (lf 16443449541)) (node (lf 16980549813) (lf 1022424877619511318) (lf 16980549813) (lf 16980549813)) (node (lf 16107233308) (lf 972858889278275604) (lf 16107233308) (lf 16107233308)))) (node (node (node (lf 598057) (lf 9060335670) (lf 3758358554) (lf 598057)) (node (lf 93091568025198314593222676) (lf 8412526032412612132894) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 140202699612375) (lf 9371864826031473524794) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260687) (lf 124808529051704) (lf 3260687) (lf 3260687))) (node (node (lf 5436219409) (lf 131956026155098) (lf 114354578489376) (lf 5436219409)) (node (lf 56630687948871) (lf 1135006070465789996) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755045) (lf 1144037459110920270) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211591) (lf 76967961640972) (lf 3211591) (lf 3211591))) (node (node (lf 33537051025421) (lf 95660598984732) (lf 127550328635440) (lf 33537051025421)) (node (lf 8707854109071898132676) (lf 8412553062806469427246) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449731119) (lf 124803965452300) (lf 7449731119) (lf 7449731119)) (node (lf 3391869) (lf 999881590177972238) (lf 3391869) (lf 3391869))) (node (node (lf 7046832169) (lf 126450682937372) (lf 7046832169) (lf 7046832169)) (node (lf 12618104419557713788950) (lf 9371981916323250487348) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17114783959) (lf 124809065988122) (lf 17114783959) (lf 17114783959)) (node (lf 918821194462494750) (lf 738671706776043540) (lf 918821194462494750) (lf 918821194462494750))))) (node (node (node (node (lf 548899) (lf 123154228576300) (lf 82465519779862) (lf 548899)) (node (lf 33538393350181) (lf 1035951066443415580) (lf 33538393350181) (lf 33538393350181)) (node (lf 9076770979996205891734) (lf 1144026463994478646) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436586065690684) (lf 16846127136) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 2885787659) (lf 1135009369739460666) (lf 4026990618) (lf 2885787659)) (node (lf 11585104750433446281242) (lf 9371783745845017919518) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 123709890961617) (lf 1008908579166224442) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211553) (lf 127558583386172) (lf 3211553) (lf 3211553))) (node (node (lf 10182836931263069331460) (lf 1144037459715145824) (lf 90163980402724) (lf 10182836931263069331460)) (node (lf 7047094345) (lf 1135009369000722476) (lf 7047094345) (lf 7047094345)) (node (lf 893027) (lf 9371954915616207143002) (lf 893027) (lf 893027)) (node (lf 3227993) (lf 120955674558476) (lf 3227993) (lf 3227993))) (node (node (lf 53328528777241) (lf 1144009971319816220) (lf 122060286918712) (lf 53328528777241)) (node (lf 1080987069898653896) (lf 131953073258542) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 811091) (lf 1022431474152505358) (lf 811091) (lf 811091)) (node (lf 86863432089605) (lf 999889286759481358) (lf 86863432089605) (lf 86863432089605)))) (node (node (node (lf 7158066364012550996100) (lf 1008901982968873006) (lf 122055857274902) (lf 7158066364012550996100)) (node (lf 11745419407) (lf 138546787581980) (lf 11745419407) (lf 11745419407)) (node (lf 15101272217) (lf 1144034160575987766) (lf 15101272217) (lf 15101272217)) (node (lf 2089185) (lf 124805710217254) (lf 2089185) (lf 2089185))) (node (node (lf 79174300680324) (lf 1144026464464650316) (lf 120960775290906) (lf 79174300680324)) (node (lf 1532079) (lf 981871588239163422) (lf 1532079) (lf 1532079)) (node (lf 107598678076773038304280644) (lf 131955086180428) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211569) (lf 124809469624400) (lf 3211569) (lf 3211569))) (node (node (lf 963857191877664902) (lf 1135033558256893957) (lf 122060555976740) (lf 963857191877664902)) (node (lf 6107553867) (lf 131956428505132) (lf 6107553867) (lf 6107553867)) (node (lf 2056431) (lf 131956428701792) (lf 2056431) (lf 2056431)) (node (lf 3424613) (lf 936825693676175372) (lf 3424613) (lf 3424613))) (node (node (lf 88255274414891845003001860) (lf 117653515976732) (lf 8560181070686570725444) (lf 88255274414891845003001860)) (node (lf 14430134467) (lf 7896125296833490157620) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 124809334915092) (lf 1859763) (lf 1859763)) (node (lf 117656804573212) (lf 999917874062229518) (lf 117656804573212) (lf 117656804573212)))) (node (node (node (lf 1237127) (lf 1026919680013271092) (lf 120956345876502) (lf 1237127)) (node (lf 12550824083) (lf 1134993975837818910) (lf 12550824083) (lf 12550824083)) (node (lf 123709890977997) (lf 138554572242998) (lf 123709890977997) (lf 123709890977997)) (node (lf 3227913) (lf 114355853721648) (lf 3227913) (lf 3227913))) (node (node (lf 783713206245908614) (lf 139646903238734) (lf 114354578391072) (lf 783713206245908614)) (node (lf 55530505150531) (lf 95661135872044) (lf 55530505150531) (lf 55530505150531)) (node (lf 108203214782563297027211302) (lf 1144046260438679628) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3506491) (lf 666609712409772044) (lf 3506491) (lf 3506491))) (node (node (lf 32437673631771) (lf 139646433427463) (lf 1044957170481561638) (lf 32437673631771)) (node (lf 121510062301387) (lf 1144052852273938476) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175177957) (lf 1144040757646000230) (lf 16175177957) (lf 16175177957)) (node (lf 3482023) (lf 7231790287708884205582) (lf 3482023) (lf 3482023))) (node (node (lf 1035920284480454790) (lf 102262634922012) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14832672917) (lf 1080983769416679476) (lf 14832672917) (lf 14832672917)) (node (lf 2023543) (lf 124809334931478) (lf 2023543) (lf 2023543)) (node (lf 138546786828293) (lf 738671705165398036) (lf 138546786828293) (lf 138546786828293)))) (node (node (node (lf 1384583) (lf 16107216950) (lf 118753161642010) (lf 1384583)) (node (lf 134152566751396) (lf 9371756724247253647390) (lf 134152566751396) (lf 134152566751396)) (node (lf 1144037465621479638) (lf 131953878220858) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3195157) (lf 107758783856700) (lf 3195157) (lf 3195157))) (node (node (lf 114358941237388) (lf 1026943867054456837) (lf 127550328635424) (lf 114358941237388)) (node (lf 127008023060679) (lf 5234933804) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738633) (lf 139654083887182) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375437) (lf 76969572253708) (lf 3375437) (lf 3375437))) (node (node (lf 33537050976269) (lf 112155286667292) (lf 1044943972181000240) (lf 33537050976269)) (node (lf 8707854107422429315212) (lf 9297996778346138517550) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 1022424876948422668) (lf 17114718439) (lf 17114718439)) (node (lf 3506557) (lf 882783596853805070) (lf 3506557) (lf 3506557))) (node (node (lf 15637749925) (lf 139646433083420) (lf 15637749925) (lf 15637749925)) (node (lf 119311441748167) (lf 1144013269855305780) (lf 119311441748167) (lf 119311441748167)) (node (lf 66527500640313) (lf 127558583386138) (lf 66527500640313) (lf 66527500640313)) (node (lf 1035914784774340638) (lf 747678906030800916) (lf 1035914784774340638) (lf 1035914784774340638))))) (node (node (node (node (lf 1335429) (lf 16107216940) (lf 882787994900316182) (lf 1335429)) (node (lf 33538124849165) (lf 1144037459110920220) (lf 33538124849165) (lf 33538124849165)) (node (lf 53332287348809) (lf 125351037091894) (lf 53332287348809) (lf 53332287348809)) (node (lf 1139548161054703836) (lf 124805575999524) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 13624254603) (lf 963882479369502796) (lf 114354578489370) (lf 13624254603)) (node (lf 137451504287914) (lf 9298077834343338311710) (lf 137451504287914) (lf 137451504287914)) (node (lf 1013431976714764496) (lf 9298185936127558189114) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178789) (lf 124809335308356) (lf 3178789) (lf 3178789))) (node (node (lf 810731505810817156) (lf 125353252028516) (lf 1044925280483147812) (lf 810731505810817156)) (node (lf 14564270279) (lf 131955086164012) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 131956026048602) (lf 909387) (lf 909387)) (node (lf 3359067) (lf 738667308729532428) (lf 3359067) (lf 3359067))) (node (node (lf 10625756950164884619280) (lf 98961281417244) (lf 972885277557686332) (lf 10625756950164884619280)) (node (lf 1080987069898621072) (lf 1144009971320422446) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2023669) (lf 1022399588717477908) (lf 2023669) (lf 2023669)) (node (lf 95666437472284) (lf 972855590743572494) (lf 95666437472284) (lf 95666437472284)))) (node (node (node (lf 303109) (lf 1135002772535476270) (lf 7231871356900223533078) (lf 303109)) (node (lf 1369121227842846736) (lf 810734797835304990) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1558312547387064394) (lf 123153356161078) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1974497) (lf 1022424878693253158) (lf 1974497) (lf 1974497))) (node (node (lf 1171471) (lf 119855693643854) (lf 90163174998048) (lf 1171471)) (node (lf 2089135) (lf 9298167906335885885470) (lf 2089135) (lf 2089135)) (node (lf 134705812644037) (lf 1080981572004003916) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326257) (lf 124809469689944) (lf 3326257) (lf 3326257))) (node (node (lf 3825410071) (lf 1144040757645852679) (lf 91263492096038) (lf 3825410071)) (node (lf 14698520779) (lf 131956696973356) (lf 14698520779) (lf 14698520779)) (node (lf 1859755) (lf 1144037459111116896) (lf 1859755) (lf 1859755)) (node (lf 3424615) (lf 120955674787852) (lf 3424615) (lf 3424615))) (node (node (lf 1026913085091496068) (lf 16106569756) (lf 8560262135479863541828) (lf 1026913085091496068)) (node (lf 14832836819) (lf 9371864822732938641460) (lf 14832836819) (lf 14832836819)) (node (lf 8389599349) (lf 124804636344342) (lf 8389599349) (lf 8389599349)) (node (lf 123151744991237) (lf 675621310113693716) (lf 123151744991237) (lf 123151744991237)))) (node (node (node (lf 139271) (lf 1135006071070359604) (lf 990900779739562006) (lf 139271)) (node (lf 33538930286629) (lf 8264925058224903012382) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101305037) (lf 1144052852273938486) (lf 15101305037) (lf 15101305037)) (node (lf 3178765) (lf 15235514416) (lf 3178765) (lf 3178765))) (node (node (lf 2214731791) (lf 1026938371710943318) (lf 127550328537120) (lf 2214731791)) (node (lf 11953940561512800755716) (lf 98959670804524) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 128108608413863) (lf 131955757334606) (lf 128108608413863) (lf 128108608413863)) (node (lf 3547567) (lf 7674512144379207122956) (lf 3547567) (lf 3547567))) (node (node (lf 85231410240267290920763402) (lf 86865042718748) (lf 14898626608) (lf 85231410240267290920763402)) (node (lf 121510062301381) (lf 131953072717870) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676941) (lf 1144052859924365436) (lf 15906676941) (lf 15906676941)) (node (lf 3252619) (lf 675618011578810382) (lf 3252619) (lf 3252619))) (node (node (lf 2751782949) (lf 1008918473160097820) (lf 2751782949) (lf 2751782949)) (node (lf 990910679371776148) (lf 1080987067951611956) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8121147447) (lf 124805575901210) (lf 8121147447) (lf 8121147447)) (node (lf 139646432673797) (lf 81367887249428) (lf 139646432673797) (lf 139646432673797)))) (node (node (node (lf 1384581) (lf 138547525812278) (lf 90163711868954) (lf 1384581)) (node (lf 134152566636692) (lf 1008893184392478750) (lf 134152566636692) (lf 134152566636692)) (node (lf 1144037465621446814) (lf 8265105217603160948794) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3326229) (lf 114355853721660) (lf 3326229) (lf 3326229))) (node (node (lf 1812127763) (lf 131956428808288) (lf 1044942872669356064) (lf 1812127763)) (node (lf 8486466154191170060422) (lf 125351036895276) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404901) (lf 1080983771698380886) (lf 132506789404901) (lf 132506789404901)) (node (lf 3440975) (lf 972854491231764492) (lf 3440975) (lf 3440975))) (node (node (lf 18144022454295) (lf 123151745122332) (lf 14899970096) (lf 18144022454295)) (node (lf 12322920481182758551566) (lf 95665565319214) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175194321) (lf 124809469067276) (lf 16175194321) (lf 16175194321)) (node (lf 3408255) (lf 122055320354830) (lf 3408255) (lf 3408255))) (node (node (lf 3020251171) (lf 131955757334556) (lf 3020251171) (lf 3020251171)) (node (lf 135804250415303) (lf 963872580610506806) (lf 135804250415303) (lf 135804250415303)) (node (lf 1024123) (lf 15234105376) (lf 1024123) (lf 1024123)) (node (lf 86870479274014) (lf 936830091722686484) (lf 86870479274014) (lf 86870479274014)))))) (node (node (node (node (node (lf 155655) (lf 98959536521221) (lf 7305793440084505690132) (lf 155655)) (node (lf 11745452195) (lf 1026940568519524380) (lf 11745452195) (lf 11745452195)) (node (lf 118211661586583) (lf 1135009369000722486) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089211) (lf 15234203680) (lf 2089211) (lf 2089211))) (node (node (lf 1384601) (lf 963872583764852794) (lf 972868784883023898) (lf 1384601)) (node (lf 31339772813353) (lf 7896044219945569435678) (lf 31339772813353) (lf 31339772813353)) (node (lf 193520556769312) (lf 8265123232001670463546) (lf 193520556769312) (lf 193520556769312)) (node (lf 3326231) (lf 138003205521468) (lf 3326231) (lf 3326231))) (node (node (lf 14161207443) (lf 123153356161031) (lf 1044949469739221024) (lf 14161207443)) (node (lf 5436416071) (lf 918836583665713196) (lf 5436416071) (lf 5436416071)) (node (lf 132506789388457) (lf 131955757613142) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260753) (lf 747674506507845644) (lf 3260753) (lf 3260753))) (node (node (lf 1288046537603203086) (lf 138546786959388) (lf 14898659384) (lf 1288046537603203086)) (node (lf 12396644407632502259728) (lf 9298140893534214635566) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974965) (lf 124804099473422) (lf 974965) (lf 974965)) (node (lf 86870478536709) (lf 936826793187606542) (lf 86870478536709) (lf 86870478536709)))) (node (node (node (lf 1597575) (lf 139646903238700) (lf 747680004065984534) (lf 1597575)) (node (lf 90673421238059478307602444) (lf 131956831207452) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12691900403601495359512) (lf 1035945568885194806) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 210015244730478) (lf 1022425978070679588) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 42333143965709) (lf 1035940073541779532) (lf 891820483057057818) (lf 42333143965709)) (node (lf 68723570860077) (lf 1144001175227056158) (lf 68723570860077) (lf 68723570860077)) (node (lf 811043) (lf 9371981919621785370682) (lf 811043) (lf 811043)) (node (lf 3227943) (lf 1022435875957178438) (lf 3227943) (lf 3227943))) (node (node (lf 84023517546404981246148614) (lf 1144039658604183652) (lf 1044925280483213348) (lf 84023517546404981246148614)) (node (lf 14564335817) (lf 138546787237932) (lf 14564335817) (lf 14564335817)) (node (lf 109412288176133264657432618) (lf 9372081016405773746266) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3539291) (lf 747674507984289804) (lf 3539291) (lf 3539291))) (node (node (lf 12013838499) (lf 131953475354652) (lf 120960238354492) (lf 12013838499)) (node (lf 6107586627) (lf 8264979113515059462196) (lf 6107586627) (lf 6107586627)) (node (lf 2023651) (lf 81370504724500) (lf 2023651) (lf 2023651)) (node (lf 102263507337244) (lf 936826793187835918) (lf 102263507337244) (lf 102263507337244)))) (node (node (node (lf 1613957) (lf 918833289090400308) (lf 122055857405974) (lf 1613957)) (node (lf 3557187619) (lf 963857187447603230) (lf 3557187619) (lf 3557187619)) (node (lf 122610379350219) (lf 1135032458745249846) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260675) (lf 1044959919260631078) (lf 3260675) (lf 3260675))) (node (node (lf 81605370723237347941498886) (lf 126452763508814) (lf 91263491948576) (lf 81605370723237347941498886)) (node (lf 139650460401822) (lf 9298194927933650157598) (lf 139650460401822) (lf 139650460401822)) (node (lf 8707908163813707907236) (lf 9371927886321861476428) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227961) (lf 127558584336488) (lf 3227961) (lf 3227961))) (node (node (lf 3825475609) (lf 139654083887111) (lf 120957419618342) (lf 3825475609)) (node (lf 1679437) (lf 1135033558256893996) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1144046262049292388) (lf 1941613) (lf 1941613)) (node (lf 3228009) (lf 7969930265536739541004) (lf 3228009) (lf 3228009))) (node (node (lf 56628540153895) (lf 102259816349724) (lf 990910679236673616) (lf 56628540153895)) (node (lf 14832836805) (lf 1135006070466002996) (lf 14832836805) (lf 14832836805)) (node (lf 7852564533) (lf 82470016352278) (lf 7852564533) (lf 7852564533)) (node (lf 125353386082332) (lf 81367618764820) (lf 125353386082332) (lf 125353386082332)))) (node (node (node (lf 335889) (lf 102263507337270) (lf 122060555862038) (lf 335889)) (node (lf 93091568025198314593337380) (lf 9297942726354516951070) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 140202833862875) (lf 1080976073237823546) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162383) (lf 16844816440) (lf 3162383) (lf 3162383))) (node (node (lf 5435957261) (lf 1008926172224684122) (lf 14898626592) (lf 5435957261)) (node (lf 8412634141899923931268) (lf 1008905279020367916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076843046387410583718) (lf 131956428505166) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260741) (lf 6124994649384040972300) (lf 3260741) (lf 3260741))) (node (node (lf 33537319477275) (lf 86869471903772) (lf 118753161871408) (lf 33537319477275)) (node (lf 121509793800333) (lf 837765193437495342) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927727) (lf 124803965255692) (lf 7449927727) (lf 7449927727)) (node (lf 3187075) (lf 7231799294908138962958) (lf 3187075) (lf 3187075))) (node (node (lf 3825541157) (lf 119852807864348) (lf 3825541157) (lf 3825541157)) (node (lf 1761367) (lf 9371972909123995729972) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 16844816410) (lf 7986798647) (lf 7986798647)) (node (lf 783713205641134110) (lf 122055723057172) (lf 783713205641134110) (lf 783713205641134110))))) (node (node (node (node (lf 286731) (lf 112159112134700) (lf 990910675210141716) (lf 286731)) (node (lf 12550758539) (lf 1135026961187029020) (lf 12550758539) (lf 12550758539)) (node (lf 9076798002144061571270) (lf 1008918473160097846) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711436586065756268) (lf 124808529051680) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1138699) (lf 131953878687802) (lf 118753161773082) (lf 1138699)) (node (lf 11511308765289616048152) (lf 1080966175753977886) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123710025179345) (lf 9371927876426256826426) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408159) (lf 14898978876) (lf 3408159) (lf 3408159))) (node (node (lf 83417800140907063963435012) (lf 1135030260460388448) (lf 14899970080) (lf 83417800140907063963435012)) (node (lf 5973286981) (lf 1035930175722176556) (lf 5973286981) (lf 5973286981)) (node (lf 1080992019110232232) (lf 9372081014206750490710) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3490135) (lf 891789696731185164) (lf 3490135) (lf 3490135))) (node (node (lf 14966579343) (lf 131953072652316) (lf 120960238354488) (lf 14966579343)) (node (lf 132506252353741) (lf 9371954891426951331886) (lf 132506252353741) (lf 132506252353741)) (node (lf 974947) (lf 124804099702798) (lf 974947) (lf 974947)) (node (lf 123154362793989) (lf 1044913185855111182) (lf 123154362793989) (lf 123154362793989)))) (node (node (node (lf 1335443) (lf 918829990421299246) (lf 882787994900365334) (lf 1335443)) (node (lf 11142328842320922066958) (lf 16107110428) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14564384969) (lf 1008926169741606966) (lf 14564384969) (lf 14564384969)) (node (lf 2089213) (lf 124809335046180) (lf 2089213) (lf 2089213))) (node (node (lf 81000834017446539126980612) (lf 112159112495180) (lf 972891874627551258) (lf 81000834017446539126980612)) (node (lf 68723570810909) (lf 9298122870339612098590) (lf 68723570810909) (lf 68723570810909)) (node (lf 1859747) (lf 1135009369001230394) (lf 1859747) (lf 1859747)) (node (lf 3457327) (lf 1044959921408114758) (lf 3457327) (lf 3457327))) (node (node (lf 711652314142883974) (lf 131956831461478) (lf 1044925280483246116) (lf 711652314142883974)) (node (lf 5302231115) (lf 1026940568519524396) (lf 5302231115) (lf 5302231115)) (node (lf 1941707) (lf 1080990369439334496) (lf 1941707) (lf 1941707)) (node (lf 3490145) (lf 122055186317324) (lf 3490145) (lf 3490145))) (node (node (lf 1351717) (lf 102258474139676) (lf 14899970108) (lf 1351717)) (node (lf 1728707) (lf 9297996781644673400884) (lf 1728707) (lf 1728707)) (node (lf 2056403) (lf 1022425976996937748) (lf 2056403) (lf 2056403)) (node (lf 5234720775) (lf 990906276760911886) (lf 5234720775) (lf 5234720775)))) (node (node (node (lf 319495) (lf 98965106835508) (lf 122055857471510) (lf 319495)) (node (lf 12148170915) (lf 1035914782559272990) (lf 12148170915) (lf 12148170915)) (node (lf 1126020867820241098) (lf 1135033558256894006) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3383707) (lf 16844816432) (lf 3383707) (lf 3383707))) (node (node (lf 6420178585566483398790) (lf 9060679758) (lf 1044926379994693664) (lf 6420178585566483398790)) (node (lf 13624729795) (lf 1134993975838441502) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 1080990368097157196) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391803) (lf 639588116121894924) (lf 3391803) (lf 3391803))) (node (node (lf 14563877015) (lf 138547525812344) (lf 999913477626265638) (lf 14563877015)) (node (lf 12249124497688531386380) (lf 139654083887148) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8389501005) (lf 1135039062928752742) (lf 8389501005) (lf 8389501005)) (node (lf 3457387) (lf 666610811921399822) (lf 3457387) (lf 3457387))) (node (node (lf 88859811120682653817520134) (lf 1026922976333217820) (lf 122060556402776) (lf 88859811120682653817520134)) (node (lf 14564237461) (lf 9371909858729212428340) (lf 14564237461) (lf 14564237461)) (node (lf 2007269) (lf 1022425977131155478) (lf 2007269) (lf 2007269)) (node (lf 8926461980) (lf 120956211380244) (lf 8926461980) (lf 8926461980)))) (node (node (node (lf 79791760605869320014184452) (lf 119855693643830) (lf 4026794010) (lf 79791760605869320014184452)) (node (lf 99517816152213) (lf 1080962877219045406) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245099679) (lf 963872580610670650) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293455) (lf 124809065988152) (lf 3293455) (lf 3293455))) (node (node (lf 9731956877) (lf 119855693889626) (lf 118753161871392) (lf 9731956877)) (node (lf 98530627489893313900199942) (lf 1144013269854748716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498697) (lf 131956831207502) (lf 57731273498697) (lf 57731273498697)) (node (lf 3227975) (lf 738667307118837772) (lf 3227975) (lf 3227975))) (node (node (lf 18143888187405) (lf 98959536521244) (lf 891820483057057840) (lf 18143888187405)) (node (lf 8117504253868195217548) (lf 8486340039101441851438) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175194343) (lf 76972458213388) (lf 16175194343) (lf 16175194343)) (node (lf 3416479) (lf 78068547010574) (lf 3416479) (lf 3416479))) (node (node (lf 7046897705) (lf 16106766364) (lf 7046897705) (lf 7046897705)) (node (lf 12618104419557713690646) (lf 131953475911732) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16577781975) (lf 15235514394) (lf 16577781975) (lf 16577781975)) (node (lf 86870478929950) (lf 7231862348601457147924) (lf 86870478929950) (lf 86870478929950))))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353251864620) (lf 82466593521686) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 131956428505116) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076798002144061472918) (lf 117653516173366) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020088513050675347516) (lf 15235530784) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1812062219) (lf 1144016568860000314) (lf 114354578456602) (lf 1812062219)) (node (lf 11585104750433446215706) (lf 7896125284738862252062) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 15101305049) (lf 9298167921729048674362) (lf 15101305049) (lf 15101305049)) (node (lf 3244321) (lf 1022425980218163268) (lf 3244321) (lf 3244321))) (node (node (lf 99516071190675) (lf 1035953265466703877) (lf 936838887815643172) (lf 99516071190675)) (node (lf 7047159881) (lf 1144016568389681196) (lf 7047159881) (lf 7047159881)) (node (lf 893003) (lf 1080989269525037146) (lf 893003) (lf 893003)) (node (lf 3277145) (lf 122055186186252) (lf 3277145) (lf 3277145))) (node (node (lf 10625473221738958618640) (lf 98959670804508) (lf 14899970104) (lf 10625473221738958618640)) (node (lf 1008921229187940496) (lf 1135039059170656302) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 811059) (lf 1022435872199081998) (lf 811059) (lf 811059)) (node (lf 86870478536732) (lf 747675607495917582) (lf 86870478536732) (lf 86870478536732)))) (node (node (node (lf 1089541) (lf 1026916381478387758) (lf 1044917583901622294) (lf 1089541)) (node (lf 16040452239) (lf 139646433427484) (lf 16040452239) (lf 16040452239)) (node (lf 1008925627905540248) (lf 1026943867054456886) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16980517089) (lf 124805710282790) (lf 16980517089) (lf 16980517089))) (node (node (lf 918813498284261508) (lf 1144026464598868044) (lf 122060286918682) (lf 918813498284261508)) (node (lf 1532063) (lf 9371927861033094037534) (lf 1532063) (lf 1532063)) (node (lf 107598678076773038304280612) (lf 112158239735884) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244337) (lf 138003609157712) (lf 3244337) (lf 3244337))) (node (node (lf 963857191810515078) (lf 1135033558995271782) (lf 91263223595046) (lf 963857191810515078)) (node (lf 6107521091) (lf 123153356161068) (lf 6107521091) (lf 6107521091)) (node (lf 1958091) (lf 1135039062526099552) (lf 1958091) (lf 1958091)) (node (lf 3457381) (lf 122055186382860) (lf 3457381) (lf 3457381))) (node (node (lf 99517145063587) (lf 119852807667740) (lf 7969930296323065118788) (lf 99517145063587)) (node (lf 14430134419) (lf 1080976072835170356) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 138003608666132) (lf 1728691) (lf 1728691)) (node (lf 119855693643804) (lf 122060555796494) (lf 119855693643804) (lf 119855693643804)))) (node (node (node (lf 1368199) (lf 131953476018228) (lf 122055857504278) (lf 1368199)) (node (lf 837768498751226002) (lf 1144001175226777630) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14832853197) (lf 139654083887158) (lf 14832853197) (lf 14832853197)) (node (lf 3260681) (lf 124808529051696) (lf 3260681) (lf 3260681))) (node (node (lf 783713206178758790) (lf 139647037456462) (lf 118753161773088) (lf 783713206178758790)) (node (lf 55530505183301) (lf 837765192095219756) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777095) (lf 1135019264605880396) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522875) (lf 666609712812425228) (lf 3522875) (lf 3522875))) (node (node (lf 50029859676187) (lf 1144052852743716988) (lf 4026990640) (lf 50029859676187)) (node (lf 114912724082829) (lf 810743598491795502) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980517101) (lf 9372081023002843512934) (lf 16980517101) (lf 16980517101)) (node (lf 3359091) (lf 990873291411587086) (lf 3359091) (lf 3359091))) (node (node (lf 1035923583082487942) (lf 1135009369000722460) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 16443482261) (lf 981883682867068980) (lf 16443482261) (lf 16443482261)) (node (lf 8523817079) (lf 124809469149206) (lf 8523817079) (lf 8523817079)) (node (lf 138547391594524) (lf 747678904554356756) (lf 138547391594524) (lf 138547391594524)))) (node (node (node (lf 1646727) (lf 16107233334) (lf 14764212250) (lf 1646727)) (node (lf 134152566751380) (lf 837756396002263070) (lf 134152566751380) (lf 134152566751380)) (node (lf 1008928926708973726) (lf 102262635085882) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3227925) (lf 124807723647036) (lf 3227925) (lf 3227925))) (node (node (lf 1204243) (lf 1026943869403299936) (lf 936856480001851424) (lf 1204243)) (node (lf 127008023044291) (lf 117653515976748) (lf 127008023044291) (lf 127008023044291)) (node (lf 13282128667113555558440) (lf 138546787582030) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391821) (lf 76969840689164) (lf 3391821) (lf 3391821))) (node (node (lf 10478020867438799962132) (lf 5234851868) (lf 120960238354480) (lf 10478020867438799962132)) (node (lf 8707854109071898083468) (lf 9371783754641110941742) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911023) (lf 1022431474018287628) (lf 16040911023) (lf 16040911023)) (node (lf 3539325) (lf 936826793187557390) (lf 3539325) (lf 3539325))) (node (node (lf 127554691580068) (lf 981902372551442460) (lf 127554691580068) (lf 127554691580068)) (node (lf 122610110881991) (lf 9372080995515052818484) (lf 122610110881991) (lf 122610110881991)) (node (lf 13872496543863466164312) (lf 124805575901216) (lf 13872496543863466164312) (lf 13872496543863466164312)) (node (lf 131951999623198) (lf 81367887380500) (lf 131951999623198) (lf 131951999623198))))) (node (node (node (node (lf 1597573) (lf 8053424133) (lf 936831191234068502) (lf 1597573)) (node (lf 59926403915789) (lf 131956696973340) (lf 59926403915789) (lf 59926403915789)) (node (lf 66526963769431) (lf 16106766390) (lf 66526963769431) (lf 66526963769431)) (node (lf 2089087) (lf 124805576065060) (lf 2089087) (lf 2089087))) (node (node (lf 11476787339) (lf 981896877879017548) (lf 118753161871386) (lf 11476787339)) (node (lf 33539064504365) (lf 9371864810638310735902) (lf 33539064504365) (lf 33539064504365)) (node (lf 1859683) (lf 9371972912422530613306) (lf 1859683) (lf 1859683)) (node (lf 3195173) (lf 124809469526084) (lf 3195173) (lf 3195173))) (node (node (lf 1237015) (lf 125352379449351) (lf 90163980468260) (lf 1237015)) (node (lf 15638012103) (lf 112158239719468) (lf 15638012103) (lf 15638012103)) (node (lf 909355) (lf 1135039062123446362) (lf 909355) (lf 909355)) (node (lf 3391835) (lf 7231862344203410636812) (lf 3391835) (lf 3391835))) (node (node (lf 10625756950164750401552) (lf 981883680853491740) (lf 120959432949820) (lf 10625756950164750401552)) (node (lf 8855446076609772716176) (lf 9372080992216517935150) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2056437) (lf 124804502077460) (lf 2056437) (lf 2056437)) (node (lf 98964972404764) (lf 120955808907278) (lf 98964972404764) (lf 98964972404764)))) (node (node (node (lf 565253) (lf 1135002772669693998) (lf 7305658333195195957270) (lf 565253)) (node (lf 1369121227708629008) (lf 86865042833438) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1558312547387064346) (lf 1135030259721961526) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 139654890127584) (lf 1022425978204897318) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 25840603766799) (lf 123154228576334) (lf 90163711868960) (lf 25840603766799)) (node (lf 2089119) (lf 9371954882630858309662) (lf 2089119) (lf 2089119)) (node (lf 134705812644005) (lf 963882478497087564) (lf 134705812644005) (lf 134705812644005)) (node (lf 3424565) (lf 138003609223256) (lf 3424565) (lf 3424565))) (node (node (lf 5972893719) (lf 16107217016) (lf 122056931213350) (lf 5972893719)) (node (lf 13758980235) (lf 125352379449388) (lf 13758980235) (lf 13758980235)) (node (lf 2056395) (lf 9372081019704308629600) (lf 2056395) (lf 2056395)) (node (lf 3457383) (lf 122055186415628) (lf 3457383) (lf 3457383))) (node (node (lf 8412526037914533249156) (lf 8053506076) (lf 122060556238916) (lf 8412526037914533249156)) (node (lf 14564352149) (lf 963869282075787316) (lf 14564352149) (lf 14564352149)) (node (lf 8121131109) (lf 137998775877654) (lf 8121131109) (lf 8121131109)) (node (lf 123151744991239) (lf 675621311724306452) (lf 123151744991239) (lf 123151744991239)))) (node (node (node (lf 204807) (lf 1135006071204577332) (lf 990906277297782806) (lf 204807)) (node (lf 33538930286613) (lf 8412499010814847860766) (lf 33538930286613) (lf 33538930286613)) (node (lf 16980386013) (lf 918836583800078394) (lf 16980386013) (lf 16980386013)) (node (lf 3195149) (lf 16846143536) (lf 3195149) (lf 3195149))) (node (node (lf 3288473615) (lf 131955757719638) (lf 4026990624) (lf 3288473615)) (node (lf 13758931139) (lf 837768490630152236) (lf 13758931139) (lf 13758931139)) (node (lf 131407143297191) (lf 117655797940302) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424579) (lf 990873291277369356) (lf 3424579) (lf 3424579))) (node (node (lf 85232590831888008332066826) (lf 86866653331484) (lf 127550328602672) (lf 85232590831888008332066826)) (node (lf 130306155323589) (lf 95665565122606) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484301) (lf 1144052852273938552) (lf 16980484301) (lf 16980484301)) (node (lf 3375481) (lf 6124994650483552600078) (lf 3375481) (lf 3375481))) (node (node (lf 3288670247) (lf 1026932871938015260) (lf 3288670247) (lf 3288670247)) (node (lf 1098999269854691476) (lf 1008905280631341108) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8523800679) (lf 15234105370) (lf 8523800679) (lf 8523800679)) (node (lf 139646903238684) (lf 882786895388737556) (lf 139646903238684) (lf 139646903238684)))) (node (node (node (lf 1646725) (lf 139646903238710) (lf 936838887815544858) (lf 1646725)) (node (lf 31339772698647) (lf 131951998976030) (lf 31339772698647) (lf 31339772698647)) (node (lf 1144036915530088606) (lf 1080981570796044346) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3162391) (lf 124808529051708) (lf 3162391) (lf 3162391))) (node (node (lf 10134659219) (lf 131956428505095) (lf 120959567183904) (lf 10134659219)) (node (lf 1035945575462789254) (lf 16106569772) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 128108608659657) (lf 9371927891819419615318) (lf 128108608659657) (lf 128108608659657)) (node (lf 3457359) (lf 120955674509324) (lf 3457359) (lf 3457359))) (node (node (lf 18144022454287) (lf 125351036813340) (lf 127558247841840) (lf 18144022454287)) (node (lf 1712209) (lf 1135002771931119662) (lf 1712209) (lf 1712209)) (node (lf 16175177961) (lf 138003608600588) (lf 16175177961) (lf 16175177961)) (node (lf 3441023) (lf 78068547059726) (lf 3441023) (lf 3441023))) (node (node (lf 3959791659) (lf 117655797940252) (lf 3959791659) (lf 3959791659)) (node (lf 119311441649815) (lf 981886979388424246) (lf 119311441649815) (lf 119311441649815)) (node (lf 1040507) (lf 16844718112) (lf 1040507) (lf 1040507)) (node (lf 1134993976576671774) (lf 936830091722719252) (lf 1134993976576671774) (lf 1134993976576671774)))))))
set_option maxRecDepth 524288 in
private def p27112 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa12327c2ed09a1192639792488c1f183c15a8b568c4f154c05491e48c1f193c5eb82b714e215ac2ff86270efa192438f860f17e51c7e38f856b0bfe189c3be86490e9a193c5eb860b23be151c2af855b17722bac5f2833303f61284293471f8ad617fc313877d0c921c7c3278bd7056e29c491f8bf308c22ee48f789a8a47f15ac2ff86270efa19243278bd7056e29c4307d23f0c1d193e15b8a710ad617fc42d88590776189c3bc864f0e56114c22b8bdf13522ee40c99274a3af0cf41d68457089d0eee30583bb053a475c1298255249d4a361d1843c8d131d9c344528b8d324a2632b806e8777182c2a1820d041e0eea363c75d0d8d4a1e0fa850e8e331c64365c7290d954a161d183eca4f310b493c528389ba14323a7c74f0a4d493630585b704a609549268450a50319243b652338c021de43be864f0c921dac38f92330a2e185293fc55124ae2f1291ec6010666153c91e527d8412151293dc2e506d949e61d58412a4ef1dec38e52498c02110421f851d2491183e300871f0eda183a93ac48907022f12939c5ff0c4d49c6305820f05392e8e9368ba2a4df15a4313526d8bc61892397c5fd0ef21df432786490ed61c7c307464b8c961cba307c441087e145c2c5860ea4d7187c31f52698ad22f125f7c55717dd499e3198beea4bf154492f8620882f0ebc1d880348823105c2d48410a4cb15ac6a652638bfe183c35892618bfe177c2b1862289ab128c26a525f8d62185292ec1f303e213120e9c4ab095e074a3a5c64f0e96149a30bc61724b7149c3b5877b0e951c963258724a4b3153c92bc5ff24a6183c92ac76b0c9e1c743bc9202a4a70cd42b485ff0b0e162c310839b087949463b7871ea49f0d0c926c3410069492e19f833b00690e6e1cd871ea46f48dc3bf52498b221882923c4ad095e00d2922c3b308de1142921c5e10c4149063b986fb8eaa1bea91fc157135148f63be86490e3e1de4327876b0c1e162c21e523b895217242ad84c4a47306ac0ec46b1a4521de2326c64d0d6148de3b2873ca46b0bb426a52338c0210f42c58612a463092c149522f8402092c14d522d8bfa183a310c5ff0c4148ae38e92298ef61daa357c7550d5d489e35787550f01489606b80d500520204098457783a215dc0ea46578ea6195a911c2cd05f509f602281f1034606fa139c2730b4a09f2910c6750ed21a5290fc3b308954876071819680cf040c08085b880c7019c0318093015502d62b980bb016a156404e820b0a8944362d585b7081d0fce1f983f90b71441e883910d062a4402883c3170626441a90dc1a3037948662e98276a42b016490a52179c1a0c1c7075215859e0be285dc1df03ca42ea909c33d0a8910263b486b48807102420185b8a4230c6c1ce520f80b20c7c046520d808202d234fc7690d3d482e0f8805703460752375c7670dd50e2e1c5808c830f0a6c0c386cf8d9e1dbc34752098c9e1dac30b52078bfa1b3436a864f0c961dac392843f0882162c28b8616a3c303040c251db853216642214d4d8bfe178c31447579a9a185c3b5864f0d9a1d5c14985230b35353628a85190b360a4c3ad87650da1346e1d9860908a20d0417d47338ef61b3237ac7331a36354437a8a2699df47f42424ccf8ef61caa1cdc6490ef90e561ca808507351bd62ff86f50c9e1de48ed46f58bfe1dac8f08d4f0dea18245a28d4d19de333c22d83ad089d33be37a8553015233bc8f2c381065e0d3a6a6c32d067a333c677855301520e041a743b987721142625c38109111cce5138c4b02b21ccc6504c4b9aa2289c3998ca118960a945a24c4b8bfe2d140ff8d4d0bae47d48f28c4aa3eb17fc36786d50c92192c3be87250c4214742204be98aa62fa2562c4a10b8e15348fa47338e660adc562427b849a09ea261c4a909854816304833d089d480e2ff8569066a18842c8843ca3df055c8f752018bfe055415281ff052d47fe0ad829aa3fb478c39547338e6635328fdc2e1006947de25482e5099547868f08b44a3e317142a882ad0c2147762ff86250c4e161c28986109a0b17fc0aa8d050c9e1dac30985870b1a189414a91d58efa35063b786ce9a0b17fc3668779052a164c3124be981520892399d1f11a9e1ccc2df8d410ab616ec3028d510bae17fc30e91dd0c491cce8ea8ca123e2353c3028d510bae17fc312873317d209342e68d050a620a72682d1f11a9e18146a885ff23ba1872399cd510bae17fc31287790c9e1d7c8f88d4f0e6617ec1458c4a8e671de432787330c0a106c20f8d050b960eac8ee861d07b6151c2ad82d31a822d1425091f5836212e28eec45923ee477468d51d5a3ea35442eb85ff0c4a1df432486cf23f6475414a51fb82aa289a8fcc381090947de3be86490e3e11642308ccf23de346a8facb45054a289a8f8cd510bae17fc8f8876b0c9e1de431251f18b7a35442ff91f0a3e717fc38e871f0c9e19243b5877d0c1e144c31051f18c1e15445a251ef866611028f6c5ff0c4a1df4324871f0666154c8f58595087947ae2ff856b03f6188c8f4c5270efa1dbc3a651e78b7a153c30851e584960a628f1c77b0ef147862a886150562289a8efc5cb0c3947760ab8a26a3b7312c2f186210ad233ba8ecc64b0f05475e22785b7053947561258c4a8777113c1dcc3b9077600d28e9c4590891142e19782ed06f51426284808b0a15) (q (ReplayFast.packedGroup 6 0xb941ed52d98cfe191a96bc5cf09854b562e484c2a5a7117417283ab085a173c1ed527b8aba49ea968c45708991da63b48440a59f153c91652cd8aba173c965c2e50985142e1c0850aa5930804964526d8a9e49b4915922ca5930aa430892c5a3de0a5a961c0f101a94a661fb8436a51b192c242526d8746497e199843c88ab115422446178bfa08041548616a4530cd421e522582ae48261998440a3ff194c355823e9a370ecc2244d05a58a121a5f7c41f0bed1dee100829a8edf07ec38d476982ae26f23b3c2cd05f902c601c80b08ecb17f492f41878c06061a3abc5fd0ead1d8e02992c28ebb0ccc5f740b5808202d21dcc6090771193e2f2864e8eab016468d4753855234123a8c60323fd142e2b2850a8e03128c380474f82e248223a4c04d2531134625184d08e8f17fc91447398c024a3239ac05524491cc62ff926c852f180c14b44b5894212d2087c03b021d06d601e81b4836700f40d942d9807e0b6216dc03f05b502be01c80ae815700e405540ad807202b2093c04d024d049602681248247013409141138076044a061c04b0185031e02580c6818b012c06240c9809603220e6c04f0399073e02781ce8397013c0e541158076045216ec03f05b9044601d811085e3014417842f380a20bca177c05105dd18962ff862489a7128c26946f78ede1bda394c77b0e71005e3a980168dcf1d4c37346a98ea61aa2350c7530d41198e3a986628d731d4c35c466d8ea619b2378c7530de119163ae86448ddf1d743a346e58eba1b92353c75d0d4d1a0e3ae86828cef1d7433b46dd8eba1bba361c6dd0d851c3e398870e8d231cc4348468d8e621a3238dc7550e9d0b2e3b282ca8e131d943b146bf8eca1afa374c7650e691b6e36d86e88de71b6c38d46e38db61c2236fc6db0de51aee39487488d571ca435d46a58e521aaa351c7290d45190e3b486428cb71da437146418ece190232cc7670d49149e3a8852685971b7c165406f8cb601ba329c65900dd1946329806e8c8f194403740178c8e005a322c645002d190e32180168daf1b5c36e87850c4149be2ff926e8527180c149429b8c060a6a14ac60305290a6630182988c2b17f430a51e78bfa479a220c601088110f6300843c887f180421f44438c02110a25bc4a1096d12e625084b8a57b016495e529780aa4a5a951c4ab25450e3e2ac838ea473015c91c457780ae15da8efc60523bd4976254925ca447016491152c78ad2490a922c6092489487e304921ea43707c490d41d180ae07420eac05703a9076602b81d885fb016417e430180b20c0217dc05905f50be602c82f885ff016417f41d780ae075a0dec04503791136304844c8897182422544518c121142224c6090891113e304844ea3a718248e940b9808202e2168c4ad05a10476021811c81a7014c06940d780a6035a274c4ab09d104c602a813082670154099413780aa04da09ac0550269035602980d4819f014c06740d180a6034205bc041016d02ee02080ba825f015409744c589521312264c4a90991139e25584e689cb12ac27244e38956138a270c4ab09c106ee02281ba838701140e141bf808a06fa0e0c04503810b9e02382e6853b182c14e51f18bfa47c2263c4a9098d132e25484ca8c3b181430e52bb80a64aea8ebc60923ad074e02b81d28c83190400b52c5832626f2961c0cf013e4b060508544876f14f4107820d0b720ed61da83b700694afe29e853b0146491a8ecd13922ae09fc82247018ac6134a314c5ff0ad20df431491d90e014aee07892baa57b0b3c17d52bb8142034295cc56b01823534913d227045d4ade197838106f94ad61d583e0a0e3058c0b78efe9f0b3e14817818320e14ace83b903303063e2a366c5fd0d994ac625185670bce4ac25abc5c304024aba3b6cb570ed94ac60e484d2a55f15ac311c5fd0c454ab62e185490c2317f430846ad8eaa1ab21c7c041008e0e3c1bb52ab82d2376a309c5fd0c2548a61d1843e8c47184491486228dff1d5437f52a9a4123c340b4906ea413058c0b78ef68d9b482436643f587ea16e2953c60304020a4a952c1b11c454a7694e806e816301bc94e80b0a54715bc271473d8086011c1f0841b09091c7638e877b0e56121237ec73d0eca1bf239bc7550e6d13462b184d08e0f067438387530d3119563ae865500dd4a861c39249a49201ba934c06f24d206ca3acc7350eca1dc2388c7110cff1d9c33f459b8ede1d642cd529183321c4e94886828ceb1c4c32fc7690ce9102632f8409047d4a7e57782a3162d4a769478652a5371a5c0cf529981f2049294bc14f025d4a5636386b68d831d94360475b8eca1d6c2cd47158eba1c52333c7670ccd4a4e38a92918eba1a5a947c7690cbd49d615382a3101149a634f8652a4cf10ac32bc06f0cae1c5a924c6550eba1c12495c927125602321f2c13d02960fb21eec3dd0b460f9291fc193091148d612a8253249548c636b86dd0e4d476e301926c999f1224667871c8e3f17a438f470d8eca1c328e9c3ad23a52fbe301815923b51de636e86d68e7f1d5439f460f8c0648c22a3cbef17e62bac9338bf50c1e2eb42a3876b0ef60a9c0ff92350c471de436685ff0c46164c1495235a4ce49a45fa51ef8e661daa2a3c6030a8e18541538aea97cb180c0ad844097471bdc5abc76f0e5929c625192348e9b17fc5d1471f8242) (ReplayFast.packedGroup 6 0x47daa0ec6610155506e072823b01564a3c35a54198c42147c1495417864a0b9aa0ac2ed258e1e0437f837aa82748a439287750c294dde37d86ad069a4ddc111541183fe0a4aa07c1ff12d9502ea058990a81b13ac966540b8b7a264ca04c639131d501e2b4898ca80b175c31053198b6e4fac98c829ca8070cf41a082e6a8031e0439b84b7035e09d29ffc5ab04e94ff61d58436a7f70aa430a53f98b8a0a8c30853f785ca0f8a9fac6f51a5d4fce95881c90e821b0c14253a7805e00a409593a6a7e303740bf8196a7df04cc9f6c107020a16e236fc6df0ce10dde07c811286df0ddc297836e86d70dac1ad8544a7d7094c106829c86bf12ec1af82e6a7d3135c17d53e789b20ff417e53e581c600e402680f90ca24f8e32f816f02214f8607d81630221199618f8664a7ab0b2416c469da7aa1a729efc087086d4f761b1839ea7b703cc1ce40138246004c0e552d1867a4b429ecc5290a6e0dca2e6c08b01060e721b2c5cd0c390d5e1ab83650a894f5e0f3803d009a04f494453d58cb207329e9c49b086d4f4607c8110a79f069c0df53cd84de0472138c1f5005e019c13893cb897e06fa351c1f103a1199626e82fa836701ac034806d03661a8c33d86652793043c00680aaa78701ac034800f00264f0a9e3c3ff02654f1626c850ca78702ac9c48110a783102c17c53bf8b060e729dec081086d4eee04c80ef01a14ee631091d5a3aa0a4a9dbc68302494ed60d081b5039e12c4266850ca767176c20f83eaa763174c20b83e08b27164c14953af81be037486a53ad81d603847bf53ab807600fc01e8fee9eab00ec01f8f54a7530c4c75c517ba1b245ec2419176a74f0ed420944d18bbe498491b84d08ecf0c643b353a58e121dfa9d1c1a103654e866dc82631c654e7e2e19262a73b011c0208370a72f49cc8fe8488a69f4d3c22c9396a573072495c539b85624e662a88614a72f12349cac62b0c7d4e4e358933ca72303bc05d538f8ad618829c6c38119794d3e0bd934ea71716f430953898cc619e29c3c33306a14e0e9449382a70b175c31253838e2e109a9c0c54f0c294dfe2c8851d08794df61218282a6f71e0c3ba92730c4a144c2c3922ca6f331d41c08c66a6ef06bc16984caa6eb175c9af53738ba616e29b8c4410e4a1e0c3988448a6df0cac288536d8362171c25b536b8ad649ca9b4c15b05314d9e0d88266963b153c58e4bb7976e0e045e15365873611029b1c54f26bd4d862de935fa45a4d763588624876f0edc14e535b8bde16e29acc5d109854d5e04c8034a6ab15449164b918ad62e42974c5c525d14d4e2f185dd1ab54d462b48d4ca69f12349a6c62b08f54d2e0a6812ea693093414e4b1d8aa22c729a3d23725614d162f784e2a687055c397c72f0c491dbe2b6876ea68348b42a88a50996b0cd41998cb4a6774cec916533f82ae110419a8c74a67b0abc2e28612a6771544598533981d64a2e9458196a66f1954335471f84961c7a99ac0c10ada4ada98ec5bd259d4c1609085e92509474e0a7813494ff29fc5f882a1195529fe15782a91755119e220833519e11126224846714fe474c22c852f23bd29fe618930508ce29fc4de815721714c16224862f18ae29fc2308c11137a0ccc0ab84410e4a1e0c998445587560f7a224cc550892314c2de863518ae175c2339305075a11546088c1f0a9e15a498142df85be0f6a224c46718764c7498283ad08914cc69378c1ea63b31549828a7f263a30ea997c081073d4c960aa8294a63b115c60889bd263a314c8f387750c9648fc1c08c1ea63f093413b530594fe30c462a8c530b7a4c7a224c449067a307c1ca8c1107024732832d06503023ed2682c65f0ca11da628b922c88cf341431d87691a0a314c2328c2908ce315c60f92c70efa4a042488c550b7a4c1499a4d05a64a34142e5863e9a0b4c943b48a7f08da18bc6148c3b18a6107c2dd8c550b9e3412992cc3b0ed229fc9928c53137a315c2eb8193183e15a4310932f0f054c96992860d14fe1da4998863ea66b4b3c9168c110a924b6c6215333849a16e2998c46d183e30a461d8c530b7a107c9468c112596341662185491a094cbe325848907024cb68eb8c10a6570c540f79249a4920e12994c7250f061892991c5d70b7a4c523b4ca7f18624c8c31a8c5718a6175c60f8569066a18843b4877ca6474c8c23d53278a92170c9165323a6464c963178c548ed349443b4532398a616f46188a7f263f4c7c60f5321813e035a98fc335137a055c22087250eea184c98ec2b115fd4c6e1069319841e105a98bc09b2419115619e8454a62b47cc21e85170a3a4c0a989c6b10c414c4620f8486a61f1cb4395930da502478c985d22d0a261882984d1e3087a147431053078e4a10fa982c5bb0ad2173c6298c430bae1524981c6210efa4c06940922ca5ef0cf42ae82e525b6123c1b6525da4ba4bdc0e852ff883617da97ec3ad07b54bee3588610a5f3069c0dd52f78346131297ac2cd05f14b2e22b83ad25b64b2c172832b086e05441f1528da59e0e049468774a5e705f41f652f18c2247bc14a4d05a45a1dd43258d04a5df0eac1ed52ed83e60742975d25108794ba61578610a5cf0b6436d806ea5ab156c96a52e5a5021d82971c32f0c2d4b2e2ae92caa5c312a417283e125bf019c08e46ab8ca61aac11e52dd8aa2184296dc3ad08ae))) (q (q (ReplayFast.packedGroup 6 0x9c407b80230036053c04680d9043e5244182916307fe538a0b0cff702c2087e0a1915682c33cac0b0821381c6434a0b0cf2b293e03dc7fb81110cf2198c33986890cfe4f140949115007609c401780311c9639347279491060653641a394b729520c3c184916122c60b9c25d94c927da411484594eb012644e405581a1043e084c00b8331069a4ddc37c86d305960e941d381270c1e0582a5bcff7293e4f1407b82712922459ca678031060a0c34a5b9162a9b303dc08886790cc602b4049908aa993136417d549fa93e3fdaa62c1632115527ea6f908a825304a486953c5805e532225fc051292104a67fb84bf208a422c0b18141278a09c407b8023003600bca7e949f22ca0ca404681292992524407180dd298a3caaa64c051009e458ca759138a93f53f49e284bf208a422c7fb80eb293e459c0a7832b2991527e0758163028209c407b802909065244a4f804b29b153f67fb84bf208a422c0b18141278a09c407b8031010a0364a48805122c64f048b554c99fee12fc822908b02c605049e2827101ee5324a48843700a20ffc8b154ef87f645aa9e2c4bf208a00c47268e4f060653bc8b193c522c20c3c8b383ff05f152de8b294b722d553ee18f94b5806252d48b544bf897e53de01781ba897f53dc25f825104ed53de08f802f037e0944a7b53b18052008c00d802f27614f1618f80290046006c01784c1082e06fc12885d3278a16e2a7cc0e722c953660bd94d8a9b7047c01791d921a6074406e94daa9df0c14a779160a9e70d8c8b454ef805e1304a7a81be84e3455c0f7916d03ce44540f0913903b600bc7268e4f29e653bc13854f784ee168c08454f3a9e653d61289218a9e700bc7fb915703ce44540f0913903b606fc0ea915703ce44540f7916d0982458425881e1227201b426e916305920b6c84586db0cfa4f8486954f189821432a77c4db03a953b61b391688ddb0bcc37682daa9d713740ea54e987ce0be2a73c48322ca0c6c17c47138e260672a72c31f05f9538ea648436a9c30d9c05b5469a8d2065aa6fc16321a553760879221a442065aa6dc2351f3153660688f98a9af05fc84554d586c20e5aa69c09301594a4609d817d25220492a68c3ad089d533e8b494cd878e4582a65c31d05f15326248916aa98f05ec0c094c5a7763e62907c1f5241d530e07f8132a9830eb422548019006200404654bf8036008c04654bd834e095aa5dc01900420232a5cc04d02fa4a2aa5bc327296b0fdc17c52e780a20b2497353e182824f82a59c09b013a1512a58c03b033e1a5434b865f0caa001c088471988561c6414754af89820b9aa56c1f1286952ae1bc80c4a92300eca4854a9807605141899490a94f03bc90646ed8cb61bb2a52c3e90249089e07d8261021d02be10b80ae8443088428c8226a9470c7c26e92bca5274a4c21246538ca61b2e365828ca87303a4a1c54a1873a0e5c2ac8374a93f06649108110a5eb0c6497a549d807e0c3c9444ed5812e030a3a7c74f1daa059c76d548da91a05cc0b38d649cff37ac0b38e7e9bd737b42418deaa9373a540b38df4a9334f7470f8e6504c63692a4bc0dd1b29525612f8143021d520ea418ea3061a3ae2a49c149028236caa48d289291f19e4088548d9bca05946b8548ba51217d4364828ea913118417353dda7ba36a412e8da2a7bb097c1308e229d0b12649ee4e7f9cfe120c7425487895612a431c8508a90b0d8c05b5483862a0c4474c5269834249a2a40d48102e2059c6cf54819b52058c6f246d98cee1b62a3fc0e301d635daa3ed46714314f2632a86510cc2197c9e44d639ac635c40b78da89ac705c46b1547b804201c405b54799d72120c76054778b6616841f054758132034a6b1c1731ac551cea398e6103be391aa39c1ed03c638d23d1c31d0f453af670b8eb59d6a120c75e4db19b66120c6d854719c16058c6f4546f9c1e058c6f5546d824a1c442124a27944e28ba941c14d250551ae33380c2a8d31a4c33f8122a8cf12a42558a1509da284aa32ce710bea3aea694cd2f09da34a2a31c029016d51862598e0aa8bf04ec0924dcf80a201346e7545d81d247faa2dc029023951662d385b3095612b417d8414944f12a42558a2709da287aa2bceb309063aeaa2ac5250885514e25484af03ea06faa28c159289f0e8c21f46bb8d76194a3d1c4ab095a0fdc17e479f8f3e1e8c046544d86ba512e19082e6a89301bc36d82dca88f0c840798361073d51166bd81651bdd4f7607993dca8731954a1c544381e60e5aa20c5c70966099a755ce011bee09846d04dd79d563af41f48dd6a87f0cd4220543d8b921872206c31f0819195e32b8424a87706ac12b53c7829e4f1a941c0ff023910360f99282880f101c20685b8a8731a5c0ce543781fe05340995435834606ea9d9c3a3276550be27492ed09c1502e26581f5098544b679f912d042e45aaa04c77d25024b3a926c5b72499501e2a1820d041e0ee24c8c991285e2654a048993281650d42eb877d280d50d6940935512d950ce25585ef26e5501ea038620a8630f841b383dea6e70eac9b953158bc20e8c98a52fba5f61882327c4a30c9d50be319898ea85b48b49159228a85748b4a14d2e50bed1ca6394876aa84f0204097524d88a20d0c926529b8caa4a6aa12c46123bd508e22c91dea8431dfc38485f6a83f0cf492251f78b9e) (ReplayFast.packedGroup 6 0x13262e784c885ff0c6c17f43d9864a53c21e2c3c507b216e28b6c18b25854586026813f0ca91c460dd9359037901968eb845d08f50186001806100ca109c3888124a27313040df4fb583de393e0a586549a37052c2fa842a8df3002c16c41b3a78606ca373c26102291b4e0bf8ed48d4703c406946a18b9e006a16ec0f305b91a4612780348ceb00cc0de41a383461a8a25ec0f1072d12ee3059332869b0cbc1a6442986360bea206c08527790f362ad943c874b14c430e4271889a113c1d9847c843f0a9c4e642138ee61cdc25c4185830a1a443c1419b8b7a4bea094cfb523920de48e0410388de346a080c13927a1008e94487170851006e2aa84c4802b005400d916300464114205916a802b00c400a808b0976006e0119045002a021c0458e4d1c9e006c184830522ce45841e694e308024fb200dc015010600a400d8f9901a2008c822818b22d5006e011904501fe3fdc84594df004641148458051020203fc7fb803b002a09c486994d701ba4a2432a86990cc219ac00d81988203008c82280ff1fee0054043808b028a459ca7794e28047008c00a808b07ce021c08094e322cd040601183e7002a022c01883e90975032604880c88047008c86940d98aba47da064c0db0159008e845813b009a03dc0be945f0d0a19fc34980230192459406c80e31e5604ec0cd8481002a020c04594f3072d03660649165009a04ec07b817d28be1a1401186810cbe0054045827100624a4424080d922c200fc94483050622458c8b682fb0a06173206cd16907aa4f847fb40c9809a04ec07b817d28be1a14011827101d64a44241916722d2533401f830d2511008e00a808304e200a4018816302ca3fdc79591690202040c10f80b722c20d8c01f916501d60364944401b8902025c041808b05d645941cb8347015a53cc7954015802a006c06491668037008c869801b1f32037400a80ff208a04ec845817d009a09c407b80310426458c8b483d522c2527434281288427434c00d8f9901ba005407f90450276422c0be804d04e203dca528685293a1032011d0d300363e6406e821322ca005407f90450276422c0be804d04e203dc18d83270642458c8b39161294a5274342401b84264594078801b1e5653cc9c8401b802a084c8b2801b22ce0e948b080ff208a434c09d908b02fa013413880f70062038c0b284bd033252743428125294a0f9ca7391628037008c00d8151064e023225ec3a522c200fc00a80ff208a434c09d804d04e21a5c34c8655293a0c0c8b38151297d084e109803f081b45841d2c01507aa45a2109c031002a040408180d921a603ac07f90450276422c0be804d04e203dc32392890cfe1a6409283e70426458c17c831d22ce120c0ce4213802a03fc82290d3211605f433382710062040408180d904263cac075916b05d63e64198c18f27750bae04b94aa81b30c0c18a830722da03648b1421382ca00e40758107827652e206cce4d1c9e0c34189916122ce0f349f385b881930f2c8b440158426422c00a916d01b2459c18b80c91fee09c48698163020e459424194b082c3014494d41079fee058484590d302c6084c00a916d01b2459c18b80c904e203dc08383212922008c00d803100a2012c8b18f9901e20be4095808c820f084c0b08107002a45b406c9167062e03247fb827101ee008c00d80312922014402591631f320f8418d80f10b3a02349e093a705f1084e0b082131e5645ac1758f9901ba434a175c18b2775058600a916d01b2459c18b80c91fee09c407b8031208a0134a4f949105d60f9c1f4916305f20c6c0b0916485d70c5c17585f522ad0bae0888675084d0b761b080b6843f53848b4416181d6434a094d4e90249036606c9163063a52d206cd0d3019200548b68ff704e203dc0148051061604a48b2832705ba0584822814f01b252fa0b0c0291fee434c094916505ba032407b802f043e0584a6d81230d02455c32f810f04b209840dd911482c3434c0949165043e00a47fb82dd02c1087e0bd821e85bb05bc7959169059703cca42421f8052535c7cc80f101a105860288271002a45b418580c91fee00ec94590d282530144138801522da0c2c0648ff70076434c07592890cf24f8484540d981b25242064c21f1fed00567fb821f02c24f14a4f8129222a3fdc01d827101ee008c00d801522ce0cac86980c9011a538c06c80ef01e60f9c7cc916529ae0b2c3a4904507fe422c8b18097060e4cdca5542cb8d02197c08840c9a1a60cac9e2803b04e203dc017814f208a455c130810f0ce619e4333867f0cb21a84a7d916305960b74a6d81d1251208a411a8f9929ae0324175874885bb03dc08786730cfe434ca638122859744e48ec93b4802b05849e2949f1fee09c407b81110ce619e432c86e705960cc41a394ed22c20c3ca4e93d505ba0b648b184b1002a0c7c206850d227213340e6822921a60374a3a8f9886633fdca4f93c502c2518c165c27101ee036407994a922c905867fb949f278a3cac0b082cb22ce05141d280f704e200c4198821329220c2425dc2f922c50e9613880f706060ca4a7c949086633caca4f8ff702c20b2c8b385a50b460cc4a5f812b02110cc607b8145022219e49e2827100620364a54949d22ca458425e851107260b9a165c3cd22c20b2c822813904e253ec8699163060a4f92165c32b278a)) (q (ReplayFast.packedGroup 6 0x15a44f945158bba16f434e957f05521cbc4bd851526c625d228ac5bd0bba0cf422b85148e5f55fc34e82a90b7a1774397936302b64d7c4ba895b23b615243c0898312fe1cfc96684eb09fa260495882bb12d954262b7950893bf153c2a489de8a2b092c28a526b99d61204ab8926a8a2b14541d0844ea61b1d84986875ea5ff173c96682e509d64bfc1ed546d827e51b2675d58119d61a74154957f130510ce1ef83e308660b9aac0cceb0c7a1a74154957f12f9554e96789dc99d733acaa9557b8942152cabd55538bba55c4aa9877d1a8228c4a9c8b4c99d755c4675863d16714bde97b92d099d755c431e8a1b054a33aaabfc2a70d3955f629b8374aaf7180c2b582010e354fce2e093f2aae318e42af85dd2ae255ec4f089832ada27baabdd57b2ae355d431c8a0b2ae22cc2abdc5dd2af3092c8e4c15923ea4722abbc56919c555d61d684592ae7477c297844eaae30a94aae556f86460f8aab6c5692a4a5434ab68780aa1b5434a9251c98536147c29291c8aadb1654a97556b84960a6c91781ff15b155a616983e2aacf0cd48ec4ae9aace2ba41508982aacf0a7c15289a6aabf0e04aaf91e4aacb0c5c32a4ceb83fe33ac99955638ef21e1436a87250746188428e84428d3b177434e4d059a0a044a34ec5bd2aa106860d0869d0369558623494c0aabf0594244555daaba4f42a5cc159297155763bc878523b514860ac8520aaa718842b48cf296ff15ac5bf55518496144c30895512aa53cc679890df02ca42525bfc56916fd556e2b784e4aab32ccca9c8a0eaaaf064415d9358a82354e4a0889aa85c30ed492582e10069555608f85ef08254df6145937caaa7144c97d55518ed6147c399860eaa9f11bc304924f26b54bc60aa92f0a6b712ac9ad4ab182b22ac2aa6c56f0bde13f4270554b8b6a552629e829caa8f1df4aa2d281264d550e28992fb0a3e4c0aaa0c24b053554fe0828136a6071b34149459b854e518a28ac59b0a2a146c981553d8d7e099a9cec559273954ee023804106e94d6e1d9935aaa730a949e8553783fe4ccaa9ad3ed026d1b5e36b829a99d715a46755301a6021d82a99c2ad25f54ae60fd92b88e9708043a555318c662872a2ad455053554be30181ff297d040e19e845b020552fe19794bea61707cc0eb459b8bfa166c3ad877d0ee24c2a1cdc7470736490a9dcc56b04024ee2a96c6390c5e34e2a95c75b0e4210f23a5c56d065e1d2aa74c33529d154a62b5819aaa4f155426154a98ad215440cd42e1a9520b8416855258ad21882a70c4a329c113562b184d4a55f0a9c0ff8551255d489e9138620a58b4b1430955238552184aa90c5a10952486c13a551f81720274227551d8bda16e2a8dc46d243d5466237921ea8c707fca315517876611b4228551582c64002098c14d02614a462b19290876f17bc1db551389fa1312a88d3290e8d543e50d9327142554361cd9228aa1715cc93e550989fa16129cec07f008e010403c94a12739541e31581909ddb05d47765505a95250baa81c5c90ab6132aa80c047008a132aa7fc343017153f619e8372a9f7128c2b283350e35101e02c83b5080e0422a7cd4b3017153ce92794f18a7616e2927c24f249d53be34885b8a9db056c0aa8a10a9d705a478a52e38a9e15b497154e98ada1c6a354c05700b213a20e5c1cb0d521a12116c17f087a149411654e78aba131aa71c3b30b7153862b2874aa9bf00cc17094a4a9b7110c29282968a43110c290875aa9b3056455b54d7823e1062a67c5750bd6138aa66c15502b6283a909c5592425531e2f792a286a30cbc1a854bf8aa61c6a8fbd05703023eb2827d0e723ee413aa03c16b20d94936a03924d053947ee2e891fa86d335646a284ed1a9d0d661ac83690a8952e61998442a96f52cc05b54b58bba270aa58c5290a6e0db21d2c3a5053947ee2ae84c323f61312a57cf2b21a552ae835816d1e113cae7958165211552a602c82f70069443688692970831529ea05850f098547ee0dc91faa94b132ca0581ba8a4f0ccc293871b0ef21c8c3ae52eba4860e8c975877ca7ff16749ff548581ae027c14e413181fe04c2a3ac135029a09daa35c5490b8612da927c5b704a2493c228438b87220e2aa31c61123de183aa1ec1570c91509627692b0a82b0c7c17c41858ad603040c286209e3b02a41558f1ca823091414f9410a7e70a2c2ee85f8a7e30504a58471982961c621dbc60b076d4b862e792e0a52317fc94846cb83ce1b2a9f1c14127c54b9e18292e6a667178c9994fb5862e3ed20cdc5d703354f9609d93e4a7d3051c9f8534b81fe4d2a9f3c56928294f562f393f2a5ef117497b52cb8b9e4b2a9e8c24b2821346e18b8d1a8dcf050c37342278286089a175c0e105d502be07280aea7970384a554377827e0dda099c14f02650f660fa83d8a27307d489c435f86520d7a9e2c1f527954ec608c93b0a7870c94a5753c183e653aa9d1c1dd27454ef618f93e88c9f159432753b586364f029d7c0e1275d4eb607693aca5b7173c96d47018bbe1c023a4c1390e9148be301922ea74f037c11e946b0d654dde04c94a6a6b303bca3a455f8abe509299bc31b2579488e18c9222a437011490d53338dae183a948c4a323d249828fbc1811f491a461288690a3b3056422051c988820e6c31045138a2614649dc4133880204ca8e0c0f30175) (ReplayFast.packedGroup 6 0x1b543ba81590c22163414c46bb8b1a1842167c4e909c60b3ca0a44cd85c6173c0dd94a5099214bc2aa850f063e0b4205fc0bf057234f205fcb37056a2e3461e80bf1a620adc55d92b919d102fe15a9351017e2f7c126829d0a7213343ad86bb09c91d6e2e981a304e91aee12685d327d609d427dc1f50379133615b8abb187a02fc5ef824d120a24242e983b71a060484538877f0e1a178c30f82e907e20e8c689847d249902fe538877d25021e0439b877f166e4d44695854d094230f42f185ff0486171c9b6875b09d602fc26685ab0bde0a7468185310746344ca118d3b25d22862266d2a31a6902fe9a88d2b0b8e2cdc2a682b5171a29c43c08737036212e49b68311187a090c3bf86c1056e2aec26685e327d6241c48181c503a2489c142828103b602fc27d813d0d754d464848905056e4d445ef85d3049a0edca3a8d35049a0a7410785390a62241448485d327d60ad427e84c50986068c95184e50b520b3401a8109823204229a8ca710efa4a0459b8d350c7247c469d5227987a178c15a8b8d0ad62cdc0fd81c5244d29c69a88c3c8acb159453855af8c6634d29a8d35119d14e7e2a4939eab5b178c61e54e38c12538aad4d5a90c2156ae2e98045008609e2ad4d1ef0531017e33b864500be043aad3c2a926054da60ad936923c3166421f477ba3de4ab2347c15b066a478434792511a82110c2cc877aab4b06bca3552f185524bc25f7c5db17dd568e2b7942eab430c7c17d558d894256323a5c6030e9555c60d28210896b1524ab884b4ab3f150c1b653118c66319a641c193262130b6641843b1859305e21d8c16989f313c37b559da3c64992acdc5692a8e1882accc22501ca088a383c7070711565e6468c33887630ca627c43b189d4c2693b9308ab2b31e421d8c20aaef1dac8f195770c41564e655959188763152ac7c43b182556362a6876eab1715a42b58b66aaa30a9458154dd88762702a6bc43b150549a615a8990994f2a4c15a8a668c9305643244ca58d6249ca651c2a72aa132461548a188b2749cc312851f0b25322610094e898e70a1417494d6830f04840c34c658ee64c9a5b7c0fb161f0504a6e4a8d8bc655424e8c57324251cb62b985848def1bdc6328b0f23ae322237bcc732b1a32441c089d116de2a3491f86f70e592c3e5b78a8d161e329c65185d72b1632942de91f32b1d2c3e6518b6f151a27440ab95910e4a1dd45879268ab23110419a8c72ab1f50f44e8476d8eda48b2650c3350ad24baa5b7cb6f2b1632925b7cca31942329c5b785d70c421df49408b0f8b7a48b42a88b0e994318cc650558d8c7a3282ac5c63919411bde37b8627161d49a63178ca496df32849348b6f0ad618cc6535269858a329c2b48c7283bb077493440138d061a9c00955898122030a682c14501f634129cec33d27394b2e96884a925960fcc96d5587a4e202e2ac2c02901020472ac1c41f251954f68f882ad036254f43b855818a4a0d3aabfc3a3245151aea3595718eb24c9aab0c4532ac154860ac9208834307740d0550b8b6a5482a6fc60b2a154fa62ae94dea427182490952f782ce4fa2965d2f7259554262aa9508a5ef173c97b539d871e4e729adc60926b513562ef84d4a6db15349b654018b7e5002ab6c0830a2155ae27e92ccaabf13b46a346cd8d9a25b2a07c327072d48be100940e8d9f064c0aa922f0d9e4782291c7210e4e1d6c3bc85230531166e2a8859aaab30a7c5aa552383520762a80c633134d51563198a1ea82315bc2c253638ab654025d1cba309094c963198a30a4d718cc3178a30953f295c5538627153d131e27e84c6a4bb02041cb51c981720d0c9224d1987020d32675c2a92a46264e8f7869c92db092c9924751887628ca394d3270e525092397c1c505091a7612592a68ba30b3417345159a824944a2a443ba3b6174428a95710bba092c30187810efe1df46a095592392261c0ff829b0e5e346425085bf0a9a1d6c21d869d0e351cbe3a895710efa350428a85d12ab2177412591c9130e1cbc96684eb0f021cfc4b692b1145613f4abf475184961774ab885150ba21df46a095592392261c0ff8751057625a2397c9e32ada27ca2e8c5152ae21774935872f24d6145467595710bba180c3c0877d0f06350432585d10942264c0ff953913e656048eb89e2932755ac12591d72abd17468eb85152ae249ac3be8d412ad6092c2ee87830c961e0467586032abe07fca9c9411144617444c9856b13c61bfc4f993632b020e04197855509460dec51582e909fa4974aad555f930e2c8456c93b902ce312c593526ba3b6557c19e860304961dfc93584a10bba16fc3ad83a12b09557e125851519d655c4aaf8603049649ac250877d1a821e0437d851519d655c414d860f2b0654e44f1958113e5560e4c38b2102da152cac1526b875a49ac19e958588ae113a935c51519d655c4125926b2abf14640ff89871642557c593526ba4d655c43be8d410a2a1e0437d824b0c060a6cac295392822288c4f1958709fa28ac2518563297e27caac3c5152ae2278c2a985550ba215cc261858505a60dfc1a689f2ab0b261c0aa82bb14a9560e8f28b26ab0315a4a5f555f8f021bec8f283810f06192c3be8d412abe12240b982949a3334648e48a22aaff347c8e48a30a6c7187c5bfc4810c7d25b64c991c9170d1cbe5bf86208d3b)))) (q (q (q (ReplayFast.packedGroup 6 0x12bc13f8dc9127a2494043814d037e4f7249ec2591cca12a425584af095a03fc9ee9453037e24a674a808b099e0bec73d4925825e05ec0c48de51c0e363c06e8ed50cce1a4c0cb811d2901159e02a80570acd193632684f10e821dec15a8adb13220aac5ac477ba53e32ccaac8bf68e8312a425584af0c72070428494ef2401193627885a10b6a09d425484af09f619343bd82a9054a2b6c5aa82bb0c76295c59d8e270e811dee3bd8adb05622e7c31c8b988ef716842da8275095212bc27d82b505762c5c54a93530c7218ec64c94ef0e83064c70d464d8c9a276415a89948c9b193439dca390e5318e4519464d854e262227ac4ab09ea355c2788b930b6a16843268e6505761ca413b950b2696159a394c4ab169212a46a184af03824a945f6464d89560ad4a7f86f689eb13c42558b9309522d2415a86390dee1424a778e95054a28b2278c4f1095213d4326954b193e32cc3948cb08c9b13c4255853d0b6a0a7437b45679b9209fc71d44f5895612bc11481d9095218e4a7785091c8e07246a844f1895613c427a86391aa113c6278820104960a4425584af045207642b381c927aa4ac47238e370e761d041638d410c9a38d46fc8e3b02f60a6c11780e901fa4bdc04b86930cce19fc062945f05da34d471f44f5849612ac2548d431aae13d43bd92a689eb12aca7f44f1895612bc11481d9095253bc31c94f11c6e07bc71a8df91c7603a40a384f509e225446a489551abe13bca8b44f189da13c449289292a2e352a27ac4a9095624e449e8d431aaa355c27a9517854e47faa78c201049608a425484ab039253c46a18d570b7e1524ad38d06a9ff0a9c5a454f3a6a62622a78cd5518b607245ce54ef895212ac14b955f1aa14ea69d48317062a3ac29d4d3a91d81518618583091d81513625484ad2899084e2a485c304264c9aa10c4ab095a0bea69ecd3d1c3550669a98b5513120aa458b5353a6a632cc15889d8a6a70a9c1528a389b3f4aac0b781651b3d389e25484ab1c4e2d0a9a8cdfd042a381a94fd29f055a0a9c5d85323a8620b9a974cd671bfa085c6fb4d859b7636140c08dda9acb37746ef82171ac94afe6fb8e0104ba381a955d2ab1b41496e195860ea40348047305227810a020c3074e2f9cba38bc10b8d7aa41f079c0f58e1ca40316842da82751ce638cc74a825d042a2bba8eac36105cd471625584ad07fe0bf2886c2ad2549389e5a984ed1691356e20d83e09ab311741734d3da8c237da077c0ef011934ee12282a304cd074e0f981d29a6b12ac25695a09a6303fc95f4d2b9c5e12cc74e4d1d86460f7a689ce271d5e12cc74b4d07946e28942768a2c9a07038c0a0816f032d33c63eb82ab10b91bf615682b10f3d142e28586fd0c9d33461d19322995347347db837923892b262f683b31591324603b8073086d31ce2eb942118a715a4a024bdf866a4baa5cac18121fe0de48814b7f86f23daa5a5c045241d2b2602a8059083129c62d5910c945f114ca604941a5a2319a26ac5df039249943c0877f0e7e1b0463984d4839f09fc0e747278a8614c4a9d42978e4e34745ca8103820632a414b8a71056e2b249a78941145d29c65a58b7f14e202a45174b7f868e1c9c68e94ff187929c65bf8ac914e228ba5bfc103056e32a2538c29703263c5a4a0c193052e0d1c2408cf1072a0e04881410396fe1c9c68e8459020633445178bdf0e4e347414b848119e20e541c091cd08de2b240c99102820728bc5bf87271a3a2f7c4a08d5b02062b24538877d1a8248045a54b7f92822dfa5efcbdf0e4e34743c086fb169628bc5ca82970c4e33c25efc9411ab6341c9638cf096ff2dfc14b494197be0afc4a041878496061a5efc62b0e4e347414b848119e2314c19e8bde98a71c9c68e8c3d875a11425efccd1072a0e048594b95a3ae33424a0cc3d15911c9e393862f1ab225043928775145e340c5ef49418e4e250415c8ca8928328bcab38cf08e4f28bc6ad8727195225043248d59145e1c9c6548159192125063938ca91ab61c943c191db18a51c9e3938d591ab60ad45ca8c5316964d4c8f689408e4f28bc3938d0385622d2a648c441066625062af8cd0927f1804a09859529d11c9e6ad8a710d622f7a14bc0bf052e28ba233c2a703fe15ac2c34297928224fc68e8c91195205641548c911952119c39387250ef21dd414b82950a321aea233c93f08ce347264ac9030e4a5482648c2b51922250462985e3127e347464a858b2a1a33c264acb95192a314a674c5510562184264ad2650efa4a049aa8b4a927f114c49f4c918c6a356a49fc93f128318ec6ac493f8c6a356ca608469159224fc6548753145d24fe4a0893f077530f60aa8a2e97bf18542a88b4a94e31cc462945158746558c28a829b0efa147c3104701a4c248dc38040bf9a6a02fc53845e5848a171498145658bca159205fd5af017d2e362e986090a760d0ca774b378c1253c42284abb8ba618241d9846d0bda53cca8b4a718c7234ea50cc4a10a92496c95649098ed618523abc5950b12163c2cb87568c1f12ac254850c817f02fc2a88b36817f02fc64a8c910c1d188eace876a8c1f02fc64a86230a3e30f430787790eee1852311cd3d12121dac8f195ad0c41161e31185870b1a47522c3c6210b0e188a484ca19017e4fec64a4907854e4f42482c5e32831240e153855103fe) (ReplayFast.packedGroup 6 0x10ec4e441dd81fa51b2063c10f11ea043c0638d8712521d04192860f1c0237f40f58e0f01da36840a1803b095a12a419282e700a6011c29d852b095e07cc0fa8df91bee3aac02781dd1c220f1c1b98099006a03dc08986790cf64a24365921704fe47146de41dd809e37f40768da10076106c189845b13d607723a0ce131c36380447a83c71c2217d4299852b0e8127b61b3939093d712a425784fb25d1265625484ad064a356249ec93d017d123e18c8d58818f043c4ca848f018d26360ef82190456506a4a8c9a9132e10ec4cc46b98f521f4c21d87a48cef15341538b56891f12ac91180470b4e16cc25484ad1c1a0de47078e170642513448582e71ace0d1c01c80db0192198433b8715091e0f3c70883090d7236f420a83e922c204fc4fd81db084e13cc3078e1a8d7302f45ac448f8b6616846d083df0202123c4a88dbc818f2654063810f0956488c254810f0d720c94255850d017a14cc29e81f31ca638fc11c822b13191ae635c8eaf095212ac352c9ed13d613b44f8466fa4463a92063c995021e3204063465d8d4a19ba0e9c3091c9d031e25484ad1c1e0c8448582e71ace0d1c01c809101b602b4330865d0cce031c1148d1d03a637e41158dfc9a3b012c70d830b1a3a38441e78da11c02050c0f786549a3b012c7da8e00990326541bf810f1c2612a425689eb190213ac1929489096a27ca640c5330a5616144f74bb1854e18425a4c5b3095212b42d08d1d05cd288610a93a2932b043c4ca8e13095212b41b382e7010a02ea4cacd671b3e24a61ea8e12921712a4256832123a912d62e184b491eb513470946b98632508222dc5b3095212b42d083252645089e3198188821f3a74113810e85fb016420a421381fa0492093c05326ad043e08780bf1c161ae45a4818905fa12ac51492610efa4a045d88e991d3a12a45109327146a116c8e089851cee049c6ba410f821e36b47058c811d2e01444ca817b0d7234a474d83091d3a11647348929029212a472881eb287200f4485821311e924a62418e99125239a2694c53b0b660f2c2274995932a32067058e9f0a6614aca1087a3063e0c6c74d8ea31d32120c2c2893c97db05441938436932b2d2474f810f1b5a11f44ca934b1b9926560878dad0b4e16cc08f899508292ec60878dad0906265474d4b938dee32041768c76969318ac74f46b997260a5c35c84a909562d24319850896933a8c5a48bb0972718cc35c493d895212ac69446b9927a12ac25485091d461ae4513493d8c723a7474f810f1b5a0f2c2318e9b127a3a645c98bed1cd134c607f924697db043c6d68e9d07963a6c74f8463127a3a6418983470296394407683890e0a1c5421283e708e92f9e906837097633a6c2fa8e68974b18e42314b938906382a49ec043095612b41c6836308ea0bec49e945916b301546984b49821e36b44cac3cb1d3924f62d385b308f611d40c58414925312a425585f51d4621962c185088f4318cc14b46b99c160bf617e8de88ce70d8c8e042fd82ce39da13bc639141d049e10c8e50821f049ca38810e844f123474f4127925239a2087c2771cd2050c1138dcd01f20bf40878865024d0bf673484a9095e096449e412781f2013474c8e69028600ec25584ad0ce619e433f92890606520c1838e9705fa0f9c093827f047638f2113c6b90cf239a40a184a9095e089c7128de901f6043c12c81c0844f1ae433c8e69044e37a235cc27710ca1ae23a0c585052d1ae601d82771d321ae473481432512013c71e8e6909521d0413e8e2504c21e823a0c10b0b6a12ac2d0920b04f11ae61818313060e1d0474d42778d72042c2da85a104ed25460a783fb086d1ae66f480fb1cd224a40a18951021e19e432f86b90d2a382c72880e9032e05f40bf8e9f1b9a36448b682290479255604980e50155254673484a9095e24f613081c11c4924a60f58e50924b12a425781bc90cb3a640768e5090c3013c0f186508e83471474b464d81ba03a46c5461d89da0a5a27acd8509ea05f40bf8d828acf12a4255863d0a11062625481891892187462e84ab18a2316c276864d095231242da85a10acd193625495a5189118760c485b5095214ac25584af0b4218e431d8b0529de142462092010c3a1d0474a8e611c3606f413b821901160f2c6c08e8528f1159e13a8b05221a2e92143c2871c6913d66de81831b0d13c62a48d4689df53b4a6c896a851307fc981428784fe371211dc4ab095e07cc0ea418989e213d432681890e8216d425484ab095e12b42d082752a1613ec0de89291c750626aa58e650ace169c29985b30a7a16d425585a10512372411d95ab04ea09dc905934b01fe05ec0c4818d248e379459b8e071b1e023c0a380dd0472030c5bb8b890cce0564349819684770a1c5ac82bb1c9a08ec06f80e51b1e4eec6b8423b9cca0a1c1448dc91c9a07ac5fb84a917ce15242e18bb109de1adca31823a89df39945ac8e4d03d60aec9a58da90286219443084a90cee13bc32a8e950606183c089808701ee2492277c86117ce13bc32a4289850e39942da84a9095612bc2d0804d04fe04f471d81d503b208d490581db03e6363c72682751d2a037c4308be709de1aaa143ce65095612bc12c8287051224f471d81d503b208d490580871b1e3934a4c89511b92379404b8183274d254607f8924927b399414482590952)) (q (ReplayFast.packedGroup 6 0x2641658e5c815b043c06380ad064a2d62056c10f015a0f1c06383cf16920d1c0668387021e02b406680c7121602c421593e10cf2116c33483c7064647147548051029e01540a0803b008e3acc1838d1d251236640ed80ee8163043c48580c7019a050401d80ad078e02c433c8eb31cba37540268ec30f463aa4183928903d639c2058c0cd021e02b41e38dd50162040222dc0cd018e197c9f0842b821e02b41e38dee87b307bc0f68e48870f35ec0718def27c24e2408a4325921602b41e38741018d033608780ad079e0f1c6da40b1821e02b41e380c702e23a2a056c387018e043c058944d095212b4066832505ce0d9ca3f834707aa52244ca84eb09560f647588db31af239bc7208e5b007605bc0f5804f085602b418392231d4d10ae50984b514350f6608780b1019a0c9406384a9095a0b9c1b383d51ac6043c058944d019a265427580c7095210ac25a8a1307b2116a215c4ad0952043c05880cd064a52244ca944d018e286c215845b8906395a1ecc0c7021e02c4a2684a9095a033419282e706ce51fc1a3899509561f1450987c307b110ae063810f0162513425484ad019a0c94173836728fe0d1ca44899509561f643ea8a1b07b3120c7368d7703d602b4184866e870f08ec06640ad821e02c4a2680c707aa524c6d8865102de4a3c056800d2921058633886e3070d04560b294d2819b043c058944d2752031c25484ad13d6058408a80cd1d72360407583d506ce36e4173803b06323abc02886510cbe4f846fa40cd821e02c40b08115018e27aca2693a9095212b41ea80cd1cda35b46d280eb06ce00ec17383191cd60144328865f27c23782066c10f016251341ea80cd02c2045406389eb27520f64025845b0856120c6bb89ed1b290f66058810f07aa5134063848f1d6236cc07583d90ca237ac32f93e0891f02c408783d5289a031c2fa848f090636c46bb8367272251bc6f588f5097f03eca48448f8162043c1ea944d018e0f6405f80eb11ea11749c88d76819b14cc254852b095600ec6d985f50b0a033222dc10f0162058408a84a90956012c21585f5017e247c499863d0c3910ae6bc89ed1b2d0f66063865100de197c3798d1b1b664f846f64161895212bc0ed816103de07a40de8e1e82c3076c25584af1ce607840ea8e46822b0f6406380e3021e02c4a2693a9022a05841ea93f11b71058606381651be90456063811502c205946f04161821e02c4a26811507b2031c071803913d64ea421581611cd504561ec80c713d6043c058944d2752045422d83d51b65116e06380e30072043c25484ad0bea02fc24783d524ce01446d7411587b2031c071803913d6043c058944d275205bc21581150bea1f4494d4115822a3a9a215c4a9095a0c64173845d28f90f6606389eb021e02c4a2693a909563ad4a3c83d91b6210ac73781ef022a3a9c3b3840b27ca374a08ac1ef018e05bc0718039095212bc02886510cbe04543738259038238b2215c0c7021e02c4a26947907b236c44f593a9090639b40f780c702de043c058944d01c612ac6f5866f01f612fa1ecc10f07aa02c606383d9288a02c2066c9310c3a246a058c42b0162032625484ab10c902c60638631029212a4256810f08560c84173834707b212ac2578b59016207540ed8d7b1cba0324a2c876716ae373c6a140c9818e0f6421584a9095a043c19082e70c6216840588d7b0956482c49484af03aa076c04381d916b205241a385b307be011c07f845b025e023c06680ad1a621c62058c3d91af651cc06383d916b218c40a484a9095a043c215832105ce0d1c2d985a107be011c25584af00722184a2c876716ae27ec32880b1251e02b4064808f012635249238119038235926a4c0531b31218606380e300720524087804708b6023c056928f1d8e390c18b88608e331c6494e4d43807212a40588655042e198490d94d31bb934c625580510096488c6c94d2983da07ac7394719821e12ac9118b568c6310ac08783210b6616841ef84a9095a0b9c1a383d91af2031c0718631251e1a546f6871913d64874063471982f605f49a58dd28c6302b40498dec88573aec0638eb3021e12a4256852b07b214ec1b982e70606515c0a4842b084a1c5434b944501d6067a215c0c71d66043c25484ad0a560f6429d837305ce0c641928303011602245a48ec7085607bc738442b87ce18c4a2b84a9095e10ac01c8929037e35b412c85f50e3118c6a618dce88570f9c0a480eb0a76515c2d992890d321c5c215844f291a03aca2b819928ce289c0bd849d0c6211fa1ecc0c7021e242c1ec874181d63aca382c7051bdd116e02a8d3087b30f64087890b0a6614ac2c283d90e823b1a1ecc10f0956488c7548ebb021e0c9422d80c71216515c1ec860f061201440a481db03ea377c6ee803d2872195c0bd83e707d204c46dd43d99d76031c087845b1216515c1ec870582ce3a2a1ecc30900a2031c0a4810f064a242c1ec860f03b607d46948e2a87b30c2402880c7029212a4256810f064a0b9c1a384ab07121c1437187150d3614341ec84250332076c1f383e902f61954098803d1b8134a601e929a9a3b05fc1754c8186124a6a5acc0e901c635aa5abd4611d4e0c5c75749fb80a2013c71f49eb829227260a38e6e925300f401c8d6891eb03aca4b4741a8ca0a5a365cded1bea17d46f0467b936a) (ReplayFast.packedGroup 6 0xdf60218047075a114c1f141038c76018a00fc09500c61f4400f845308be23bc40d894c803f025400f891d11ea040a00fc063012a007c4a686370205007e04a854b0962018c02e88e1068e1f442e18821003e49b4477401f80ba23842f08043003e0eb421988cd0ba615a4a998858812b018c0218041008e025424d88ae812b018c04a8897114623d4454409580c6010c0208047093616fc3e88095085a0df43b588a90c6e203c458854d24590df644e87d123c64b1c44c40958086011c1ee845308be227c458854924ae2262031c72700c61cf43e8886908760ad4440406380c602543a0863911d90dee1f083ad08c507e6145824304cd02563ef873d03f20254393807900fe0e5c1bd873d012a018c3e885d306fa4c743b591e318a621ac15a843b11050df6021804711e223441d68d5b11a90dee3e8804506f60df441188d103620e0418c912286fb1f4498e87730ee21dac39b86bf23c6314c40882ad158a21ac28a824328810dee425885d068b314c358931c83f3025403187d10e7a175c3ef81f918a622f4408874111a20e84a3585d30362212a0fec1b128d507e62df877f2a8e1c245f781f9102623641d588c683f3551c1d68741118e208a04ac06311ce1f7c39e88bf0fa21d0448685d72b35018e3ef854b0e7a16fc3e885d709421c9c2ff8019003e10e41998063012a106c1a288bf0ad2314c92c88fd0f021dfc48685730aae1c6c384860503f217dc2a284ed095623e204ac7d1117e010c02383330ad24964975890d11e6236a031c3330fbe152c39e84a10fa217fc114803710de238c20d841f0842108c45c85690702314c3c0877d0f061bec37f871b24a2192c8f2834d06f60df404a925f0882312c0b280e305aa014436983a90cd619a43228655251e07f403148b98086011c46888b911e7172c95a48e38fa21cf402088d510221eb415a80a9110605641528ef691ab47e48fe8c52918f1e043bf87370e1216fc021804726da17dc20d83e11187174c2e5885c90df1f7c3e8854b0e7a175c429c5bf26bd2056441843b10d51cf639380bf115e1cf41c088cc8e7b1f4439387df017e2054410894d115e206c47783ad264e1dd432587730d5a1bec2a5873d0ba621640d882ad0f9e2fa405495809037496446648158e4e22bc31c81028fbf1f4430f87df102a24723efc7d10c3e1f7c40ac05b11ea18fa1d0c5d70086011c2de931d0ee21dac38492770bee2fbc20d83e107420eb41d5925f11b11f7e39388a312321f7c31c89208fbf4c743b591e30fa2314c46147278fa2187c03c8041008a011c03f80d90fbe18fc2b9855906de205427585850e4e248442988e908ae0cf4a504727808a03643e884ed11aa172439388c7103615a40cd82a7056a1bda393c04501b223542e485730fa212ac39388e3087621bc92b886a91c7238c15a888891c71f4492b82b5110523563e8887b08760ad444948b58ad24bea429c7d11186172492b436f8fbe253402280d9123a152403c8041008e01fc466925711de115c19e94a106dd20563ef804501b222d42e488d5117e20542b488e3123e174c42982ad0335238e22b925711cd235602280d90fbe011c45a85c90b7a175c02188e30bee106c1ee88d508ae23a492b88c291c716f498048d5808a03642e485bd0086011c916946b0ee21dac38491e317de314c45c8811075606c41f085d3109522d62eb8043008e2434490882311a216fc62987810efe1cdc384936d0bee2fbc42e841b11c6174c95a489780860104023849b88ba0f7424d836e8fbf01ec0218041008e01fc2e5846107ba0f8c1b783ab27a51f4615e8945057a1f442e985cb10c6242c4ab47d1857a254c47a89270b7e209c2b9818900f601e403e807f0fa222d439388d511e60cd448889570fbe4d543b592770882559c0ab88970582200248fc07b0086011c03f83dd07c60e3c9fe491180f6010c023807f0c6e11841ee93fd07c51f4615e87d10c72255a3e8c2bd11ea249c3e888f3104e15344a985bf056a225c1538bb103fe1dac93b87330eba1f7a485c2bd12a623d449385bf104e21fc121828b2a7923d602280470b9e21962aa84ca8e4f115c39392128fa30af43a08957075a209c02180470fa2114c1f185d310c606c43ef8861808201140548f228e830eb402180470b961d023e8c2bd104e254c488931d0ee61bec46a86270fbd1f0e0d88f1c8ecf086488d474188b20f8a38ccbe50a4a4da2373c183206919c685f826321bd19be2db83e28c9b16742d483e28c633f94a7590768ba33b6c7ee81651f9117262a48551102d145643588cd0516212a18cc87b10ba0a2c4a642898aa20a2202fc2fb083101760218047085a0f7202dc5c926c5002e228846280130c642e8400780b6002c0048007000a0174131817500be507225ac3150d55123e041808728b6483222dc17d027651a2215c3bf07a216e2214d4dd14690e1e4e389d5064a27642b485d70c421df42e785cb2502273c99389d6864b18cc4e943238c7a274a093c10101320c8c04c8101064a026408081271b0e037c6fe432580520b2c70943239c1e03849bb8d86824f010425784ad024d072e05682d328ed043e2d385b3021e1052080c10101ca02646fe410f86365162080c0991acd03be2f1824b0a29033625584ad0851031e16482ee8163072c091409981d203ac3268b591cae))) (q (q (ReplayFast.packedGroup 6 0x10ec4a743658ab60d92094c129079a253a094c129079a234a094c31918a61dfc38486c10bae0b7402c8055079a217c09483b3070610542f7887d126e0a2c9f982430502133c8c643838b82106c2fd828b10f904a6039805900a601dc23e88e5086e107c094436f88fa0b0a1a7c33d24f50c6616e88c1058611f48eb831911ee02fc2eb95250efa4a0405f88a1079a4c7448743498292051c2fd4319804e01dc25882e705de106c05f85bf120231cc02c805709d613b4aad88fa85df0ecc02c805525fa167420a42dd88f60b0c02980550fde3edc8338181221d0b0e02c8053195109ee0b5949484f3174c13c426b87f6474a132d1d708e9088e10c816d12a903160be8124802319b437880c500220bba08ac34b015d043616e82cb07b9040e305824d286501fe04280830a1d01f6071811480f70c3418a91b480f30a7c0ff82450362171c2a687730ee21dac39b86ad0d7e1ccc56282232b32089469d826b05320c440f58169028612fa031c0190b6248d493e405d84860a2c04a4047827e04f48c94045827e0492021c6d50ef21c943bb84430a2e1852020cf81218a08ac8684019803201140218272806f1a748f791e6803f16f414b401d9f1e08ac8674019803201ec02288a9003a007c06c8918803f01ec0318943021a51ac0d8881c803b01ec01b801911520a5c00f801d00fa13ac02389190206017200cc07b1192007c03d883b04f600dc03d8019070218d447e401980f201ec03f8347073204341328019042e0102132c55303f601e403d856d00fe0d1c1cc810d00c6010c0228e591ff2445c72a826504c652fc3b98611128509ee03d881c8083010c02080451dba3c841308f34803301ec03189430a9e04342e2807900fe0d1c1cc80370032007c06980451c523e4c06087f7259e1dac3a582c3111900de03d8037128908862a18370821b215c03dc03700f618cc4a9407b806e0434319882700c600dc4ab82ad003e210403d8079003a011403e807f03a221fc145911f227a06c40e4892b093624ea086c0370c66218a081c1d1299d02562e3936680c718bc01b863912890176276892e80b718042934037821a0a5c031803700b604340818919021a0174020804510ae20740d8828b223e086478d405d821a0254932877f0e12175c42b881d05160172081c10d10e9018e08685150206145404a856b104221e444880632a6d00de01b8943021b18e401b827b044221740868319036223d44904319806e18e413d8221008a0c6488f427b806e18e40868043008a25341a4885d0ba609ec1f14349806e09646784323a4be16448f642d7848a4ee2110c095021a07ec2b580370a2a21ec999889280bb16fc022805d222612cc2fc410d806e18e44114095803e00dc41e86391075011e022804729cd00de01b82970b7a0c8c967876b23c6314c464403791ea0dbc191801f012a20a4402883723e206c43b98737158a4db416b8037106649644184037803e201441491f10ee61ab437d82ad0f12153c0218041006e01143ce80a917d2218476c82210a4a114c08681ed069e20d41c186aa812b0dbc1a4881710120254956876b23c64994405434986de0d242a591f10ed6478c9328872869301ec03c807d00fe1bf40fd856b064617fc03d807900fa01fc9568a190ee61cdc1c780a906922b143cf438fa55a1dac8f192650ee61ab419181fb0a9e08940d8884286df007c47a851506de0e3c402436f864623d428a854f0ad60dbc40b888b03f613221b7c51506de170c957845f05621e9a22fc5c3255e4ab43b591e324ca219a191c3230b0e203c40888f50b26172422f459388ae4e722c3c3231039117e92b881286df117c4054323803e0114191836f107622a406c89190b864abc28a888c86df23d400f851506de0e3e41b882d1056170c1be436f91ea15442b581fb06de475c1c784c9854e161a1c7c88324ae22221b7c8a30cee2202191c551003e0c8c2f1836f1076215c2b585c52a650dbe00f8045008e164c1b7863723e2090c14582ad0ee21dac35f870923c6099c9f99265036213ac264883686df22bc1c7836e864721d431b82ad0aa2007c191838f115e54a44174323a3e21dac8f18323115e314c44c4323a3e21dac8f1832306dd18de2a8801f00f601e403e807f105221642b586fd03350e3e22e838e8b2716f42e288588a9723d442a449b8aaa126a28ac043008a131e2e9827a8937011402384c688bf174c0218045104210ec13d880c88671ccc8f1859287433f9c806848320210df62f18ca28647314c4354103911a10ec43a4095855e1e62031c2a50f9d01760208045008e4484799821722b1007e1d0837d003e230c2e78103124206c42e980950fae02a4020804506323c6a00fc37d0b9e174c1d0809500c6010402282b5003e0c8c44587c31089007e031801f08a60df42e983a1012a01ec03c807d00fe01744288c950f3d01763e88063003e114c1d0837d012a173c020804500ba23a43e187b680bb496464a87ac803f0e8404a855306fa16ec2e9801f056a117c3b591e30b9e018c02e843288bf47c430882a7108910ce3e885ff086615a419792c7110e23740ff9275143110ce40a87d087c7224c21d887a86fb018c1f1837d003e10cc22f863d11d9117e3e88cd10c7a237a219c063020618f44a143e38086011c1d5842d07c10e8640e863d00c5) (ReplayFast.packedGroup 6 0x5fc37348579ede41ac0c090169087210c2a242578bd2270a0eac02b04ad06ae0d581d490ab047c959817d03023dea428c4ef15291fde044811d0fed213e017811c9097178c2ef85e1184d211e422896315622a2a422c845139a055c643484582aa056c5024843835a084412bc02904ad20e602b81f30119069e0d381c08ecf07fcaa046a98d5220e20bac17502e63f9a10ed12d0ece085410e8f2e8ecf1d9c7924629818218a2420c21d107b12cc40c483ba6f2324a41cd129042e3ce2358c6b11f22085c768405b854a016a285cbfd17f630042858bf8906f00fc01e80391e3d0a062f1828081630564058483583220aec0694833a04a06047be405b83fe154c02d483184664aec2a24829a5622602411c5170b1610f240cc829165e20645a088230efa4a048eb8b1b263a2cfa411c82316861cc457e482f8f06192c625482992fe208c5a187d70e4a20a458682b7149a2064a1e8b40905b17141518a8c90570a8416b482990462d0c59f843b15f9209e12781bc904718cc59e482181ae0354015808303a120760149426903318e459e478986821e2240ac5b907b60b4c056480b8c760adc317855f1016205431c862f066634e45668a3310321ba61c08cf4896f16fc37484b7035e09d240dc26702e209a240cc1570326333c2204817851617742fd4815aaea18bc31c8d2090270eb4ab948118c720a5a407d2b113211ca63178728901b18bc5a7480b8c723352404c089265d200e90d8803241520160fa8278900713f4a9347f7aade0f7a3f9c56317211fbe13a824f03a10bbe15182ee8bef03ac2fd85f706924caa28dc51d0a3654aa25ac0fd0306057a058d3070fad004e3eb862524e61c949bf400f83da12d2006c1df002619ac061800d001e02c22c9c5ab0c12164a3ebc7830c4a1e0c93985690bc64dec3eb8c1e8fdb0c6c25e47df87ee11d23ebc78324e618e43c185690e62308214dc24b02b20a6a14ac59905291f460a586528f9f056418c47c98b960f82171c2e3023200d23e1d0ff02ce468a19dc33b05a11edea7b811c8f5b105c16847a784fe116a3cfc039007e3d1479985f51e851e762ae860b0a8a083c9f480348eb300e401e803f00763fcc76c83671fdd170e2a785c28c9f06e4a0143518a9e0d449208610897312e448d45af8b5e193a356c63d052d170e01c803f270d089611289350c7224b2112c039007a00ec46288190aa21f2415885c30c221dcc3ba86ad0d1a08940fd88390eb223ac92b81791272055c16287f28eb320642a887c9056200e401e85c30c221dcc356822503f620e40ff86f70df612e448b88c5007e02b41a888a50aba0cf4a6f892c8b8716f449844b98a924ab43ac84b886a300e401f8350897300f401f85c309711e660eb81d9011600cc17d401980322aea3c4c01917190b8600c82e08ef30064a8247778032553a3a5c01924990ede00c83b6880f00642034741803247ea1c5c01907151cf600c924e8d230064348472780324c6a37ec01926310ed600c83b4877700641dd46f18032492a20bc019082d0ee600c83b8806b006401a408d8032023236ac56b0735188e0e486228da708648ff46b18432085476646a9843208547904677a2ca458c1bc8f988cdb2c2459382a912ed19a62d99569015919162a485bf24c518de303951c8c4715942d7d237258d168e2d985a90b5e168ca9a451f8a32147c652922c8bf305c4a62445b81fa116a0e9c05103a5179615185e48b93119451745c78b6e29c22c9c5cf2595161e3008c888a9715445d842cf8a6e0b3a13dc0fb04f5031e18280c6800f0874003452781b6562228ac5d3263d12ee2e984ba84eb174c13a44bf88da2b2224dc5d32789117e2e9940087c71784979438f8ba651d21b7c60129d10d2e01f92e680fb0d2c03e436585620ab44d6431985524b12177d2811a8209149fc851905250b7631192ce85870aa44b6412982fe3daa013c5ef0d5100860108027025222da013c02111ae200c22f89148043008418c82dd004e01dc1b2836f02521fb417382c308fa0bbc20d88d50ff90dbe16e838f06ca0f8c1b7805900a601545bf905c86df126c18c836500a61eac0c9836f1f150f8e1f1836489370c641b2845f87020f8e029805508bd0d960108319004e01dc09482e711361fbc3d8947b03263c54881834b21f504a61c782dc80430b74094802106ca213c2e283e30efa4a04967834f11350f8e398886c86cb0d94010812905ba0b0c1f1847c88bf417c1b78fae87c70ecc1f19205108d0f8e02c83991156553445392610efa4a0499e87aa87330ecc902436f80b22e52010c02106de1fac3f4843b0ff90dbe094836f0632008402c805300aa0e641c0905f172a3eba1b7c02102520dbc3f78399910a1d4c3d8436f85ba0dbc3f6838f867a09c21b7c31905ba0dbc1d9805300aa481495981930f55008618c805900a600841cc889b0fda1eac0c9838f21fe0de47c54399849a04a425482dd00aa153c1b287ef073211f445d9067024221b21ccc5d329c617549af85bd119d0e3e029805520be3ebc0c0910286cb0c64010805900a601541c0905f1f5e51ec5ca91031e92469c0b98796825312a418c82dd00a604a42e9836511a61ffc1c7824d004222cc1c0832f056a20fc0608fb10c5211f42ea94e280430b7403880210aba4834a7e438f82520d941c1c89510fa)) (q (ReplayFast.packedGroup 6 0xac906490b9216443a48ccc9705422f8237cc6f922212256418876281b7225406d49179e163b2c772800d1e0d244e0bf8fb8917f22fc86d491184de07d49e7490f90ce1512486c1a903a122560748894914b14a4abe489d914a2272461d1771186037c7d748ff807e00f489848c79f1e41ec0c19036918723fc8bb485782ce058c80248559f0a231c0bf817d1ecd18c642b863102fe05f47b046319efe060c81445d18ba218c2094c8c310aa04a4959490ba17205f483349059f56059c7bd4901a16205f482f48ffa0be463c8a68faf11fb04f400642218a62088247dc33f01450b3e06c82cf24f523a6126958691cf239c4748f3d02ca4282474c16711d10b3ea5682ce91f314ac29d836c91ef14ac29d837491eb4864413c82704e523ce0b5907691e31a4490c400d84fe003244bc04d112d23be12782789187215481148bfa08e05f48494889917e230c88981e922bd17468388fcf02ca3b7a159c2b30ba222247768fc291db022c9ef48eb828e0d2a474c1731dfd239e8788f1502da41da471c9a114360a8c4e644cb9e2205b4839442b8b9e12a41e784cb02a2019c9e6842a91bf3ffc0b1909c914f440c46f90b08287229c0a148e182a24b7a46fc16320151eb60d281c080f330dc6008afb00f230fa338c7ad006909763388fd51fb609747ee426391be098c7ff82612251237e131825f04ba3fc2131d1231ffa098c8c048d186564a1a073c0e711a1225e028889691bb0c1c186905891b707ac0f28fea8287050c7de813d1fb51be637c8fb891b3076c0eb84b0917f230c45f48d7809e013481340e781d2039a468c0e701da039478848cf815a35ac7268e611082387218ec31d253101ee183807a8cd31684334466f8b4a19ba466c5312b3d232601f803d207522c602688b0918f3dd40c0901c917300fc07588b89167013445948a581d2229244ec89d1149229e0a088a6918b07940f590be913b03b444e48c383da07940f588bd224d23064609171060a45d2460c311061645ba45fc8bd1175069e0d381c1095e16e245ec1db286a12c245dc1e703de447245cc30d253522de01e84b306225122459c051009e40fa458c04f00963d7a457c04d115d19c6338825f04c24302450c2bd034609ca103c531040e1c4244fc8a1113d22be0258f5c915707bc44941438286050409c902a91530c3416d48a1914205fc0be8f4c91433ef40c18f5081cf039c07180eb1e59039e78480e721a9036e4508f7f01b63c220dbc1b704f1229e0a3813b1f7d22969d793ad1f35228e302863e9143038c06e8ece913f3d3c7e181811f75082e10592c10471227606f8f8686c30d849e1489b860e470a44cc141032d225e0258f68907b085c41e489581be039476546f9830241a2364c1811dd51b1601f828f0d8a1b2432d86f92511224e18b948a81574a3c00280aa912303cc1cf488d881604da417ce19105e182430284811d6e120c75f8ec508c60f1c1a38ea1061a223475682c905b21b6c33e93e11be5223640d8eb701d637cc6ec814102c64f840be9220905f3adc6db84831d7e0f2c762481b863a0ffc3c2c14f086d1b7e295853b06e1031e1bc82eb0dbe031a3a7cf1302da41d2361cf1720f205b487945a38ba609bc2dc44f789ee456c0f2912489ef079c0f591188963078425881ed03be4502258c1e1226e078c8af41e183c207bc0f5913a880b10142d144298852275a1e0c41f26090ace2e881730e9d0a0e2f7841484d3314c9328c1884cf099c1e684590c7218ec317880b09622f5468882971862170412185d705160ad45c292650efe1e1436186bf0e120acc140828327e617ec9fa81e3023e13ac20d841f084213dc91d92d519fa1d0c0d783c10bde19fc1348413269e1d2236cd36528090ace14581c90501099e40586390abe099c3eb8725196a1102133c2b304ce18e40ab82b715410ace40588110bae099c2af86392a4a1dfc3be86bf0e124944914943f02ae1b6415b8a9b089229bc159882e8db318e431d82b715710c8e0549386856716642c593f3051613ac91d81af1035099e31c8297079a116444686391016175c4d389bd04ce54944f742678516090c40586390c76285c2e0855f13c2175c30682910efe1df435f870924a24fcc2fd925f09d6108c1d4923b056a06bc4c7826704d20c8c08886d90565223631c8a0a91173e0c8378183205922260b5816d1dad174695485d0801b08ac00646e7910a1b9c0be8f6c910f08cc9904885a0f21b9c7c6471d883e1c74abf488388760a5a192c24d064a22064eb863913a50c9612689af064a27642f189730aa24d844ea487f8aa207ec2fe83350ada21fc38d87230ee648a42c5935490ff16542c4942c864b0934192487ba4ae271a43cc509063e488ca5348758abe18fa439c2d31a3227d21a7c457069d21c692b89b290df18cc4b246bb864a2762149c2a703fe154435d8292905f20bc62940ef82b603ba031c5b500c513260ff84c886fb1ccc8f1824b120901e68f885c500f221bc489837d10e101e63b9873700f24db2437d1f10ee61cdc9b6863311fe01e2233c55108cd21b60ff82a7266521ae9a3926490d30eac21783e0822704f407c825f0225008e2fa802290cf06940dd48638626077233ac03b27911306260867527852186079832129a9217619493be8fdf068c0f987ee90b3112414582968dcf) (ReplayFast.packedGroup 6 0x56485040e3808e038c05f86391635038e02380e302bf0eec23a40e3843e42848d590f1029212d49bb88e71e7a038c049819f0d261a2423a90a10872112c0bd818b02be03f482a44b5843e46ac23a847d031a10e485090f11f5605fc06e8149033a1a4c3449055096a2d1c47349a193da02fa48cccd11409238e2ab82af05622b9a10fc21f115722ac15882a9161522ae59c82a5192d1ee6471891911c60aa41578ba68f6710ec61747af98c6332c21d8c0e8f4f2cfc05f421f9436087c4be469593420ab44be45579672286c1558be0808f011c5be85571719198e09f8662883b03cc20e91c08cc7052c8154387807e00f4861427b9156435c7c490e3206223f4864425f828e04ec825404796fa2e348d78387008e05ec496917d2172443c8e780e90292065c34a8699251e088c7a580f310c221748df91d1007e0c3c0f692890f661f843ec87b916fe1eba023cb7d008e24b409891af22fa42e48879013232e03a407d827b04be19e4587866302fe088c7db93bb1e951e565a48fb2883b4c5c1ab404796fa45f43ca82bb125a011c48590b9221e473c833919701d203f43d3819722a61a4c34c81a30cfe44d4062841d27ad1e56485892d2172443c8e79067232e25843ca80e9083a07ac0834b93924e385222dc0eb08b52df61c3847496933ebc2418f8a9097052409d906290273c1c4258f1887b716a41ed438790260e1a5a3c3ad164b475ca8f429f93ae26ac14f898695d3274c51882a713050e76044839c93ff2ba458882ab175519ee33d89fe936b17842f189b4964328e41b28988873b02041ce4adf867a0e5253fca7f134e28c415189d293bf0ca49ed4387870e18fa4bfc0852ad922ae45580e901ba3e72455d0d701be3e22425c4cf1e1d1e260a588aa8ef704f4818438787760e1a0d6d571042206b413a45e586420c6c16845bb8aa225fa28fc545296655c21c3c3ad240a0e1a268c2b115bd131615388bc870f0e1c22582bb098a534429b852f0b0a54242838341065a112c1d68b8d031e17c43c484d0898b112c15d94d10a5e14dc1a08c1925fa174c19683ad2a3e18e44258b950a3e1dea1efc2a7055a26621c3c44b05760eb4a688343172214bc31c83870b9e4bf41ef8321072e020c262878905c617c40dc9512898b1edc2c184c4870f0eb4a6883412a3e512c97e85bb0ba6212c47389df070e48b4917876b0bca478c4cb91db1359212e473850a8e3731acac78cd68a17275c5a48a3489a31614275817b0c7206345ca877b1642147ca84884b0c4a1e043bf877d0e7e1c249408c270dee142c26892b117262da42de8bee8a3f306497e85bb0a3e1c6c40c82a7055a2ea238dc5ff09424c9c2a487730e3630fc2b48b24964316142758c370f021dfc3848b212a12075c56c8b4711860a7c5be4b47978e2f345dd8beb07024f9a56ccad9160621ac5a34b218e6e306497e85bb18422c8464e936d16292c8614f8ad9164255ec40c4c2785460a9c613931d15d530fe2de9374986f18949c285e11a19309e15182a715c130865e68bef17e52d665ac8ace9833505ca25858497fb1c2440b8c5c97d317842f18c248aaf477c2ab855f07292f966a0928105252ec681683e921d5011e495804720652e568d590f10906469a5c6cb8d221d0e361c9838d01192e46044925c971b473424191ce88970eb423e844a96ff494c98a49ed93da325a5becc79070231aa57ec57d15f92c965928b7d08ce31da5acd4d715251d463a8829696af2cec64c8d151a7e2e3c2a881590b7a4b220dbc24f036d00367d891792322453c00690608ea3274c3a889bc9693537451c49ed93da34fa5a1c5ef2b452c6e69c8c93087630ea0b4cb1b1fce3c5c0b49078968310ec53e4b3f943a2cf64dc843b13992cbe8c58fa32136031c8c646e98dd2335258dcb1b1fa205947704b1b82de058c7804b0d8afa52c2584cc3f05162f82466c5590a86083c4668375072648321b9c3730afa151257ec5810a892b2683b90ff1f1643ec0639102958b40647b8818120d929c62a88a709577325c58594a918e12ac669f8be3167631042de91f125ca205a546c32b064e1612538c1ff2b51293607480e31e5d28be69195971a4d28660568311060a3aba4f6c43b187d27ae7db817f2171273e6458b850d3a30c2411c6151046184a4cad3d90b09161e95685490b0e1dca4c7d25324aa184a4bfc549103125b654d838115410cfe19f80d280bf138c02f4957885e10c4a5d4913922637d24aac9f513e2271c21d89b292a73d741159026929b1d2409280fd1f85221637582f2906708c448646e78dce20cc442427d9c3237cc0bf8d9a83d307a40f784b104fa444a4a2c6951a05250e07e80c4908716c442148bba3ee43ca266c60129f5031609d80c4898307ac45d44bf83ea130200cc4bf0031101e0178406875f0ebc266493b80763412007c0ed001d1de62f787788eef174c3bb48bd930a25cc21d8970911322f444449398d26226225ac097096924d606e80e91f3d24ce2e793f6918b231485e81e721a11ae635c87e2926324c407580e922f124c686d80ed220904460a08110925f50dc0c8492da35e42e40b3910e91e724b44798fe502ce3f3a479c92d02e223ca496d00321e2058c850492b828e04ec8264929842a086478249279d1a059c6f849218346076448fc24f04e9247647a81c29237))))) (q (q (q (ReplayFast.packedGroup 6 0x2f3c5e68ae511062f2a2fbc5950bee2f1c38d8bf7258e1df4928957f23ae2f6238dc5950bee2fdc59c8bc717764b1c3c1864b23f2107c5f945f78b2a2ce438d85f710562dfc963877f0efa1c24940932723ae2f5c5e985bd281a2fba415cb390b2a1c6c2fb8b490ed649dcabf91d717b517de1a38bc9109221342f08bc50b7a107c9878485090e4c342fb471b967216544158b2d258e1e043be87830df64a04325871b177216f46748ae0965b2ef45fa8a1d8b7a560a415cbc917662f14390c54f187d1c6e2a791e5270205cc62545958e3616546878d0d056e30b236cc3350db1165638d82b70e424cf43b591e30b2a28746374721a67a1dac93b8c8519c2559c67f91d716724cf467087730df61c8466145958ad21652390c62716591c6e59c8721170e0adc34e92c70efe1df438492512afe1c6c5c485c1083e2fbc2758b8f0ab22ce4963877d24a255fc3c1864b0bc212141bf872d23ae20aa5c7d2c70efe1df4928957f17121704384841f102e315238dd2c70f021bec5c7841f11aa1c6a5c7ccd70c4e2d425c4d1d71a451c865c38d5f167233ec20f85c11712349cabf8bfd0e412e2620f8b551712475c66d4b8987022e8c3134b87970e17849ae933c970f2ce45c385c5267a1dc43b5870924ee55fc5c48d25083e205c61a4b89a67a1dc438487730df617145c4841f102e4a348eb8c1497132d4c8eb862719b12e1e2e2933d0ee21c2467c841f102e308a5c1cc7b28a233925bec38119a52d862e08816961f175c5b0425b8bc20e8c984875f0e5617fc20f85c104b5146e5878c8a84b7121c2fd816704b6146a268c2a909a1148e1d1824502b2148a5b0c2ab03fe09140ac91f50531284e5098b748d1305643444b2b8ad61d92415cb8710563232572cae516552b9e59f8ae7175d2cfe15582a1055e2c52577cb3f06ca0abc57745238a46513a5abce091bce3a1c0b284831ae60d8c7404521991e148461a4aeda2d2037c8a345958b2a18823b7c0b92b0a02ea300d4ab02ce05cc77945958bc22bb22c7c1fb066a18042c785910b2a47a4a92458f866a1804914950d0e46163c3b74b4995de2d245fa4ae5855e0ac45724b498b7a33a258fd39927164e0458f4b3f97ee0aac5aa4b27978e0aac5934b39856e11a2595cbcd05562caa221c1d109c5016e199805b054a110a58dcfa106f245ca587c43b186111a601b863b08d12bb62eb85e31855110e2c484429213176c65c8cc712122ef2573c2a1054a2bb255dcd231866349a50ecc1719bd11a601b863d08d1165e64f94250ded110e2ca858f0b2e110a509cb6108762e6a4d0ccb70876302a441c88318a526362eb938e8eaf0aa43ab4469806e18d42344941ab220a5a441c77d25024e2a234c4691a1631fc4418c28915732fc21d8c0c9027178c455446988d200da34ed59519ed148634e8b8888d3204c2348d5d195610ec67b92c70efa3504a9c8b5088d311a465684690552092c2f482970b7a5584690938b0ed649dc3b885fd07461482234c5e911560a5c2de931518ea322c96384690efa4a04967894092130e8c0ac86892afd22ae12582a90a270df428989089027315462b881317f64b1c3be9251250255fc5ff846925a2301498e8bf89027178415482970b7a4c5460f856925f6153c618846925a230423dec5cf2a4d145e39992770f7a056414ac29529b510fe0ac843f0a2e110221fc6110ed649dc0ac8441087e14942cc95a8806f0afc01b47bd97061a7461747a7a59a284a01bc2b7006d110e2918442806f1e9c15b88130c7200da344c2450b82148e301852286b3169c3444037915600dc64c8abb017d00de4d087bd06b20aec05f85bd18820aa45c78201006e1f3c3d78d15131a4b6c696498d8942475c67692e319951ef65f482a9017e10ec2de8c1b0ad24bec2a88afa86db13ac435435986b21ef43198a1686b30d6431787bc86b31ef4319898d017e340469b8d11166a16f4674876b24ee55fc673409da62e02ec906841d06d60d642ac809d06d926363de840d08e2530405b83cb056501e603c8ba08f7b1ef405f82b7167d1ef615b898d0c72287405f82bb0f7a2d5a50ec40d23ae02ec15983cb11cd1d5e3ab92e2940b16f4a14938a932b0d5457e451b8a360e6a487c5552a4e21942bd890e8f7b265421d89ed0f7a30ba4cacc7d192e3344643498d856e204a47ec8fd02ce05ac7f448fd9fa605c483d48e3a14a215c87a481582a20c723d9c7b31a29204e58d80be8f7b334461246dfa902381a364c5ab27dd02de96880b7013a30f206fc0df11f91306364844e83d313040f4912703ca457a369cd1502b23262364c6090a5e14dc19e94b68d5f02444c6449b834a126a0f4c1ed03d11a5605682d30dbd028e10780a28d1316842da85b31029098e0f581ed2311097612e848304c5141e0f586d2881303940f584088a0b141c282808c8813086420482228aaf14bc29b8584887b15644ca43f1a2d63eb41159148845f0d8c417836a845b14c429c858482bf00e4409822481c705fc0be8f64808f057c071804707760ad44968a1d13f21efc3de89b9140a26442f083a30ad618843c0877f0efa1abc38692512172443c8e7843d02920adc2928963024205fc11683f1045e03a40ef8c8085bf105c16f8034896b155c471869488973c5c3648ed282bf011c071892d0f4d038e0af80e2833f) (q (ReplayFast.packedGroup 6 0xafc12d83e702f64ddc15d82b70cbe0ebc36f8843025a06443ef83f30936031a096c6df07ce05ec096881b0266031c2dc849b9b56058c6f340798566096c12e8023028a15ec31e863904b6118c1d581cb06ce50c42cf85cf06d6126c12d80230b0618f431c82bf02f64ddc15b865f075e235c40b80790d12120c2fb818d027101e605f807905162eca2fbc8d70bee197a268c3430d46155a0d5cae706ee215c8ff414585660514011863d0c720afc12d83e702f64ddc12e846305760adc1d583c707920d1c2ac92cd06c6197c1d7888909a2161444e86df102e1d6429a856f0e5a06445dd81430fbe0fcc063807b03aa191c924920d0cfe19dc04181ab1706058c4a18fc08e5b1b7c1f3817b025a0fec40d8133018e01ec2dc8835028e48e45d78b1b07e2003a0a2c2b304b6051412ed41f239105169bb80230c7a18e412d8463075615641b392cd06c650c411685850e5a045444e859d0b4a15bc32f829d075e235c0a280230c720ebc46b865f26ee227431e82bf04b60f9c0bd88d909a2205c0c6872b15ca2eec4d0825d127505160a2834726ee0f9c2078799096213445d78759116e120c41541a78f5a069c2d38afc8597431c165902c95cf434c5738fdc96372c6c9244b0f89060c3418391b295cf00ec8ff48dd847e47fc35b8307061a23743418749200d246e2ac855706e123f67c1902d21a6431c06f90de91234f2c8034875a0463dec84880df211118662ef8c4c8047008c15f8875112218644734891804623ca43ac02304b611ac404c8e711e64a0caab472b817e2e841458afb185e31045878c008c3318fc1fec55f0edd0fd61fe83f4899740240b190ac8597037c7c142a19f16432c81990e501be4362011c25b0046126415f863f0c320a8443a849904b60acc94183cb03222ea420842a186c622441659447101200a408e886880471cac011863b10ea0afc15b82b309960f2c15d88fd1742157c15048fd973623f483c816d1e2d23f65cd848302ce42da395c8750e56555a46fd03521b6439c86680df1f191cae01182bb056e18ec15f92830cbe157c39544d1923a0704041891a822b13445df91cb062246da002c04f009a001481c8ee72082045481e4023856e008a42bc03b007e3f7a1bbc37720d520d647e8857214917e62fc9101061e43da2fcc313061a43e2268c31317850cfe911833f06e2021495e4023857e18fc24b825b07ce008c94183af028a134446f82bb102e235c9bb93ad0902117405d80b9010600ac0dd81d1175e20d441588c503ce07ac2fc8fec91af2d748774835807600f47f644d180464a0c43a8168875f2b9c59f84d0804721d4aab82bf0c7e125c43a80e70576096c208848107ce05ec93c85ef14fe0acc1ea87150cc61e645e383af038214240f480228cc705243314715a1de2e1c84f40238046067434b8715084a0c4c5de40239e1a235c86f90f5220e00e401143af978e0ebc41a802d00522f121d7c08501060ebc17d4bc7806600bc5e2c2fb01120472395c2a10e550cfe19f837097870c3418a91bc97830c2418791b0977f0c3c18b91b897132e248b34bbd861e466a5ddc04d00963d925cdd0f3090646b20a2cb9b1fba05148774bb786260c348ce4baf809e012c7cb4b9b829205048004b5daa2a427a43acb5d04b611ac5d788750e560e545cd4bb397c62f045f087b9131e2f425d7cb5d04b611ac43a872b072a132a5d0c0bf17c62e8421d8ba69757379c70481651ae52ea60789210974752347034b5d90ea2d7412d846b072a0afc15d82b705422e6e3b7865e95c3407c7bb9097211a037c84249ffa30241448b28ae11f4d0a8614b89ff054220ea5aec2b704b611ac43a8395057e132c14b89ff10760aec150c5d705420b5c21d8b5c971f120c0634b89a306414c7d480df22892e1e0b28f3a9707406c7b980df21052d267e381671fb526868378483213d25362fa829690eb096c23582bf10e9197e4d088de86ef05ac7ec413987ce3f7481690ed018e04e44a683f70d0243bc32f837689972cb4265816702e63bea596cf39213a059487640c7a0de3e0c87480c721d522de86990bb21d2430445b90f4964701d401a4aed83ea06ea344c25d0d11237e46f90ec95cb3ffc7e48fc120023f74241886295c3037c8a149ff8dd234e24d0c9a102ce05c47e549a1a0e605ac7f049099f562bb482a48e391fa238a46ad283109b0f2c209482b8626195a40bd0951ff6058c86f472b976e2f72344d00104c244aa086d4b302191656918956684b71a2441582970b2a157c2ca825b102e18bc38e848108ea12041ca91a9109a2354244872b23c6314c66e48d582ce42ca426c80b179e0a84642482b8b2a18ec01b471da71a337212dc5950c72096c14b460383fe180ca70425b8b2a18e42ca862f1672235412d8817109a20ac374882b0e3a2f6a46ac5950c5e1a2414b8b390902205c23a86890b2a096c42683951056202c65682a112120e048d4482b8ad22f7c415484d8abe1652415c41f11aa331240bd5750b291a2631c85948a47107c40b425b8b2a18bc2ca882b167221342ca88110bb6170415b868904b6148c31c8c748d13176c1d1843918f62e0c1508688909b16542af8595056e18e46718459075a547c67a884d1342317a426c9ff164621260548f3c905718e45e1471ba35217de24190f28b2b0afc2ca85f7177e) (ReplayFast.packedGroup 6 0x20dc092811d0112021c5c8850d022a097428382151ddd04961f3860b01ee095409284030d0a4a24a4e8309214d1b8e00a82b30712036c94181d71162239c1e5871527d618c43cf81eb096a2bbc371819324de15a43be939725020c4c1c08807118e17d48eb88ad2705201e2758aed125247fc56c933d100d1d3e305856f0ef217bc12a874e8f3f1e643cf481d802a11f240dc55529491e7e05f85f31612184c3b591e3270a1e7c62041a7834e3cc209ec13d029640c23d6c7ad0bba178c56847ad9502175c542477b8ef61eb41458a7514d6220c53948178ef61eb41458a3d14da29d4539854d10a51eb652c8a8515062cac51f4785951a1e123cfc28b17c51dee5328ad114a62cac567474f87ae1d3a3accac50eb23e040c1902a8eb305fc0be8f628e9f0eb42dc47079ac64aac6b346e3964e0abc1588ae28d7b4d3c1bb46b3855e0ac451e4689a03606047b946679e8e0594857438981ae561406a402f8c5600ba1bbc85914dd0c0e0f9890c83ef0c141878ea6835725b455c410d86c6510a017c689002a11f41d9802f021a18fc1598459164901ee9d681d5047e1af4371807b07124eb40ea823f0d66199c8ff81ab007600fc0008f55032622420ead49f06ee059c0b88fc4838723140f588db03ca058c83e410d805e1a248eb81c3021a503c07982b2821b15f42c086090396043415941c3805e1a240ea81c283d30c54189889a83ab00548eb87070565070e00a847d03860fe434491d70c7200bc15988f3079202e41d781d50dbe538a0e1c02f0d12475c00a847d0c12072c0a1863907ce005410b82b30cbe4eec9d682c70ae602eca7c80b9075e0214041857f0aaa2eec46b891d11c607a42fa81c3005a0b9a0e1c35527564e0a087c66304be1dec871402f805e55d4344402f8d1218fc3a792830c12043c04381db023a00bc1d788e7295e2e8c1e5844707aa0f5c38a866303861d64404858315fa08c40fb41c383ea549c0e0410f8d1218fc3cf874f2506182400a83af11ce52bc5d183cb088e0f541eb8715121e198c0e187ad06061d64114810e901308a441b83550fbe08d4002410fa506182423e85ef26b6043c033943b06aa0012181d4af0f5a20dc94188e707961c543318ba30c7e1d6411483030fbe08d4002823315f9001641b80e7047a1aac35a928f00091f7e06d8bbb0d550c0e181850d0b3d17dea5780db106e2eec35591ff0d6208ac2fb80a91e4d1eb60f581e5223d1e7e8eb86888f33064c44547958f3e1fea3a7c68923ae1dba38ac7150e9e05cc0b38efc8eb30054163475581121eda396ca4114ae28fc21d8a528e57072c1b5471b84220daa383c0bb103a02e2351c29708922b3421d8a8e8d1318ac33fc01508f504b62ee812c842f085c40b467785ca173c1f041d783ae0764043884e8c33020c1cb45d99fb23f6c7eb8f5101be3ef228bc30f04b904ce05f81330ed6478c28b93851931123e2478dfe897312e44a544318756235212dcb571bce372c74388631d01008e011817302ce3b8a011cee502da405200ac0230c72005203cc8c30bb20a8200ac07904b6546400a41538862054a2ecd17b0f2a120c831915101be464a282ca13173d134643a909a87a314149664015802a01e44044015856e005403c88f2802b01e4473876f00460d1c941825b0c7a01e415f817b0576063c2ec84d102a20f441e783f90fbe0474586802f285e076433b801503d62e0c3e1867f0c32238233fc0ad1c26049c475467790ea059c15044d180f20ebc2688619924e3822268c0790bb20d6426845d9a30a43940b3909a89a3008c31e8079057e0ebc26880bf17420a2c8508c2f02b23002268c02300f22e542be841c884f175c2f1861886ab2edc5de41a786aa069c78544098c02059c2048916821f2e4408792de86ab059c0b98ef4867f058c5c142839f823fd47a980df1fed085e5a48171280d069e0b6906c827f0eac20a4133817e4e2c4f6412d8bb2314204fc1c103ed01be037814b027e410a037c06f0c8e1bcc33f8427024a41242fa904280f304cc03c83cb2506096c01186390c7a0eac15d82b7075e1c545d5809f0b0615fca57812d08c611bc46a84110bde0c7c3aa412d87ae0f2c94183d507560dc40d3812d2616528c14141a787964a0c0c788d5082217bc19f412d8d2a0d1c073866307ce05ec0c888b113fe031c5db831f257a100cab58911106e04b4069c8c51e1a430410b91fe813f01e494181330796008c31c82b7075e1c5433182bb04b618f41eb83d50756222404f846308de49142688190813f1c542cf952717560d1c2ac891b0afa0e4c1aa810f034e2bf442185b90bde548c2fb809f01a517de41b80db1162195445b86b71e5608fc11e86b104563c9c0b290828b3f0c5c18791a089371c6c8d6448f9b7e362470180df1bf5097611f91ff0d6e000c9db88c8832b120c0b3908e828b198c0ca827a8267096c01186390c7a01e41eb83cb25060f541d582bf07ce05ec9bb825d091e1dbc0c883470ab20d8c1ad82bb056e0ebc099857b028a126c141930b018f22745c489ff0cc60c4c5c78707018d126e69a8843080505165ab872b1ccd04ce5dd889d25ae04542c281c30ade075c5c489ff0cc622dc096c4830e0d01e6159807904ba096a03cc2b304b6008c31c863d00f20f241e3814508c615fc2c1857b07560d6c011863d0c72))) (q (q (ReplayFast.packedGroup 6 0x1e405740e787ce23cc40a83cf1592230c2688b2f02ce2422069c0f310c2503c97740c591e60314023811d08e90316132947a816b295c527886b147d01be001802f00de0934260958680df0efc017847d0006031423d82c7016a020c04293bb0ae619cc44e822907ce18e406391d7017253e4016802b011e155417381bd0c0209cc1e5811501a6194c3968387004601bc13180e7274e198c12f8f8280df422c88a916722ae411407e81e700dd039e13186aa81a718c43ac885503d604f401f86aa818f01340258bbb115e059c7ad40c580062d1c23d40af843e04ca011c2a505622a4a002c60908e9000e01785d30566239c1e181d704b204641ea83cb0e2a02bc0738633034e198c001860b049a0ad415b84bb27d60a7413a81a30a86083c11684fb2a1217c41f38403290a22cc338800500460c54062803f10aa1e1a062c1eb0fa2141c32b827f1e52120c783400583d61c541aa80050f1e195a002c79901a5000e0eb81a703d6239c15983cb0e2a198c31980af01ce0f5401781190ba618e4002826f018e246ca93811508c6486c304820707ce11bc9ad8403058e22cc114823d0d561adc01f80390006057c3418ef9018a3ba2103c02f0ba618e415988e702320f541e580af000a031ca93921b022a1c5433181a70c66039c0eb825908fa05ec0c78b391162034c01182ff0812107c105894b0562207a069cb2d09060b2a063c02f0566046447383d5079602bc00287150cc6069c073811b03ae18e412c80d307ce081c0bd818f057611bc07a87ef08c62d2c4588347018e087c01184090bf2082c01f80391df1082e0f587d10a0e09fc778420791ce00bc2e986390566034c05783cb0e2a198c08c83d5000a15fc2bd84eb04de075c0d381eb0c66039c12c82c7269a01941148609088e4d6c11e825d1006100c2a286b70416069444386c70ce20a3c2f98207043e008c2fc916104fe08943808792840f0d543ef878b0f220d443c640d3805e0acc05788e7079604641ea80050afe15ec13786330ba60f0c23a8609088e16e42a285f1034a542427d400583ae069c0f587150cc618cc07388e70c72096413a93ff106e16c41278005123604542318207058e063c108846f01a62ce2108c1eb0046013444991ff09c224a2069c66301ce075c5968bbb0906034a103c83701ce1c540eb822910121aac0268022800b239c1e1857b0afe0014231837108ea0bf4378400583ae07ac07388e7088e151400282c7060608440c7802d011e22c4237817b1672505441b87150bf247fc32a86a90d6219ac24193cb0d7900160eb81eb01ce1c54114823110120974002802304fe0c3c189914a815f239c15983d5005e04642e980af0c16093415b82b927d60a742988543041e160c23e827508061c4403a8670815f239c15983cb0e2a0f540eb802f0ba618e412c86330b06069c331952703d602bc137820708c64d341a3847502f6063c15d83e701b6068c45882ff1756100c16842ff9162036c3318023081218643c480618bea0182168c2d10f1217d425c42d1a34a0d2c8d04207805e0acc057826f11ce160c2c0857d0c660f5408c85d30786182422385b915fa0bfc0d286090b7217bc201846f24160b44163820b1646081a17fc5830c6617c423e82bb0346556c18d82f9005a55c2057c1d7034e07ac47382b307961c5433185830c660f5401786390786096413a93ff106e16c412782ff07ce10542108463269a0d1c4ca817b031e0aec06d8211011e02bc011804d11261384494851721f913860b381731e0502be41b81eb0b3e2eec3288893251e3d04057912e884320dc0eb81eb0b06239c22b844708de1fb457e82c701b608a4118823d116217dc35b86ab043e1b1c210828e85ff18cc23a802f04ea16c447382b307aa20dc9ff81d7034e07ac2c183cb0e2a198c2be863304b2115c2238afd09c20bfc23e817b031e0aec06d88971242224c2fb84090c333c0c0b9907a8bef167c2fb44e189c2138c18d861910651af649490ea8d0b062c9a541d98a6614ac0ec467f80ee01d43074667817e211c3654653817e2a6455f872115790e1e01f803d11fe0e1c24191328bf317e45878bc10ccd13068eb847a877f182423d43898ba61b220f0c1e11182194a18ac31317810aae01c8788851b55c4477821084bb07ac11e9295051904f60a3813c83b30fec3c2411d877e1034260402f805e552c007811d07fa003c31c88f3002a1af410b400f805e0ae412e811d002a003c032876e838707649769410801f09741c4802f056a4fac12e811d0c1600549dd8463088a561c33980bb0172169412a889d0cbe07540428083010200b40dd81d1025e085c0e18143116218fc30088e300360b9c1f0841b081a0c741f3800f275623743d688170562044e1558a72801f0c54458889f0076003c94486790cfe1e640c9811312a519fe25a80bf16122ac444192a08c0315ec2bf94b287af235c7f181671f990e2600a806484bb00bc15c8389002a09721c4c02f057200bc08e947b077619fa12ec47b073211f208ec11d0b6a5524017412587ae4b7a08ec015023a04941bb81a683af1804a57412591ce4d3c08ec63305664a0c00a802f056a18e4473881d07124fac23d844701461d3c0eb88b107ce0f2c38a81a70cc6036c37187ad0ef6008c300840903d60f9c1e5928307ae0f548eb881b0382) (ReplayFast.packedGroup 6 0xfc25480bb00de1c1c080814501da233c08a815f1032001c18883d9096635a46d1823f02821ad4055945c800f057c7198db91b024e840f28007028206cc33a406f828a02ec00e85330a5603b43399377013216140378a271d2a36e46fa891327422dba057c0f3015d02ee06484ab0952142405d86950c72002e00e81d70a7616cc00540bb895212ac05d81f50a1a0cac0e540bb895612a4284801d0b4e16cc2da85a1166e01bc31c853d0b6a489c14e80bb26ee09e4299849f0b5a12a4395832b0c1e52640f9896f1356268c4cf8999133a08e41538587131502be00e81d706c602dc231407b82be01ea00ec01d015e039c08e86390ce6040406683cb015a00fc0308a271cc23a547608e731b023abc6fa8d2903a61984111411d83ae02bc07383cb0a5614cc2c280d30a5614cc2c28e1b1c02253470840d381a6041e29585330b0a02b45138e611d723b04a3c8d2902921efc45c40e7a90e007203dc4a90956206430e8b4480f302b41a581391cd617d4753401d815e0f2c05781d70a6612a429584af00f24e540408585019a039c0838673020201ec0e081bd243609640ed89fb0c66047400e853d0b6a0a74163401d810202b401f817b031e4a2c00e8e10823b27ec056803f05a614cc29e822904721aac3428e49050e078203dc0ad007e12a403d814b119e05b408a41078a5614cc03c81d7272a1614339806081db02b416984a90239034ea4d8e7f127901e605781d7015a00fc2da84a9095612bc28480c901a603b4040815309f609d403d92830476062403c92bf026604c40838dea82a712a42da84af005e13ec13a40af815e075c31c84a9095614240f481458b6a12a42579219038102be0e587a303ce286420d81d70b6a12a42579219272a22240ec8dcf0382049c29585330b0a0dfc056803f0b6a12a413c802f0ce6051405788cf02a61aac9b5822683d316d413c802f144e398474a8e33274208544b741e78396075c2da84a909560cac284860f100a07d40179499031312a425589ab1352268c4d286330c8a06220ebc49703ad04ce056803f0265075e31d81d7091a01842b3863d144e3b220ebc1cb03ae117494185b5095212bc13a81bd010602ea0ebc48d0b66169c20985b50b422cdc29e829d095612b49bb84f503220c046eb8a4712c22aa4543802302b237920eac2a70511070e74880ad09523b246be88411c6106962548e2f1031065672e8e43045636620b6d1ff02bf085410c8d6882a7050409d8d9c829702b416984a900a2344c3e241458efa1e0c940864b090a543a09cc0ad0696039c3628e6a8267026494d41319ba2120c6e9411d9bee34f49a88818815f02b425480ae822b02b42548d711c4620f474a410d80ee01c41cb40ed8132383c0768dfc81cf07dc056407b80f6483c0f28e1e810302044e48e1081a702b4186830f1d61031e0c0819c818b0c9c08640af9bee381c6b388411c3502162d385b3010a04c404ecd35081d021675e85a70b6612ac256841329ca375c9dd86e7155502060a581491c0101ee9078e4880f3013c0268dc280df1b7ca408ddb02d63682030d48d1746359c0b68dda800b00bc002862d0ae2181c001806100de11c4239943700aa174c47984630ab20daca598785286216dc20b81a504f101be03085710c0e4d2c90c8251025e020404e406185664d2c2399436800b000c0c68003005e00149a58514800b0efc0018005005e4d2c90c8251025e020405d802f0ba6000c9a5921904a204bc043888d049e101400288f300aa0d9c19d8827006a11eca93809b13a204ca002d34b0565000e319806f056e01bc001806117261814304846306c614d4296802f0b0a001415d83e70c0a2e4c304846306c616c40bd935924321fbc1e5848f04b604e40574061805e034c1f38079000602141b183670abe0d6c8eb855900de05ec12c818f0576031c44e807b079602bc08e814501ce031428f857b022a04e413d801d007e438487e8061205d04e60b38ae10906065484c8f79210e037c81040c586c6039c0a2889d018e0d9c12c8275070e093c09984b1022a03140af41338af6180438d40e7971227fc24188fc80f701bc0c780c7057600bc0698079000602141b183670abe0d6c8eb8559068e05ec2e9825903aa054c95a8273042e050c32f81eb063a068c28f85610af601ec07382b126a60a9410d850518f2163c64640e783aa0a0c19f813881a7099404240c582ce04cc06290a9061e42ba042c07900de02142378ba4810b01e4037803700064e44063817b005e096431c82bb08c61114339889d017202ec016802b0c020214041840d03a212c417c81452ab617c406983d50b4604541c380e70266057e13d801d803a43743c490d0803b12c4355801d0f120102099c6510d3e059c0998195090647fc10a9080826741fc8468a212109039e5c489ff09062ec45c740d38962227406382170cbe238c0f480d301ce09ec2ec803b0f11039e0b8848307ad034e1418b8912762682062c483061a42aa03cc00326ee01bc0178003018a11bc069855f0ab20d1c479817b0576039c1e78861015e01e408ec1a3123e070a073c02f00060314479806f02f6174c977881507e60fe4127826f2b4613dc49084d105421f0c0b3893512560d2c8cf40d3805e174c00180c500de034c9c8846f02f618e415d80b9017600ac04181d101ce)) (q (ReplayFast.packedGroup 6 0x52131c3291071097e45e898884bb120c8ca425ba172124c85840b182b202c43eb85910b321c948ec85250a3a1b5a12bc5e32af1093e2f1935e847b17ac2744107875e041a11dc16d252d029e24580a6812b0ab404a423782da04da00dc4fd254652b400d419f833e18f465e422f838612720cfc19f056e318411e822e8463276c1188cc1197608dc11d8c61163208fe154920703fe240c14c872523c108ee15b819e846f276c0cf8159056e31820cfc9db0462330411b8cbb08c608ec0cf8c6084770ae454b82371976276c1188cc11986040465f4237846e2ed411d8cc3047b18cc65e423b846233044ed933d0ed6478c3988c0c846f2c641188cc1046e3184606859b0b7a32fa11bc3ad056a2de44ed823119820ac40bb85d5197a18cc5958cc2846318e465e422f9156330a113c2a308660bbc3b5877d23b9088e392864b0e1e513c243848508b64a1210dd2db085624ca064c5b707864862063c0c9018d085e32e8526842b26d412b8a02833f0aa40cf4107820e0a7a0bfcfe71eb205fc7e8401181c20de400842118b7a50aa04cc4ef13b20264647420b8916070a103c6c103ed08162b4858e840750dc90c41f78bba4df20e1c63b014d003e96182370385001e003800e824b001c0924003800e000a0f9c00707110016003800483d3001c1fa41e7800e4b7a0f2c007045d078e00385a283c3001c20e41d9800e2bf20ebc00706e5074e00394b68397001c44a41c7800e53e20e1c007106106ce003879c834b001c31b4195800e538a0c7c00729bd0626003840682f3001c1e24177800e12ea0bac00726e505b600393ec82bf001c1b54153800e0d5a0a5c0070ec5019e0038066828f001c2a24145800e16e209cc157287d04ce15486cc826326248f889ac825b174c0dc8864814f117405340ada69e2b2a053c63508a6029c05641278bae178c4df40ad8c7a02b2053c63508a6029c093863d1aba2504096405b82b2016a096c63d1955049e31e80e70c7a1ab42de8127015f0aa4057412798ce153c06940e781ce0a5a064c2a905622c4a057d38b0ed649dc21f40a7814e114c05782d3019200540938113825a044c52a412d802a1aca093c63d002a2b2c00a8b1d163e1dcc37d8a9b14a20c8c55940c9814e0f54064411d890211ac59c40af8c7a02ba08ac02d00660d041dc40c991d20aca057c0af08a605ec68f8cd31aba0ccc06440af814e12341ea8453022a33140578d20822b045414b810119a904560ab82d30666153c22087230e4a1bec3ba938702ea4e02076c2b101d9042e2a8854f12e9041e1ef8973054625ba080c5d70b7a47cca1e40ed85522902053c63d014d031e65782a516a1029e31a8453014e02b650589e1018e28c2053c297015a120400a8b390ba64ad408580a71aba315421d82b71955029e14b8453056e039c0538cd5182210ec63340e78a363482053c5bd259e1dd4346876b0e6649dc3b887090ee61bec2a7817b0902170c06982a902b252e43ae817902ee0ea41d38203040a029c2c88349033a1a4c320894724ae232a069ccad24ae31d2066cc4f1aad02b622980ad1a3e28c46698333019218d46ae40c99596055c9b840ad88a602b450589e10c6a031e519925913dd02b622980ad0177331405786351a4102be14b85bd0bae55dc96740ad8c6a02b454d8acd24b22a82056c2970b7a02b466a943d0bae47ca056c157052e16f4967876b24ee50f4a1f8cf481570ad4407409d8b4a16ac21892b48133055c4284085838e134a040c0d10dcd01f6832910a80f715a44f740798276031a037d53f071d01262eb812c803b1544264400b967a02fa003c0071c26002c00e85ad000e0d6464883e70cfe016450c8055024e015c0248007015a00fc6ea8e431d523b1c09d81e30592133c030c8850c8d002e005801d000e02b401f82d31c260264334815100de3b1c188806111f223dc1938bed01e60f9c0468def03b601e46ea804d02764b644a14079800e0fec76140618016007403083272886001c6bd80ad001619a40a8806f1d8e0c447098099007e397403c8e71028e24940f88e43009e141c7454079800e02b41698d2b03490186003800b0cd2001c759815100de3b1c709801d095212ac03c8ec30f463aa403d838100c21a9203dc0ad0592001c7598ec70622026416c865b0dca1c0c330838506f236649c88def00fa35ea03cc0071d8e14cc2958585127901be0038e13013202b401f92270656496c72e883903b607d47388e43028e013c03791ff0d5638bc1149359032901be00380ad060a0c3475480cd1d6501860038704803b002c00384911d85002e2d68359000f002c31c800b000e19cc030801d03ae02b4169852b095e01bc388808b010611841cf406f8952233c748807b1d91001e0038061003a075c299852b0b0a3af449e80d31c35001e1e5800680c3521c005c06f000e00740eb80ad05a614ac257800b013a1c441e580790c66385c2e68061020d01e6003809d03ae002c257852b015a0b4c03787110796020425481c104b2076c080801d0a6618fc2c2808508c60d1c066834b00f23aba04ec06f001600740e140858a7616cc228400b801601be0eb80070b6a16842d9801d0b4e2cdc1e580af0a6614ac75e806f0b0a18fc15f82b90ccd01be00e8ebd000e075c2d385b3010a027401b400b81921a540054007815a) (ReplayFast.packedGroup 6 0xffc1fb80a1056e1b9c0b48964811718142e583ab0bde051412a82530206157c31c85290c361fdc02a808703ce19bc00482b5285d01562889345056a0742016c5cb046218e431d862f005a477c29483a527d60ad42d5804711da4dbc221402d856e015404585cb0c0a08dc15a862f0c7611e49f582310abe18e40e080a3005a02e406b821d0dce2942051c55f0c7618e41ca86050b9601dc0a28255046e0ad4317847927d608c401a80c9285e14dc09e80a30dce0ff44b281ab0cbd04f641080d512fe139a064c60525ea0be4a658089024a1f22045c5d50b56202c15b86250efa4944317863b08f24fac118855f0c72202c0e09587043a0d444c1813d14a101562e5860501160154064408b849a08c431d862f008e09d447693eb037901562ea855f0c76202c02a828f006e022c994813d82ae1d1c904819e811718ec31c8d1080ab186c118855f0c7218ec3178605056a09349f5875b056e23a414e847900de14e410780e504ea0c0c0de83cb0116020c1cf814b00aa1b9c4b6813d001908c62e58605079a099c9f58231019209a430285cb079a099c0648355056a09342ad855f053a150c10782d1060612fc26c8119063509a631785f0819309340648144846309a41188267049a18140ba8103056e17544058639056a1fcc310877d24a2157c31784490dea0d5c1accb7b132248945314357879a156c405886b09d60b42118c26904ce0ad42af86390c76202c6648b3517160ccc2a981fb0ad608c408192911a5d08c6405863b017e175c1478269056a157c01b815707362e0411891ed165109a631c863b1a220d442af8639198a282c13487810df6189c6714269901618e414b82b504d22e121aad50307aa131a1a8c63916610d2e4c8834b16e60d245b485db06a21dac8f18b710c662ddcac5862086a32dcc2de8ce915ad0d2e5ba863916e10d265b883490c722dd21a4cb71069218cc5bb434993220d245b5834b24660ac456b434996e6175c2de83b306961dfc3be870925024c745b2845725fe0d221a5cb7318a62d9a1a4d32716d90d060b590f280ab015487341cb81e2072a072ca4d21b6039478b433f8a7214c4078814a85ff257419f896910de25ac17f876b23c6178c310856912bd08be2468499092e08ba19fc63912c90bfe4b385bd26aa256a001c00305fd045600181148677000c1e842df80060b7a023c003008d0c8e001838c863b000c478431b800619c2171c00305c506ce00181b280c7000c03142e180060b82165c0030eed0a56001874a84ff000c1db425d80061d0211fc0030715054e001873c823b000c348408d80061c9a03bc0030df901d600183b480e7000c1dd407180061bc201ac00300690166001808c80af07940a98b8c80ab09748c840538c0e17b40ba402582b21dac93b87330529000e012800300a6015402b95070ff1015e00180250ff20a5c4a4887708760adc447402782b208fa012c17b004e0094001862b059618fa013c02500a6015402b402580a6015437340218be205da001c6330006009c31e89148007014c02a811d004a1b9c010863d0005015e2468128804b1fa401280210fca0ac49cd876b23c60df493287eb056a1f9a013c11d0c660094010807300e2014c02a807500ee120401380030dce20043fe85bd24c615443f2402780420094240811d0c6601cc038805900ae014c02a807500ee000c37387ad10021fd43fe955b0ade009c2de84eb0fe24c345f7411d804201540298191023a000a01bc0370511009631c863306360adc4ac831b056a20fc4a7856b104a016402b8025063a556c13f8b432b4613ac49188e50b56153492187810e6e4db422f885e863b21f43ff8825107e24dc95c88d2863718e4319838312b10b06677862085271784a88427f80b2015c27e955a80cb15a436c40218f9a008431c87da80431f34032802100a601540c840658042014c02a86e70f2d008631e80210f2e1f0418d87e300ca1f2c93087b10fa616f43bf87090f021cfc2ef87a504fe11bc3dd92570aa21e6a13fc7d30f8201cc02c805500ee1ed421b841f05da15942fd827f20b5019618d87e300b2015caad856f09d61ae43e980270b7a1e943da8bef0ebe0b048f192651321008618d87e300b2015c31e87c100421f2caad856f09d61f4c01385bd0f4a1ed439893a517dd008631e87c106361f8c930877d250235040bd847b08fa0ecc010844700ca1ea4149879a80cb0c6c3f1939f0f8e15543d892610f021bfc0bd818f13224cd403287aa80434814010431b8c661f3218ac5dd14090c0e28a828c8603264c30942ff8ba61a440a242fd8552264c9fd42ef8aba529a173d2cf0ed6478c937400795d60a5c0038bd70c7218cc5f9927f17e9001e2a387a117ea0b9c3b5800728462fca003c6ad1352183442d800725a22ee42a793fb0e962eb2173d1e30e990b2e31782ca85b34ac49f989a485a3172c261826707aa1452165d57508f5043631c87508043043401042c98e461e0490142a1a0ae05f4879417f8dce4d2c0bf429fa0f2428c0b881731fa23c049a593bb0dcd08ee11d840123a50a3e31c8a1685130a2455f863315710a2655c8a4b12c618e455e82b1017e16f496e876b23c60a241478a5c85130a2415a8a8a851f499453e4289968202fa0bcc26f02f10a1e9a594f5025d0a0e2ce83da84f70524ab2426584b2)))) (q (q (q (ReplayFast.packedGroup 6 0xcfa006c60b0019030e2d881f2812f0aa421f409380e206ca048cd1f19561a3c679406d950629dc1538a3e80d726bc4e082a712e101a603482a92aa101a657882b1180d01861a482a90a0901460668d52809f142c26294f28047008c52a404d90320a941588c9c8097012c15482a51699012e58882b11955011622e82e524f61574a05823e807f4ddc4734011860e004201ec607114500e60988a38806710040ba4001806600040278e04806700e40e18e88800300046e3804b1b4e03e401c8e8300a2011434084a5094e00046e3804b1b4e03e401f804d0c8600cc73a803d064221846b780911d1236341ae84bc807f00cc73a803b007d00f601e8e83007300cc01c8e74807b00f4702403f807e369a01ece7d062603ac241804b1b4e106c0348d6f007a01841f38e89038600da030c0011b8e1d240308686807b00046e3817b030200f2034c16f00d20144030406980d61a6c027819880c301ac379842480a300cc73a80011b8e0f9c1f4819e809700cc73a803f87aa3a22019c4a5094200fc0198e83061e0b6a019ce05009639f40278033092a3a22019ce8900a235bc0008dc70066369c07c93e31289014602580c51cf9012e01f84a5094222a2019c03f094a12840198e9306220b6a019c4a1094a00fc16d806d00d20c341828e7d1cf238140008dc700960cac03580331b1a03c402886590d260674240885c80670544725832b0002371c01988391cc6037c71c4033894e128c0798d6f006638e41158217039900ce3328033278101460008dc7094e128c0a888391cc6073c71c404f8002371c025c17d1bc500fe370803f1bc600046e3804d094e129407e86411d1e025c0498d8d066235ba01ed3bb1b1900060008e75007e129c2528e05007a05ec0278da71d1e062c6c68de30096037404b80fb02c6190449c404f800239d425284a3094250dc1f38e8f07f6102c7418e79061e1bb201ece05009e4d2c6d380011cea0c3c0a086db0cfa00f2000c0011cfa01440308e050906013e0278e8280c3014402780512696369c6f181ab1c0901460c68e8e809f09ac7474001800200e4741403da7c2378a01cc3c71d1100061908e4b00d63814027803900024d2c6d381bf1cc6030c0f580e900a20c2401e928907ce19e409b80f7022100f625284a30612018201cc03b0072369c6b7814d01e60162000c0011d260c5c72581ed1c0a050c06140019c0a392c6b08105000238e40678e79007a050c0f58e62807b3584251803b007a089409a8da71c42136c01981792271050e028817b01d201ac25284a32512191c34c86eb05e60f9ca1b8da7037e226209ac03d007238841b08d6e819f0b349de835f019d00060ef8000819f4f0426e81a9266e051a027ce4b1c0a020c04381db019e013c74982631c720004082c309018739e416693b51d1d013e0bd81db01d201ac25384a1062e000471c81f11cc638840a187450dde1a7c34b81b504ca065a000c17b01d201ac000814b1b19000602784a7094608ac0e686590d4e191c33580010185033e04380831c9604bc09a934b020a398c6d38029094612840c48e9303ea098c7108e3904c20684114822b019e36320c4c02907ce358425284a3062e050c3a186eb05e639e474483d3031106fe0b18de28357058c74481c30015067e97a8e788297062c7474143894612842fa81ef062e13e20a0c4a509420b6a035ce050276371c0a08da701fe0524741806b094a128c2509437278e0f9c1e78e790dda39d2092c3ab0826106421782fa813b0ae4315809c8193088447d409d857e0274317821f0512211485140b987564d2c426409d857e0ae42f6846d0c66546c968862f003210c43dc82b90512002c1ca90a30cbe055441d400b942e54c409280bf0016273404e82b5132226e4932877d250202e408189f91232027405f85bd0192115caa940b9817226e209ec5d32a4e06e4171400b8522002a05cca150392027405f85bd131a1c043be84eb09da4a0496780b8824b27a42b4828f013a25f425a8551033602fa06bc46f05290326039800a81731e9c4ee40a3803a0c92050c37b07b9027e41689b2813b0a3c50d408b8b7a022c0508bef09d6027c04e40a18b7a1d849289281014228443b4873881431d84940931d23ae2792045c3a30116284204fc54f0a9227949668a24813b16f491685db083e1dc438683eb0b7a48b42ed841f04221dc438485fb03de1dd4325870d0fc21f74185841f0bb6121c1f293390909022e8eb89e5143a27d202ac67b140618cc4fe4017802e523a016c1d706a610f2006c3b104aa0512004c2b70012202c31c863b0c5e0a5c9fa8449001a13b4016886b056a2e12016c0091016109c31c800d0c7618bc9fa82b50c720a5c40585630892157c31087810efa1cfc928942506b1003640586390462157c5608d17199a1f5c19987250882055c50f4009846200b404591df0c0a172c1d585ef028a094c081855f0c7218ec04f81bf01420bd400480550aee0adc9a68431013a0ffc0a1800d277605a410e8982801b0e5449886e70019027e01686050b960eac2f781450c76027c050c255056e4d342e3409f846200b404580830bde040c30291df010e049415a80a10b960eac0a2825309be135c04f400d83560032050c6050b9600b41d585ef028a095412982310abe18e40e9942f0ef2002410792b5028e) (ReplayFast.packedGroup 6 0x20640bb8593056a0adc5798ad5266a28fa0a1d39927162c02066c4570199028e2e780a2801318ec004413b81f625d2033c067297a051208bc1c90ded028e06c93e901450436017819321e502a6ac98d5c8087184c30a858b0b1a1464021829880fb002431f4065801200e4231405b8936197c03e817102d641e2004c11700b618e4408855f021a10ec608881100b610ec31c800915fe0a94054813b186205640328c1e8277157c22c83ad2a3e3cf2086c6392aea324c2af800900b618e40868c6718ea0b2437d86271621043602d861f01cd00262af80090c72278203dd57b0189002603d855b021a508c004410d80b6187c086407b822e18e402d881100f627bc50f89d318a612843c0952f1305045eaba800880b71ca431d952d0c72045c317880b101a02a465682a50276186c02d81431a42056477b414388b204ea02dc80b0c5e32b408b83470c0a071c2b0805b08b2348209dc80d101618bc65682a5022e0d1c09d91c10dd2469a09dc80d101618bc65682a51092045e31786390abe3352087cb3b01f302fc57d843b1615037e7d28f5904c23e5206dc115187a0d0c01a40c38186080a062c0c501b6311a062cc4301be20644dd939b018a1daa072d39b1031037e3198c4881b718e462140c5a3c631146298c1c80fb0dfc1d04075a57603c40c780d4805b18f42c085830afa0ad431c8633005a04ec12682590c16011c28a8275056e072ca1b81a31162043c25880c508fe118c1ae836301ca01f406f88df01b61e543c4871500e9036e8ae91871f4a069c89f86af1e6d031614a82b70c7a18cc23e802d8c66093414e863d005901d60cb869704f64a2c18891ba805b0adc01680c50106036c03a40c58a72182c0f08531041a08240628543064618e412685830a2a09d49a580f90e220f5413840db8232145203ac209056e031429c860b03c2036c2e98639041a09343ad820f00ea150c016813b04b204bc01a88b10bca160c08b80f905be4d3401c807d01be1c540d387890bea1fea07cc46311ce03e208bd1d7072d00b6043824d0a2a09d408b81430b0215f430581e10b064fac0de871104ba0f54107802c828718f45c8413b849a04ec90c4141853a150c107820d063504ee12681510ba6182c9a48543041e083409d8119079e0c6a09dc32703d24f4a09bd34b08a904d615882fe82630054082407da09e1be403e82ab0895037e8cc917f20d2455406f8fb8824708bc31f411382f60a7c0bf816306810446105800481f703ec089898881fb4b34172855d24f6277c1ba40fb930603ec01c80fd103225dc4c285d72ad6260496684eb0b7a314c2d7877f12f21c241d592fe81fb25dc2b4898500c610e4a02877d25024c9c4c38009117903ee31c898680c7475c03140cd875a18242c9855d0435028ea5680fa80c7282c13b897b0aa2279c3198a110ad2018c08282ad03362832031ca0d13ce18cc508856912f6028c2a885ff0ab200e403189f7258e066c3c0877f054e272c30582b5132226dc3ad8623141215bcab58a07096e5634275832d09ca051c97a88cc80c7284403189cb10da26da031c2b5020626444db8a0910d613b4066403988ae018c01c8a110c66115c01c8a0a819b13ac9668a068073033403180fd007204444c4845d001628dc2de93550ee61dc439f870d056a26444e181231406040c51692b109d64b3468341238782022a066c2b901f900e603180cd022204144c4836508c200e451b87710e121afc091805d944a01744e14123a59a13ac9f989c2819b044408281130f4247c43b886bf055a033431989bc819b017406681af01b25152088c461022103f623080fd0223018c9928a3881fb018c230811101fa50644c48a3713ea15440ff85bd2826166498140fd8222044c07e82ff03fe0a9c2a882c51322048c43f89f082470b144c885bd27160c043b9893f1365044e31989828223018c35d40fd83fe0a9c0ad92070e320a64392858d0eea152a042d2070ed649dc38c4063810a115c0318971136e15444384063810a03f445e89850b7a260c2ac8111041215cc031829c82232644932824f0f0216ec39f92cd2ad613ac41440fd8bc6021422b855101fa2644932877d25024d542c485bd23d6283419a89f081fb02142a8811108ae0ad443d89ca810b044423089d7056a26442308111130e28d42b5846113ae115c507845d00161f543ec8085140227042308457141e004c3bf87090f021cfc07e92b127e628ac081810481fb118422b8a0f09d64b34511854d040a27ca042c5d700261e0439f87d70e1e192c1d18ca105264bac20f93b306720cdc1f682c1090e0c1c09d80fd01d60f8c0ae868b0dba1a0c32a82f1024613cc042411188c20a44214829108c204440898131054e19b2098c24b0bc6144a089c9b30223115c2308111136e0a44035898e822315a4148886d117904160899269133a04444cf9501135a04c44d5810524b2266a082c111133e2674a8089ad026226ac4d382c924ae1cfc2a489a3000e314c3bf92cd2ad61c24275810482630024088c111135618e44d34111a3ae0442089d50112a226b2088c0072a0226b44ce85690bae16f498992cf1335041616c899681f713a4a0a84e281f304a417f406b80d201aa07bcaef1641012e0258ae881d300fc48240cf802a044a066c5c103f102162f3808480f3037403c40c58a82)) (q (ReplayFast.packedGroup 6 0x3640dc92d307564b340fa85ef2866078c0668251126619dc170806512ae02cc1594011a5a600f2004c1a9001205ac0c48011056e0afc0b7825702e900460d48189002200240da816b031e055c0c9809102de0ad415c817d02ea178c0c2817e812306a400881b5031e064c004816b03120a4412b8175057a02440be40118c6a05d414b81f903520624090863502ea09643be92510efe1c2436087810e7e03740088297001205ac912815d25a60eac2168181015a069c15a810302fa50940b140ada7e607dcaaa81ea8013037405e817f08ca06d40c3817501de063c00480ad04e20e6419681f10892178c31482b502f900260c38008817b061c0ba80ef031e03741d9817f0ad211242e485e31a9a06d43c0877f0dfe1b0422885430a6e0cf456f815d03e242cc95b9335017a060c0be82b5047208343974187857205bc077844901ba17240da82bd02fa063c0bf86cf035103be0d4801501de05d415b81f9052d03be00c80dd831203bc06e8121856e063a077c0ef0013002414b40ef81ba0afc0c740dd82f603bc0ba8635036a04840b780dd052d048607782b902e903be14b81f9024205ac0d4818702fa062c07782b502dd061e0b5818b02ae1b52090c17b00e602b414a40dd8892063c148818b083e002406e81550351037609085e904160fbc06e817d0402061c060817e81bb0ba42bc80dd0ece1b44360871f02fe0714176823d02c5082e3858d410ece03720edc09705fd013e039820b0529008e148804e801f4eec05482b304c24eec11781db001e008a0edc1db0442033a011d3bb04c208bc0f080230443064c361400fa7760a541268079053a0f54298800f044109869dd88e684bb38646f981651afd09669c28296822f045c1a5404983d216f437b80492a8634ca0d1c2590345096e1538a7084b318cc0c742558b2a0a6a118c635031e2acc54d92591599072655081c90c6608c4553424f90260bfa118caa30b7a175c9af8551148908ae01182fe81c7222c071868882b30564324922b0085087e59c8055843e0152112c9eb221d087e1128985043e0874027821d044a087c51b955d137d089610f821d040a097c02785bd0aa208942cd89c2844b16f42ed843b116a26ca10fd26b0c66087c15f8448843f087431982970b7a166c4c1421d93a6087431989d8843b22044ea85d7138e08741a289c4843b22044e385690c421df4940821d1396494c9aa8972843b10e4031421b8ba608ea00dc5cf0035085e92892811045084e15482fe82e316f4127410984a204220a1c9c5028605c41588b0682e34c446368c5f0286220c63441018c7a18d4656829702de16f4a048c5318e9022e39d808b146d03b60d489e113fa28744f740e980d20404074825702e1008e0768022841f0c7ca64412982f64d2c094420d82de092c0c44209a86201e2054c2a12145002600480a880a3002402841238012048a030c00900c1033e00480ce840f0024a0c40a180120282027c009009d01ae004806a80db0024036404d80120132048c0090121008e0048022840b002428540c78012031a083c009020d080e004869c83f30024ac940f7801203da0f9c009145d02b600480ac83e300245be41ef801214120f6c009157507ae004836883d300244f641e780122d620f0c009043d07760048a7e8097002402541db801212d20ebc009194d074e00494cc839f00246a541cd8012301a0e5c009155d07260048aa4838f002453341c380122a0a0e0c009146906fe0048ace837b002465741b5801234da0d9c009138106be00489f2835700244f141a9801228c20d3c00917e1068e0048ad28343002462e419f8012325a0cec009158d06660048c58832f00246af418f80122b2a0c6c0091965062e0048d088313002462a4181801235120bfc00919e505f60048b9682f3002467d4175801235720b8c00916a905be0048caa82d7002468f41638012353a0b0c00914e505760048cd28297002454e41498012304a0a1c00918d504060048b3281d7002452a40e980122c5206ec0091699035e0048ac2814f002464e40798012118a01fcf171dd605f478040118012004408084930922029c240803f1f16440c8849077062601e4819840b01ae43fa03cc0090022029c249910309224424189907702020f9c24081dc802300242498491014e11ac1f384810022059c07488f3216242d49a583130292408c94980788023002423580a70202124c2488481002200241f3846b014e1244249810101ba415442590a101d612040a140dd807e120412d91c71f5e229c0a480dd2696417c0a1c7130425004601f83e708164d2c26588a7060e050c0b1900f00223d5a0a1c307216a3dec008c149084a004438b41018012029c01f8009014e11ac094934b11e503863bf8181040d035e070837902c20baa034caff00d218f457d40698286035c004806900d5035e0048b0515ea2c0c4418b0080d301a457b810115f2052c06b8a3e829700240808af91606052c3be87832502192c0ae8af312e248fc993837f069e20620aec00916064c74580414b960a2bd46298b0082032c140a58a3f00122c0c580810112e1052e0048b0516062bd44c782b700d501a60048b05160601a457c8b7f15e901a61f3806912e1050e3198afe80d300245828b0315ee2bd496387810efa1bfc94083ad267a050c9938add00d2) (ReplayFast.packedGroup 6 0x68c2f1809daa4a0722039c1a30386178c0148289056a071c9c787810df603ac17f86270391006e0398295012e0bfa004c01b001100b60168008812f0444004407580ea002200bc0170011024e096800881231ef40044005800a0022046c33b001102162ab800880ff08b4004407d83b20022038c8030011019ea84800880bf531c004405389fa0022027c5030011012e2808008808715ec004403d8ade002201dc559001100c62aa800880570e4c00440298c7a0022013c5850011007e3198008803349bc5ad4017827a1a82009c1e7034500461d88108801b00ec00b40098012003400980270ed649dc0088019146604e467a40098572004400c8031007a00ac014801f001100f600c8031002600340138025195900260098615001100ae00c801102b6004c01580088063004c00880190012274c0ad802b810a010a014c0090a92153c01493108027004c148804a8027004c01582b913a500ae009800d1465004e00980090562003415c8b4e8027004400c8013003f1dac93b933e80270024993803d003e4b3a006c013002205ec224801900121cc43be923d25022784993800d143d004e008817b0892178c00c93430011004600982b70056004463a402b80a6006400482970b7a02bc3a840118022013c31a8b4f003200240159256804f00249569381004d004601880090aa2013c02f80110ad2019c0cd829680cf04d4004405f8012154402f856900ce0a5c0cd82b11321019e2b480090aa20a5c0cd82b1054e0ad410e405f8c6a0aec5cc40118022013a029c635009d00c600c8335009e10e400485fd006208c40068ac12b1a3192018c04f056e002414b85bd0c6a15b42a88019066a1d4402580010c2e00c2027c04f002500f664d800d028500c600c80d30011004e0048019002600c401e8acd008b263c0e4403d807a0ae4547403d80120064309876b24ee076a009c031007a1dac0098acd00120ae41098a8e807b4d0400440138032478c0094031803e0022015c009006216ea014c00d1935009e66a800d1a8d006601e91d7005600a402f801900aa002402282970b7a00ac91687750c961dac39980270586320c63f402b8056017c00c805500a6011400482970b7a009c14481331925017e004805f008a0a5c00c802900ce0a5c00c80ec80cf16f43b680668053014c14b801900522a6a033cc830e3a48fa02fc02b00be0ae469c405f808a0a5c01381710011014e015804f857e01f2022c009163a475c01ec02b00fa009c01e80450572322c3b5873327a22cc201ec0710572322a015c0090056009c31a8d21007a1cc4006877d2a8a345a01ec009017600ae02784810032087c01386350d460a5c004803d08761cc4015877d001a017a01ec02700120a5c2de8019195a092c02a805325e20034278401980ce0ae401382970bba002400c807f17aa282c15785c51a424d7401e407f8032019c1d5800902ee17542f68d21052e18942de877d25024cea033c0191916019c038c0090552282a033c019008a1dac3998a0b0032322c00482a900ce009c4e782c3058a2aca033c0e700330064013405faa8a326a029c00919aa32b42a792f08033172403e846d243e0afc14b85dd057211b42f6860901721724004809d022a0af414b92d107660e5400c85750096126c8c3841b085e014c50284eb00be228441088bb06ed00662e4846d25a20e5408a809d0bda1824092801903ba126c029c3c90475009e0138c3108920afc23792d1056e002462b89bd1822300c15493810ed6478c9984027804e30c201ec009255a184468b854f0079011600492ad2702345c01ec00d1989009e01384488063003458e402b8202050a014c009155a28740e44027856e0154013848108d1009e6148c3b183e4cb40048a1d052d004631a8acc801b009c008800d01b24b340fa82e50052117432683dd086a234411f82ce80534b340068011005200ac19e85370a7e03640fa8867004e0b9401888d107b900c6032815f002a11dc0b4402b8052036496681f5002206ec01582e50b9e1574177807f06522f9a014c00d002200c2013c00d0022036496681f5004e00a4287803180fa17ac2ba80a28053036496681f500221d52013c0d9259a07d4008800d0eaa117406c92cd03ea0b942878027050605443db402788ba036496681f5037600ac17280a3059e22941c8920c80230044014804b08ba115c032800d259a13ac00480311a22324c0138b348063002414b85bd27161dc43b5870924ee2fbc67e809718fd00a606c81b9259a07d4172855d005224cc1ee83b1065601c493d837501e6016421a839c805303640dc85cf0232046c038804501f90046305800d259a157400884ff0052136490a84d702ee02340a34029807a00c40148119063900f6172824d0281004612680d9259a07d4172850f11a20c7c01e400d81b24b34172855d0b9e0044006824d0206234443c803da7620502006c0110756036496681f505ca173c01e83e1001a17bc3aa850e801b0b941d585cf007a0f84941860b259a4b840068145027e022412982ef09ae024a01ec60b0756036496681f50b9e23442f792f902890046969807d259a03642e782e5002200f420d81dd052e13ac00482bf062a112201ec3ab25de0f8409186070bda019a008c01125a6036496681f505ca173c287886904de014c03e40118022))) (q (q (ReplayFast.packedGroup 6 0x28dc5088a03042a022c20f83c10445008651b85bd0041005e4c48551146e16f40068a1100620ad44c8922d03f6005a018c9890aa228dc2de800d142208740ff854b002f1dcc26689f4801b00e4014800b146e16f422b89e5263a1dc43ba87090c96003402a8a03083e2fbc275848506fe01fc9a48034801b003412f800d043a270c51b85bd0b35003651b80390052002c22b89e5263a1dc43b9873f0df6153c4c4800d002e289401889c300a602ac516401783fa041412684b6801b00e4014800b146e005c211898908ae279498e87710d7e1dcc37d854f0b7a1f8427585f500622894683810313ea041407b91e51a3202540d8826d014a0b541248247001900c6018887325ad005e51b803908ae279498e87710e12153c01d84eb13862d84082824d0206145493880171a0d00eea5a8210806b00d408240398072487c01c846f000228dc2de85c913ea002c01d852f067a27942a792cf07024a343b9877508361bec325834d09120b4c97783dd0ba64a0c094801300ea240201dc0390766113a01cc05514060adc51b8215131216f42a880290016107c108935509d61dd4325848506fe021423e844c806b2d844e1401d809e012c02c40118052003e008804100f200ec01c80350026003c00e934b0ba605b411b812f0756021c33b88f4808300fc007934b000217449dd8224807f00d400985d3001e00e49a5801100aa019422a403b8022000401d822500ca16a401c80350026174c007934b00220824159403b801e00e401a801d269600449dd82b30b5216ac00985d3001601540d282c7046601945c692bb00f900e601a80130ba6003c00e823a806b007c15a8035001e004400091d30e6a011c0898064806b000415a8011007200d404180d502260194112403980ee003c00e934b0022169411d813700f208241598038806b4fac15a81d1001e4d2c28a801f053a219c007934b000252140898105132200ec06f401d800209f400080350c0e182c00880f125864eec0688229046a35fc12e808f1cbe37cc722821d0132077c0e9815b2836279c2b4801c806b182c008882f108e37ca007c03500020044020800f0dce007c45f80a9277600fc10c825d04bd003e00088bf00021b9c9dd803f0152003c10c80fa808301e448540358c16004400086e7001e01944854011987a182400082950022015401a800f0dcd00d6008829500de004a008c11506860a54009811d0ba600440228195010a083c208806702560102008c34300e60044000840d01010046036842f243e0f1c03983cb06860454304811d002250cc01a8045010a024c0db850c80e7182414a821b0025011695d804480cf04541a18035269604bc94b808900ce01b614a801280cf0cf41a185d3023a09e432780a0808b0cf45c880010dce010614a8287002500ee06089b313ea27c4145936b01c20102017c43b022d00b6014802e8027004c000810700764a0c05480e3005a4eec02288e68077041c0168013000223cc117810d005a004c000803b02aa00bc14f4045845e00ba01dc19f003e004c016803b0b8a0004022824502aa4bc428c8318808b32649c98731180100ee0008ba70ea62f8a016c01f020a087400d82270b8a008610e89c30b362622009c0210025009e014800a80430054098821d0546006e00f82048027007c00a8205002a087400d8131105a004c01089b2803704c42e2801500360872010c1310b8a005410e882d05ce005402a941f1361004e00a821d0262004c4fa809f035d004e10e80130e760aec0d989910bc60b5a009c5c50026006e15d89c306022642009c98f105a26da003c4d50ded00060148007003e008454a801b0026001c00f8021152a0ad45348ab705fe295c2a882b103f64e6c000877306de0722010c013000e007c56885bd05222a1412580210132096c52b402180260bfc0038ad105524e2c3b986fb0512001c8eb8a9e800f0084003861f00261eb454085bd0522004c03680690aa200ea010c007049e004a003c021000e004c03982ff008a00b401392650efa4a0499380e4804f00b4003802100e60eb40bb85d5056a004c52f8027264d00b6003802100e6011401683ad02ee175417f82b500260334033809d1476298415885630ec9027600992650efa4a049cd8a53263a290a022c3ad02ee175415a801314b22a0404e80c5019a011453c409da64e1dac8f1938e80e7008454882ff00e6050c00292d080e7004c022c3450391009e3b591e30139008601380210026011403940278026009c1278a7a804f008401380128043004c109802100e72a2453d8ab500260ad452d92650efa4a042de935514910086003801300e600845488cd1150d008630f802d049a4fac14e807f04ea13ec0338077004101ce115861f0f5a040c0399253039101ce01682b5049a004c30f829d00fe4d7c2758551016a28ea01dc8b50391009e0ac82fe800f004c00382ff267a1dac8f1926f0391001e00380cf05fd001e003801311060722009c01300e6052c14881c3034602b40b081d7005a009c06b8067259a0db40ce4027815a0584016829103ae070c039814b01461dfc38487810e7e06fc01d85bf284a067401e8103004e072c01484eb17de0a22056c1c300e6052c051877f0e121b040df81a30486170414593f309d64b3401480d7051213b4291819d0396017c0e282808147) (ReplayFast.packedGroup 5 0x7ca009c015003e0adc06d82cb012601440e784ed27a9000e00d802107aa005415b80190046177400f818d271e1e043bf877d0e7e1b04928800301b60b2c0498051284a029a001c5dd002a0adc00083ab0042007c00d807903e6080c9148599050a0714017805f007a00742f784e90056004c17b882f0005009600d8021125e064407f83d5002a0adc00082bb0032008c2ee814d079616f46758025271e0b743be814325024e2c993804d011a0244015801301ea010c41781ad00ad009615b801f040e006c00a82b7004200641ea80230b7a33ac00f938b0ee61dac39f8733004a148463d887f162d009600f82b701b60b2c04985968047007c15b8023034230242de82010f9e30d49688c230eae3052011c015003e0adc2eb938f0f021df49408023039a02c40f692d1248a036c0a4832d012601ea011c06b2715006615b801f00c207bc1a5802327161dac8f1802500322d8a012c5bd0876092c0ea8ada80472e744098b5e8043025c00dc029000a24b200bc25502f1004e05980cb0191003e15282a901d1000601180370002007c01080bf002607a43d785bd0036153c9678c990ed6003c676832f021e180c1658016801f02fc00f81e90b7a006c64c800f1881006e0138025003e006a013c023006e004c05f802508760004154801f27161dac60d80210f5e153c165801f004202fc3d7832f002e180c07c4025817e008401185bd0286300416e800105760d2a011c17b000a0042010c01f017e07a40108c9923ae321c63881e1131d00868eb801b817e07a415487b3004a4e2a007c24b0da6096c087400d801e003430482b70796006c00980b702a6555c019840c80370acc004400f801a003a00bc1e9002e0aa437b4017809230e412586f6801b025c004400b805a0042004c0290012005c00f847d0021002600b801b0b92007c00580090e7607042eb8001035e15a431087810dfe00344c8933523ae06aa006c2b50019006e00b801f0052008200bc01f00120adc102400d8036002600680090052005c30f847d007d003600680270012049c30f80232a4a2552011c0090c3e08743be8023042d009e013800d0872120400482b70c3e008623d8010801b003400bc2b70012187c010400d801a005a010c21d024e18943be8be504bd005e0348551001230fc4df400d80120004398877d1a82003410e8017020a0ad44c88063020600844c28a29257227c2010c10b02e2002200bc0090e621df494085c523e24b3c09d400d801210ec48389848013007c0068a370b7a005c5168029004226249aa87710eea1afc38680310bde00d408280f70012017201ac2910ba60c9413f40318016)) (q (ReplayFast.packedGroup 3 0x2c9a485d3000623cc15980970ce64ddc000801f0322016c15d800d029e01e406183c7243209cc1de81e5080201c4120803d00320fc40358207001e001a008c0210021002e00a800a800b00a40028011002a0adc00182b301360aec1464003803608bc00d8003012e0042001c00326ee00843618021002605940b990a28027008478081671e7d000e010801f056e24bc15d80190006004c0cc8c5b180a119c03440138026005c65892650efa4a049cd8b12802f0bf4409855116a5004e0cb81bd0ad6080406393328007006c010892f0322047c07f82bb00320adc1ea814d003e008c0128003040210ec1258013002e) (ReplayFast.packedGroup 0 0x240148011000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27112 : (runProg 6 (evenMask 217) (s27112,get4 s27112 0) p27112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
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
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h56 h64 h77 h78 h86 h91 h95 h96 h103 h106 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u94 := (R u128 (R u96 (R u95 Z1636 95) 96) 128)
  have u92 := (R u128 (R u96 (R u95 Z1639 95) 96) 128)
  have u88 := (R u128 (R u96 (R u95 Z1641 95) 96) 128)
  have u80 := (R u128 (R u96 (R u95 Z1642 95) 96) 128)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27112 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4118,(R Z7132 u94 94),(R u1 Z4 1)⟩,⟨(R u53 Z1038 53),(R Z4874 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2225,(R Z5424 u91 91),Z2225,Z2225⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6306 u80 80) u92 92),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z168 68),Z4374,(R Z7315 u77 77),(R u68 Z168 68)⟩,⟨(R Z1363 u31 31),(R (R Z4963 u91 91) u124 124),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2454,(R Z5556 u124 124),Z2454,Z2454⟩,⟨Z3424,(R Z6548 u94 94),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z421 65),(R Z4660 u56 56),(R Z7474 u80 80),(R u65 Z421 65)⟩,⟨(R Z1817 u103 103),(R (R (R Z5099 u86 86) u91 91) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2698,(R Z5798 u56 56),Z2698,Z2698⟩,⟨Z3686,(R (R Z6776 u47 47) u77 77),Z3686,Z3686⟩⟩,⟨⟨Z710,(R (R Z4763 u78 78) u86 86),(R (R Z7691 u92 92) u94 94),Z710⟩,⟨Z2032,Z5278,Z2032,Z2032⟩,⟨(R u128 Z2899 128),Z6022,(R u128 Z2899 128),(R u128 Z2899 128)⟩,⟨Z3884,(R (R Z6935 u80 80) u92 92),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4178 u86 86) u124 124),(R Z7183 u77 77),(R u65 Z24 65)⟩,⟨Z1097,(R (R Z4891 u78 78) u124 124),Z1097,Z1097⟩,⟨Z2259,(R (R Z5462 u91 91) u103 103),Z2259,Z2259⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6361 u94 94),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z214 65),Z4488,(R (R (R Z7358 u46 46) u77 77) u94 94),(R u65 Z214 65)⟩,⟨Z1506,(R (R Z5008 u56 56) u103 103),Z1506,Z1506⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5577 u56 56),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3493,(R Z6620 u47 47),Z3493,Z3493⟩⟩,⟨⟨Z512,Z4686,(R Z7514 u92 92),Z512⟩,⟨(R u68 Z1857 68),(R Z5136 u86 86),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2731 53),(R Z5834 u56 56),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3737,Z6800,Z3737,Z3737⟩⟩,⟨⟨(R u1 Z814 1),(R Z4792 u78 78),(R Z7746 u94 94),(R u1 Z814 1)⟩,⟨Z2083,(R Z5320 u91 91),Z2083,Z2083⟩,⟨(R u121 Z2932 121),(R Z6110 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨(R Z3987 u78 78),(R (R Z6979 u47 47) u88 88),(R Z3987 u78 78),(R Z3987 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4250,Z7221,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1235,(R Z4907 u86 86),Z1235,Z1235⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z5493 u91 91),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3317,Z6430,Z3317,Z3317⟩⟩,⟨⟨Z301,(R Z4528 u103 103),(R (R Z7401 u80 80) u94 94),Z301⟩,⟨(R u95 Z1593 95),(R Z5043 u56 56),(R u95 Z1593 95),(R u95 Z1593 95)⟩,⟨Z2602,Z5678,Z2602,Z2602⟩,⟨Z3575,Z6682,Z3575,Z3575⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4712 u56 56) u124 124),(R Z7586 u92 92),(R u4 Z557 4)⟩,⟨(R u117 Z1914 117),(R Z5181 u86 86),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2750 117),(R Z5853 u56 56),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3792,(R Z6846 u94 94),Z3792,Z3792⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z4811 u78 78) u91 91),(R Z7824 u47 47),(R Z915 u86 86)⟩,⟨(R u106 Z2167 106),(R Z5366 u103 103),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2950 57),Z6178,(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨(R Z4024 u78 78),(R Z7043 u94 94),(R Z4024 u78 78),(R Z4024 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4309,(R Z7280 u47 47),(R u4 Z149 4)⟩,⟨Z1302,Z4932,Z1302,Z1302⟩,⟨(R u106 Z2391 106),Z5523,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3375,(R Z6486 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z341 4),(R Z4610 u124 124),(R (R Z7436 u80 80) u92 92),(R u4 Z341 4)⟩,⟨Z1744,(R Z5076 u86 86),Z1744,Z1744⟩,⟨Z2660,(R Z5724 u103 103),Z2660,Z2660⟩,⟨Z3632,(R Z6745 u47 47),Z3632,Z3632⟩⟩,⟨⟨Z624,(R Z4742 u78 78),(R (R Z7644 u88 88) u94 94),Z624⟩,⟨Z1963,(R Z5220 u91 91),Z1963,Z1963⟩,⟨Z2806,(R Z5914 u94 94),Z2806,Z2806⟩,⟨Z3859,(R Z6905 u88 88),Z3859,Z3859⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4845 u56 56) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u106 Z2186 106),Z5401,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z3011 57),(R (R Z6250 u77 77) u92 92),(R u57 Z3011 57),(R u57 Z3011 57)⟩,⟨(R Z4047 u78 78),(R Z7076 u80 80),(R Z4047 u78 78),(R Z4047 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4126 u86 86),(R Z7154 u46 46),(R u1 Z10 1)⟩,⟨(R u117 Z1064 117),(R Z4878 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2232,(R Z5430 u91 91),Z2232,Z2232⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z6312 u80 80) u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z172 68),Z4390,(R (R Z7328 u46 46) u77 77),(R u68 Z172 68)⟩,⟨Z1397,Z4971,Z1397,Z1397⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5561,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3441,(R (R Z6553 u46 46) u94 94),Z3441,Z3441⟩⟩,⟨⟨(R Z436 u77 77),(R Z4664 u124 124),(R (R Z7479 u46 46) u80 80),(R Z436 u77 77)⟩,⟨(R u4 Z1827 4),(R (R Z5104 u86 86) u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2713 u124 124),(R Z5812 u56 56),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3696,(R (R Z6781 u80 80) u88 88),Z3696,Z3696⟩⟩,⟨⟨(R u95 Z748 95),(R (R Z4767 u78 78) u86 86),(R (R Z7695 u92 92) u94 94),(R u95 Z748 95)⟩,⟨(R Z2056 u56 56),Z5291,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2916 57),(R Z6044 u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3907,(R Z6941 u80 80),Z3907,Z3907⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4190,(R (R Z7190 u80 80) u88 88),(R u65 Z28 65)⟩,⟨Z1129,(R (R Z4895 u78 78) u124 124),Z1129,Z1129⟩,⟨Z2267,(R (R Z5477 u56 56) u91 91),Z2267,Z2267⟩,⟨(R (R Z3237 u31 31) u47 47),Z6377,(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨Z248,(R Z4498 u56 56),(R Z7371 u77 77),Z248⟩,⟨Z1510,Z5021,Z1510,Z1510⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5581 u56 56) u124 124),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3503,(R Z6638 u46 46),Z3503,Z3503⟩⟩,⟨⟨Z520,Z4691,(R Z7525 u94 94),Z520⟩,⟨(R u68 Z1863 68),(R Z5158 u86 86),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2737 117),(R Z5839 u56 56),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3756,Z6812,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4796 u78 78) u124 124),(R (R Z7756 u47 47) u94 94),(R u65 Z849 65)⟩,⟨(R u57 Z2102 57),Z5334,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2937 121),(R Z6130 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R Z3996 u78 78),(R Z6996 u94 94),(R Z3996 u78 78),(R Z3996 u78 78)⟩⟩⟩,⟨⟨⟨Z88,(R Z4269 u103 103),(R Z7236 u88 88),Z88⟩,⟨(R u57 Z1245 57),(R Z4913 u86 86),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2342,(R Z5498 u91 91),Z2342,Z2342⟩,⟨Z3331,(R (R Z6450 u88 88) u92 92),Z3331,Z3331⟩⟩,⟨⟨Z306,(R (R Z4538 u56 56) u103 103),(R Z7418 u80 80),Z306⟩,⟨(R u1 Z1663 1),(R (R Z5051 u56 56) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,(R Z5689 u56 56),Z2610,Z2610⟩,⟨Z3585,(R Z6702 u47 47),Z3585,Z3585⟩⟩,⟨⟨(R u4 Z564 4),(R Z4720 u56 56),(R (R Z7594 u47 47) u94 94),(R u4 Z564 4)⟩,⟨Z1931,(R Z5186 u86 86),Z1931,Z1931⟩,⟨(R u53 Z2758 53),(R Z5861 u124 124),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3799,(R Z6870 u46 46),Z3799,Z3799⟩⟩,⟨⟨Z935,(R Z4817 u78 78),(R Z7834 u47 47),Z935⟩,⟨(R u106 Z2174 106),(R Z5372 u103 103),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2977 121),(R Z6194 u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩,⟨(R Z4029 u78 78),(R (R Z7058 u77 77) u94 94),(R Z4029 u78 78),(R Z4029 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4322 u91 91),(R Z7290 u47 47),(R u4 Z154 4)⟩,⟨Z1312,Z4936,Z1312,Z1312⟩,⟨Z2431,(R Z5529 u124 124),Z2431,Z2431⟩,⟨Z3384,(R Z6502 u92 92),Z3384,Z3384⟩⟩,⟨⟨(R u4 Z351 4),Z4626,(R (R Z7445 u80 80) u94 94),(R u4 Z351 4)⟩,⟨Z1765,(R (R Z5084 u56 56) u86 86),Z1765,Z1765⟩,⟨Z2665,(R (R Z5735 u103 103) u124 124),Z2665,Z2665⟩,⟨Z3641,Z6756,Z3641,Z3641⟩⟩,⟨⟨Z657,(R Z4749 u78 78),(R (R (R Z7648 u46 46) u88 88) u94 94),Z657⟩,⟨Z1969,Z5226,Z1969,Z1969⟩,⟨(R u53 Z2820 53),Z5974,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3868,Z6910,Z3868,Z3868⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4852 u78 78) u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2198,(R Z5408 u56 56),Z2198,Z2198⟩,⟨(R u57 Z3015 57),(R Z6262 u77 77),(R u57 Z3015 57),(R u57 Z3015 57)⟩,⟨(R Z4064 u91 91),(R Z7080 u80 80),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4146 u86 86) u103 103),(R Z7164 u47 47),(R u1 Z14 1)⟩,⟨(R Z1070 u86 86),(R Z4882 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2237,(R (R Z5450 u56 56) u91 91),Z2237,Z2237⟩,⟨(R Z3180 u64 64),(R Z6330 u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4410 u124 124),(R (R (R Z7339 u46 46) u77 77) u88 88),(R u1 Z176 1)⟩,⟨Z1447,(R Z4976 u124 124),Z1447,Z1447⟩,⟨(R u128 Z2486 128),Z5567,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3465,(R (R Z6558 u47 47) u94 94),Z3465,Z3465⟩⟩,⟨⟨(R Z462 u42 42),Z4670,(R (R Z7486 u47 47) u80 80),(R Z462 u42 42)⟩,⟨(R u4 Z1834 4),(R (R Z5111 u56 56) u86 86),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2718 u124 124),(R Z5819 u56 56),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3725,(R Z6787 u80 80),Z3725,Z3725⟩⟩,⟨⟨(R (R Z753 u77 77) u80 80),(R (R Z4781 u78 78) u124 124),(R (R Z7720 u47 47) u92 92),(R (R Z753 u77 77) u80 80)⟩,⟨Z2071,(R Z5303 u56 56),Z2071,Z2071⟩,⟨(R u57 Z2921 57),Z6070,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3966,(R Z6949 u94 94),Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4210 u103 103),(R Z7197 u80 80),(R u65 Z32 65)⟩,⟨(R u95 Z1166 95),(R (R Z4899 u56 56) u78 78),(R u95 Z1166 95),(R u95 Z1166 95)⟩,⟨(R u106 Z2272 106),(R (R Z5484 u56 56) u91 91),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u128 Z3298 128),(R Z6390 u47 47),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨Z254,Z4506,(R (R Z7384 u46 46) u77 77),Z254⟩,⟨Z1520,Z5029,Z1520,Z1520⟩,⟨Z2560,(R Z5585 u124 124),Z2560,Z2560⟩,⟨Z3543,Z6654,Z3543,Z3543⟩⟩,⟨⟨Z541,(R Z4697 u124 124),Z7540,Z541⟩,⟨(R u53 Z1877 53),(R (R Z5168 u56 56) u86 86),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2741 117),(R Z5844 u124 124),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3763,(R (R Z6829 u92 92) u94 94),Z3763,Z3763⟩⟩,⟨⟨Z882,(R (R Z4801 u78 78) u91 91),Z7797,Z882⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5339,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2941 121),Z6146,(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨(R (R Z4008 u78 78) u103 103),(R Z7024 u47 47),(R (R Z4008 u78 78) u103 103),(R (R Z4008 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4282,(R Z7251 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u121 Z1271 121),(R (R Z4917 u56 56) u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2347 u77 77),(R Z5502 u91 91),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3351,(R Z6462 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R Z329 u103 103),(R Z4546 u103 103),(R (R (R Z7423 u80 80) u88 88) u92 92),(R Z329 u103 103)⟩,⟨Z1706,(R Z5055 u124 124),Z1706,Z1706⟩,⟨Z2634,(R (R Z5702 u56 56) u124 124),Z2634,Z2634⟩,⟨Z3593,(R Z6721 u94 94),Z3593,Z3593⟩⟩,⟨⟨(R u68 Z587 68),(R Z4725 u124 124),(R Z7623 u46 46),(R u68 Z587 68)⟩,⟨(R Z1949 u46 46),(R (R Z5190 u86 86) u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2762 53),(R Z5865 u56 56),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3809,(R Z6886 u80 80),Z3809,Z3809⟩⟩,⟨⟨(R Z964 u91 91),(R Z4821 u78 78),(R (R Z7849 u46 46) u47 47),(R Z964 u91 91)⟩,⟨(R u106 Z2178 106),Z5390,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2981 121),Z6210,(R u121 Z2981 121),(R u121 Z2981 121)⟩,⟨(R (R Z4039 u78 78) u124 124),(R (R Z7065 u47 47) u77 77),(R (R Z4039 u78 78) u124 124),(R (R Z4039 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4343 u91 91),(R (R Z7299 u77 77) u80 80),(R u68 Z160 68)⟩,⟨Z1334,(R Z4949 u124 124),Z1334,Z1334⟩,⟨Z2443,(R Z5535 u103 103),Z2443,Z2443⟩,⟨Z3390,(R (R Z6518 u46 46) u92 92),Z3390,Z3390⟩⟩,⟨⟨(R u68 Z367 68),Z4642,(R (R (R Z7449 u46 46) u80 80) u94 94),(R u68 Z367 68)⟩,⟨Z1788,(R (R Z5088 u86 86) u91 91),Z1788,Z1788⟩,⟨Z2674,(R (R (R Z5747 u56 56) u103 103) u124 124),Z2674,Z2674⟩,⟨Z3647,(R Z6766 u77 77),Z3647,Z3647⟩⟩,⟨⟨Z664,(R (R (R Z4753 u78 78) u86 86) u91 91),(R Z7665 u88 88),Z664⟩,⟨Z1973,(R Z5231 u56 56),Z1973,Z1973⟩,⟨(R u117 Z2834 117),(R Z5990 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3876,(R (R Z6921 u77 77) u92 92),Z3876,Z3876⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4856 u78 78) u103 103) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2215 u47 47),(R Z5413 u56 56),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3050 u91 91) u124 124),(R (R Z6280 u46 46) u77 77),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩,⟨Z4088,Z7089,Z4088,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4169 u86 86),(R (R Z7177 u77 77) u92 92),(R u65 Z20 65)⟩,⟨Z1090,(R (R Z4886 u78 78) u124 124),Z1090,Z1090⟩,⟨Z2241,(R (R Z5456 u91 91) u103 103),Z2241,Z2241⟩,⟨(R u128 Z3196 128),(R (R Z6340 u47 47) u80 80),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4470 u103 103),(R (R Z7348 u77 77) u92 92),(R u65 Z202 65)⟩,⟨Z1472,Z4995,Z1472,Z1472⟩,⟨(R u128 Z2494 128),Z5571,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3472,Z6606,Z3472,Z3472⟩⟩,⟨⟨(R u106 Z476 106),(R Z4678 u56 56),(R (R Z7508 u46 46) u88 88),(R u106 Z476 106)⟩,⟨(R u68 Z1848 68),(R Z5129 u86 86),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2725 53),Z5826,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3730,(R Z6791 u80 80),Z3730,Z3730⟩⟩,⟨⟨Z780,(R Z4785 u78 78),(R (R Z7730 u47 47) u92 92),Z780⟩,⟨(R Z2079 u103 103),(R Z5309 u56 56),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2928 57),(R Z6086 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R (R Z3978 u78 78) u86 86),(R (R Z6972 u88 88) u94 94),(R (R Z3978 u78 78) u86 86),(R (R Z3978 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4233,Z7202,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1178 u88 88),(R Z4903 u78 78),(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z2295,(R Z5489 u91 91),Z2295,Z2295⟩,⟨(R u128 (R u96 Z3305 96) 128),(R Z6409 u94 94),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4518 u103 103),(R (R (R Z7392 u46 46) u47 47) u77 77),(R (R Z279 u78 78) u86 86)⟩,⟨(R u96 (R u95 Z1583 95) 96),(R Z5038 u56 56),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨Z2585,(R Z5662 u103 103),Z2585,Z2585⟩,⟨Z3548,Z6666,Z3548,Z3548⟩⟩,⟨⟨(R u4 Z548 4),Z4705,(R (R Z7568 u88 88) u94 94),(R u4 Z548 4)⟩,⟨(R u53 Z1891 53),(R Z5176 u86 86),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2745 117),(R Z5849 u56 56),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3784,(R Z6842 u94 94),Z3784,Z3784⟩⟩,⟨⟨Z899,(R (R Z4806 u78 78) u91 91),Z7806,Z899⟩,⟨(R u121 Z2126 121),(R Z5360 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2945 121),Z6162,(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨(R Z4019 u78 78),(R Z7034 u47 47),(R Z4019 u78 78),(R Z4019 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4302 u124 124),Z7265,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1288,(R Z4922 u91 91),Z1288,Z1288⟩,⟨(R u106 Z2380 106),(R (R Z5506 u91 91) u124 124),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3357,(R Z6471 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z334,Z4590,(R (R (R Z7430 u46 46) u80 80) u88 88),Z334⟩,⟨(R Z1734 u42 42),(R Z5071 u86 86),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2647,(R Z5706 u124 124),Z2647,Z2647⟩,⟨Z3601,Z6734,Z3601,Z3601⟩⟩,⟨⟨Z609,Z4732,(R (R Z7635 u88 88) u92 92),Z609⟩,⟨Z1957,Z5207,Z1957,Z1957⟩,⟨(R u117 Z2782 117),(R (R Z5869 u56 56) u124 124),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3835,(R Z6898 u47 47),Z3835,Z3835⟩⟩,⟨⟨(R Z969 u91 91),(R Z4825 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u106 Z2182 106),Z5395,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3001 57),(R Z6224 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩,⟨(R Z4043 u78 78),(R (R Z7070 u80 80) u88 88),(R Z4043 u78 78),(R Z4043 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4358 u91 91) u124 124),(R (R (R Z7304 u47 47) u77 77) u80 80),(R u68 Z164 68)⟩,⟨(R Z1338 u92 92),(R Z4954 u91 91),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2450,(R Z5540 u103 103),Z2450,Z2450⟩,⟨Z3417,(R Z6541 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z389 1),Z4654,(R Z7463 u80 80),(R u1 Z389 1)⟩,⟨(R Z1813 u103 103),(R (R Z5094 u86 86) u91 91),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2690,(R (R Z5751 u103 103) u124 124),Z2690,Z2690⟩,⟨Z3674,(R Z6771 u77 77),Z3674,Z3674⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4759 u78 78) u86 86),(R (R Z7675 u47 47) u88 88),(R Z677 u46 46)⟩,⟨Z1984,Z5249,Z1984,Z1984⟩,⟨(R u117 Z2847 117),Z6010,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3880,(R Z6927 u77 77),Z3880,Z3880⟩⟩,⟨⟨Z1023,(R Z4869 u78 78),Z1023,Z1023⟩,⟨Z2221,(R Z5419 u91 91),Z2221,Z2221⟩,⟨(R Z3074 u64 64),(R Z6298 u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩,⟨(R Z4108 u56 56),(R Z7112 u88 88),(R Z4108 u56 56),(R Z4108 u56 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4120,(R (R Z7133 u46 46) u94 94),(R u1 Z5 1)⟩,⟨(R u53 Z1041 53),(R Z4875 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2226,(R (R Z5427 u56 56) u91 91),Z2226,Z2226⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6308 u80 80) u92 92),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z169 68),(R Z4378 u103 103),(R (R Z7322 u77 77) u94 94),(R u68 Z169 68)⟩,⟨(R Z1364 u31 31),(R Z4964 u91 91),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2472,Z5557,Z2472,Z2472⟩,⟨Z3425,(R Z6549 u94 94),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z422 65),(R Z4661 u124 124),(R (R Z7475 u46 46) u80 80),(R u65 Z422 65)⟩,⟨Z1818,(R (R Z5100 u86 86) u91 91),Z1818,Z1818⟩,⟨Z2699,(R Z5799 u124 124),Z2699,Z2699⟩,⟨Z3690,(R Z6777 u77 77),Z3690,Z3690⟩⟩,⟨⟨Z716,(R (R (R Z4764 u56 56) u78 78) u86 86),(R (R Z7692 u92 92) u94 94),Z716⟩,⟨Z2045,Z5285,Z2045,Z2045⟩,⟨(R u128 Z2902 128),Z6034,(R u128 Z2902 128),(R u128 Z2902 128)⟩,⟨Z3885,(R (R Z6936 u80 80) u94 94),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4182 u86 86),(R (R Z7184 u46 46) u77 77),(R u65 Z25 65)⟩,⟨Z1098,(R Z4892 u78 78),Z1098,Z1098⟩,⟨Z2261,(R (R Z5463 u91 91) u103 103),Z2261,Z2261⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z6362 u94 94),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R Z225 u77 77),Z4490,(R (R (R Z7359 u47 47) u77 77) u94 94),(R Z225 u77 77)⟩,⟨Z1507,(R (R Z5009 u103 103) u124 124),Z1507,Z1507⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5578 u124 124),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3495,Z6622,Z3495,Z3495⟩⟩,⟨⟨Z514,Z4688,(R Z7516 u92 92),Z514⟩,⟨(R u68 Z1859 68),(R (R (R Z5144 u56 56) u86 86) u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),(R Z5835 u124 124),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3738,(R Z6802 u46 46),Z3738,Z3738⟩⟩,⟨⟨(R u65 Z840 65),(R Z4793 u78 78),(R (R Z7750 u46 46) u94 94),(R u65 Z840 65)⟩,⟨(R u57 Z2095 57),(R (R Z5324 u91 91) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2933 121),Z6114,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨(R Z3988 u78 78),(R (R Z6988 u46 46) u92 92),(R Z3988 u78 78),(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4254 u91 91),(R (R Z7227 u88 88) u92 92),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u57 Z1239 57),(R Z4909 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2320 u46 46),(R (R Z5495 u56 56) u91 91),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3319,(R Z6434 u46 46),Z3319,Z3319⟩⟩,⟨⟨Z302,(R Z4530 u103 103),(R Z7403 u80 80),Z302⟩,⟨(R u95 Z1595 95),Z5045,(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨Z2607,Z5679,Z2607,Z2607⟩,⟨Z3579,(R (R Z6690 u46 46) u47 47),Z3579,Z3579⟩⟩,⟨⟨(R u4 Z560 4),(R Z4714 u56 56),(R Z7591 u94 94),(R u4 Z560 4)⟩,⟨(R u117 Z1917 117),(R Z5182 u86 86),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2751 117),Z5856,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3793,Z6858,Z3793,Z3793⟩⟩,⟨⟨(R Z916 u86 86),(R (R Z4812 u78 78) u91 91),Z7825,(R Z916 u86 86)⟩,⟨(R u106 Z2169 106),(R (R Z5369 u56 56) u103 103),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2951 57),Z6182,(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨(R Z4025 u78 78),(R (R Z7053 u77 77) u80 80),(R Z4025 u78 78),(R Z4025 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4310,(R Z7283 u46 46),(R u4 Z150 4)⟩,⟨Z1305,(R Z4933 u56 56),Z1305,Z1305⟩,⟨(R Z2398 u78 78),Z5525,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3376,(R (R Z6493 u92 92) u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u4 Z345 4),Z4614,(R (R Z7439 u80 80) u92 92),(R u4 Z345 4)⟩,⟨(R u106 Z1746 106),(R (R Z5077 u86 86) u103 103),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2661,(R (R Z5728 u56 56) u103 103),Z2661,Z2661⟩,⟨Z3633,(R Z6748 u77 77),Z3633,Z3633⟩⟩,⟨⟨Z653,(R Z4744 u78 78),(R (R Z7645 u88 88) u94 94),Z653⟩,⟨Z1965,(R Z5221 u91 91),Z1965,Z1965⟩,⟨(R u53 Z2817 53),Z5958,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3860,(R Z6906 u92 92),Z3860,Z3860⟩⟩,⟨⟨(R u4 Z980 4),(R Z4847 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u106 Z2187 106),Z5402,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z3012 57),(R (R Z6253 u77 77) u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩,⟨(R Z4048 u78 78),(R Z7077 u80 80),(R Z4048 u78 78),(R Z4048 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4130 u86 86) u91 91),(R Z7159 u46 46),(R u1 Z11 1)⟩,⟨(R u117 Z1065 117),(R (R Z4879 u56 56) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2233,(R (R Z5443 u91 91) u103 103),Z2233,Z2233⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6318 u80 80),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z173 68),Z4398,(R (R (R Z7333 u77 77) u88 88) u94 94),(R u68 Z173 68)⟩,⟨Z1398,Z4972,Z1398,Z1398⟩,⟨Z2481,(R Z5562 u56 56),Z2481,Z2481⟩,⟨Z3445,(R (R Z6554 u46 46) u94 94),Z3445,Z3445⟩⟩,⟨⟨Z440,Z4665,(R (R Z7480 u47 47) u80 80),Z440⟩,⟨(R u4 Z1828 4),(R Z5108 u86 86),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2714 u124 124),(R Z5813 u56 56),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3718,(R (R Z6782 u80 80) u92 92),Z3718,Z3718⟩⟩,⟨⟨Z749,(R Z4768 u78 78),(R (R Z7708 u46 46) u92 92),Z749⟩,⟨Z2067,(R Z5294 u56 56),Z2067,Z2067⟩,⟨(R u57 Z2917 57),(R Z6054 u88 88),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3926,(R (R Z6942 u46 46) u80 80),Z3926,Z3926⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4194 u91 91),(R (R Z7191 u80 80) u92 92),(R u65 Z29 65)⟩,⟨Z1135,(R Z4896 u78 78),Z1135,Z1135⟩,⟨(R Z2268 u42 42),(R (R Z5478 u91 91) u124 124),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u128 (R u95 Z3247 95) 128),Z6378,(R u128 (R u95 Z3247 95) 128),(R u128 (R u95 Z3247 95) 128)⟩⟩,⟨⟨Z249,(R Z4500 u56 56),(R Z7372 u77 77),Z249⟩,⟨Z1517,Z5022,Z1517,Z1517⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5582 u56 56),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3505,(R Z6642 u47 47),Z3505,Z3505⟩⟩,⟨⟨Z523,Z4692,(R Z7526 u94 94),Z523⟩,⟨(R u68 Z1864 68),(R Z5163 u86 86),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2738 117),(R Z5840 u124 124),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3758,(R (R Z6819 u88 88) u94 94),Z3758,Z3758⟩⟩,⟨⟨(R u65 Z851 65),(R Z4797 u78 78),(R (R Z7759 u46 46) u94 94),(R u65 Z851 65)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5336 u56 56),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2938 121),(R Z6132 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨(R Z4004 u78 78),(R (R Z6997 u46 46) u94 94),(R Z4004 u78 78),(R Z4004 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4270 u103 103),(R Z7243 u92 92),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u57 Z1248 57),(R Z4914 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2344 u77 77),(R (R Z5499 u56 56) u91 91),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3337,(R (R Z6453 u88 88) u94 94),Z3337,Z3337⟩⟩,⟨⟨Z309,(R (R Z4539 u56 56) u103 103),(R (R Z7419 u46 46) u80 80),Z309⟩,⟨Z1680,(R Z5052 u56 56),Z1680,Z1680⟩,⟨Z2611,Z5692,Z2611,Z2611⟩,⟨Z3586,(R Z6716 u80 80),Z3586,Z3586⟩⟩,⟨⟨(R u4 Z566 4),(R Z4721 u124 124),Z7606,(R u4 Z566 4)⟩,⟨Z1937,(R (R (R Z5187 u56 56) u86 86) u124 124),Z1937,Z1937⟩,⟨(R u53 Z2759 53),Z5862,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3801,(R (R Z6878 u46 46) u47 47),Z3801,Z3801⟩⟩,⟨⟨Z938,(R Z4818 u78 78),Z7835,Z938⟩,⟨(R u106 Z2175 106),(R Z5387 u124 124),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6196 u94 94),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,⟨(R Z4032 u78 78),(R Z7062 u77 77),(R Z4032 u78 78),(R Z4032 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4326 u91 91) u103 103),(R (R (R Z7295 u77 77) u80 80) u88 88),(R u4 Z156 4)⟩,⟨Z1313,(R Z4941 u103 103),Z1313,Z1313⟩,⟨Z2434,Z5530,Z2434,Z2434⟩,⟨Z3385,(R Z6506 u92 92),Z3385,Z3385⟩⟩,⟨⟨(R u4 Z352 4),Z4629,(R (R Z7446 u80 80) u94 94),(R u4 Z352 4)⟩,⟨Z1770,(R (R Z5085 u86 86) u124 124),Z1770,Z1770⟩,⟨Z2666,(R Z5736 u103 103),Z2666,Z2666⟩,⟨Z3642,(R Z6761 u47 47),Z3642,Z3642⟩⟩,⟨⟨Z658,(R Z4750 u78 78),(R (R (R Z7649 u47 47) u88 88) u94 94),Z658⟩,⟨Z1970,Z5227,Z1970,Z1970⟩,⟨(R u53 Z2821 53),(R Z5982 u88 88),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3873,(R Z6913 u46 46),Z3873,Z3873⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4853 u78 78) u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2210 u47 47),Z5410,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3036 121),(R Z6270 u77 77),(R u121 Z3036 121),(R u121 Z3036 121)⟩,⟨Z4068,(R Z7084 u92 92),Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4158 u86 86),(R (R Z7167 u46 46) u47 47),(R u1 Z15 1)⟩,⟨Z1082,(R Z4883 u78 78),Z1082,Z1082⟩,⟨Z2238,(R Z5452 u91 91),Z2238,Z2238⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z6334 u46 46) u80 80),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z180 1),Z4414,(R (R (R Z7340 u47 47) u77 77) u88 88),(R u1 Z180 1)⟩,⟨(R Z1469 u31 31),Z4977,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u128 Z2488 128),(R Z5568 u56 56),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3469,(R Z6561 u94 94),Z3469,Z3469⟩⟩,⟨⟨(R Z464 u42 42),Z4671,(R (R Z7501 u88 88) u92 92),(R Z464 u42 42)⟩,⟨(R u4 Z1836 4),(R (R Z5112 u86 86) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2721 53),(R Z5820 u124 124),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3726,(R Z6788 u80 80),Z3726,Z3726⟩⟩,⟨⟨Z762,(R Z4782 u78 78),(R (R Z7723 u46 46) u92 92),Z762⟩,⟨Z2072,Z5306,Z2072,Z2072⟩,⟨(R u57 Z2922 57),Z6074,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3970,Z6953,Z3970,Z3970⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4222,(R (R Z7198 u46 46) u80 80),(R u65 Z33 65)⟩,⟨(R u95 Z1169 95),(R (R Z4900 u56 56) u78 78),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨(R u106 Z2279 106),(R Z5486 u91 91),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u128 (R u96 Z3299 96) 128),Z6394,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨Z258,Z4508,(R (R Z7385 u47 47) u77 77),Z258⟩,⟨(R Z1524 u32 32),(R Z5032 u56 56),(R Z1524 u32 32),(R Z1524 u32 32)⟩,⟨Z2576,Z5586,Z2576,Z2576⟩,⟨Z3545,(R Z6658 u46 46),Z3545,Z3545⟩⟩,⟨⟨(R Z543 u91 91),(R Z4699 u124 124),Z7541,(R Z543 u91 91)⟩,⟨(R u53 Z1879 53),(R Z5170 u86 86),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2742 117),Z5846,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3775,(R Z6831 u92 92),Z3775,Z3775⟩⟩,⟨⟨Z885,(R (R (R Z4802 u78 78) u91 91) u103 103),Z7798,Z885⟩,⟨(R u121 Z2121 121),(R Z5352 u103 103),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2942 121),Z6150,(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨(R Z4015 u78 78),(R Z7027 u46 46),(R Z4015 u78 78),(R Z4015 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4286,(R Z7252 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 Z1279 121),(R (R Z4918 u86 86) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2375 106),(R (R (R Z5503 u56 56) u91 91) u124 124),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3352,(R Z6466 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R Z330 u103 103),(R Z4548 u103 103),(R (R (R Z7424 u80 80) u88 88) u94 94),(R Z330 u103 103)⟩,⟨Z1712,Z5056,Z1712,Z1712⟩,⟨Z2635,(R Z5703 u56 56),Z2635,Z2635⟩,⟨Z3594,(R Z6728 u47 47),Z3594,Z3594⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z4726 u124 124),(R (R Z7627 u46 46) u47 47),(R (R Z595 u80 80) u92 92)⟩,⟨Z1951,(R (R Z5191 u86 86) u124 124),Z1951,Z1951⟩,⟨(R u53 Z2763 53),(R Z5866 u124 124),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3823,(R Z6891 u94 94),Z3823,Z3823⟩⟩,⟨⟨Z966,(R (R Z4822 u56 56) u78 78),Z966,Z966⟩,⟨(R u106 Z2179 106),Z5391,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6214,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩,⟨(R (R Z4040 u78 78) u124 124),(R Z7066 u77 77),(R (R Z4040 u78 78) u124 124),(R (R Z4040 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4346 u91 91),(R (R Z7301 u77 77) u80 80),(R u68 Z161 68)⟩,⟨(R (R Z1335 u92 92) u94 94),Z4950,(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨Z2446,(R Z5537 u103 103),Z2446,Z2446⟩,⟨Z3412,(R Z6526 u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u68 Z373 68),Z4646,(R (R (R Z7450 u47 47) u80 80) u94 94),(R u68 Z373 68)⟩,⟨Z1789,(R (R Z5090 u86 86) u91 91),Z1789,Z1789⟩,⟨Z2675,(R (R Z5748 u56 56) u103 103),Z2675,Z2675⟩,⟨Z3651,(R (R Z6767 u77 77) u88 88),Z3651,Z3651⟩⟩,⟨⟨Z666,(R (R Z4754 u78 78) u86 86),(R (R Z7670 u47 47) u88 88),Z666⟩,⟨Z1974,(R Z5232 u124 124),Z1974,Z1974⟩,⟨(R u117 Z2836 117),(R Z5992 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3877,(R (R Z6922 u77 77) u94 94),Z3877,Z3877⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z4857 u78 78) u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2216,(R Z5415 u124 124),Z2216,Z2216⟩,⟨Z3068,(R (R Z6284 u47 47) u77 77),Z3068,Z3068⟩,⟨Z4101,(R Z7091 u46 46),Z4101,Z4101⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4170 u86 86),(R (R Z7178 u77 77) u94 94),(R u65 Z21 65)⟩,⟨Z1091,(R Z4887 u78 78),Z1091,Z1091⟩,⟨Z2242,(R (R Z5457 u91 91) u103 103),Z2242,Z2242⟩,⟨(R u128 Z3198 128),(R Z6342 u80 80),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4472 u103 103),(R (R (R Z7349 u46 46) u77 77) u92 92),(R u65 Z207 65)⟩,⟨(R Z1473 u31 31),(R Z4998 u56 56),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u128 Z2497 128),(R Z5573 u56 56),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3475,Z6610,Z3475,Z3475⟩⟩,⟨⟨(R u106 Z482 106),(R Z4681 u124 124),(R (R Z7509 u47 47) u88 88),(R u106 Z482 106)⟩,⟨(R u68 Z1851 68),(R Z5132 u86 86),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2726 53),(R Z5828 u56 56),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3732,(R Z6795 u92 92),Z3732,Z3732⟩⟩,⟨⟨(R Z781 u32 32),(R Z4787 u78 78),(R Z7742 u94 94),(R Z781 u32 32)⟩,⟨(R Z2080 u103 103),(R Z5310 u124 124),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z2929 57),(R Z6092 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨(R (R Z3980 u78 78) u86 86),(R Z6976 u88 88),(R (R Z3980 u78 78) u86 86),(R (R Z3980 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4238 u56 56),Z7207,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1203 u32 32),(R Z4904 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2313,(R (R Z5490 u56 56) u91 91),Z2313,Z2313⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z6410 u94 94),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4520 u103 103),(R Z7398 u80 80),(R (R Z280 u78 78) u86 86)⟩,⟨(R u96 (R u95 Z1587 95) 96),(R Z5039 u124 124),(R u96 (R u95 Z1587 95) 96),(R u96 (R u95 Z1587 95) 96)⟩,⟨Z2598,Z5672,Z2598,Z2598⟩,⟨Z3550,(R Z6674 u46 46),Z3550,Z3550⟩⟩,⟨⟨(R u4 Z551 4),Z4706,(R Z7576 u88 88),(R u4 Z551 4)⟩,⟨(R u117 Z1903 117),(R Z5177 u86 86),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2747 117),(R Z5850 u124 124),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3786,(R Z6843 u94 94),Z3786,Z3786⟩⟩,⟨⟨(R Z911 u86 86),(R (R Z4807 u78 78) u91 91),(R Z7809 u47 47),(R Z911 u86 86)⟩,⟨(R u121 Z2128 121),Z5361,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2946,(R Z6170 u77 77),Z2946,Z2946⟩,⟨(R Z4020 u78 78),(R Z7037 u77 77),(R Z4020 u78 78),(R Z4020 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4304 u124 124),Z7273,(R u4 Z143 4)⟩,⟨Z1289,Z4929,Z1289,Z1289⟩,⟨Z2382,(R (R Z5507 u91 91) u124 124),Z2382,Z2382⟩,⟨Z3359,(R Z6474 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z335 4),Z4594,(R (R (R Z7431 u47 47) u80 80) u88 88),(R u4 Z335 4)⟩,⟨(R Z1736 u42 42),(R Z5072 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2648,Z5707,Z2648,Z2648⟩,⟨Z3613,(R Z6738 u94 94),Z3613,Z3613⟩⟩,⟨⟨Z615,(R (R Z4733 u78 78) u86 86),(R (R (R Z7639 u46 46) u88 88) u92 92),Z615⟩,⟨Z1959,(R (R Z5211 u91 91) u103 103),Z1959,Z1959⟩,⟨(R u117 Z2784 117),(R (R Z5870 u56 56) u124 124),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3837,(R Z6901 u77 77),Z3837,Z3837⟩⟩,⟨⟨Z970,(R Z4840 u78 78),Z970,Z970⟩,⟨(R u106 Z2183 106),Z5396,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z3002 57),(R (R Z6234 u77 77) u80 80),(R u57 Z3002 57),(R u57 Z3002 57)⟩,⟨(R Z4044 u78 78),(R (R Z7071 u80 80) u92 92),(R Z4044 u78 78),(R Z4044 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4362 u91 91),(R (R Z7305 u77 77) u80 80),(R u68 Z165 68)⟩,⟨(R Z1339 u94 94),(R Z4958 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2451 u103 103),(R Z5541 u103 103),(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3418,(R Z6542 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u1 Z392 1),Z4656,(R (R Z7464 u46 46) u80 80),(R u1 Z392 1)⟩,⟨(R Z1814 u103 103),(R (R Z5095 u86 86) u91 91),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2691 u56 56),(R Z5752 u103 103),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3675,(R Z6773 u77 77),Z3675,Z3675⟩⟩,⟨⟨Z705,(R (R Z4760 u78 78) u86 86),(R (R Z7678 u46 46) u88 88),Z705⟩,⟨(R Z1998 u47 47),(R Z5254 u56 56),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u128 Z2890 128),(R Z6014 u46 46),(R u128 Z2890 128),(R u128 Z2890 128)⟩,⟨Z3881,(R (R Z6928 u46 46) u77 77),Z3881,Z3881⟩⟩,⟨⟨(R u53 Z1027 53),(R Z4871 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2222,(R (R Z5420 u91 91) u103 103),Z2222,Z2222⟩,⟨(R Z3075 u64 64),(R Z6300 u80 80),(R Z3075 u64 64),(R Z3075 u64 64)⟩,⟨(R Z4109 u124 124),(R (R Z7118 u92 92) u94 94),(R Z4109 u124 124),(R Z4109 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4122 u86 86),(R Z7135 u94 94),(R u1 Z8 1)⟩,⟨(R u53 Z1043 53),(R Z4876 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2228,(R (R Z5428 u91 91) u124 124),Z2228,Z2228⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6309 u80 80) u94 94),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4380 u103 103),(R Z7326 u77 77),(R u68 Z170 68)⟩,⟨(R Z1367 u31 31),(R Z4965 u91 91),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5558,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3427,(R Z6550 u94 94),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z427 65),(R Z4662 u124 124),(R (R Z7476 u47 47) u80 80),(R u65 Z427 65)⟩,⟨(R u4 Z1822 4),(R (R Z5101 u86 86) u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2704,(R Z5807 u56 56),Z2704,Z2704⟩,⟨Z3691,(R Z6779 u80 80),Z3691,Z3691⟩⟩,⟨⟨(R (R Z729 u31 31) u47 47),(R (R (R Z4765 u78 78) u86 86) u124 124),(R (R (R Z7693 u46 46) u92 92) u94 94),(R (R Z729 u31 31) u47 47)⟩,⟨(R Z2053 u56 56),(R Z5288 u56 56),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z2908 u88 88),(R Z6038 u77 77),(R Z2908 u88 88),(R Z2908 u88 88)⟩,⟨Z3886,(R Z6938 u80 80),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4184 u86 86),(R (R Z7185 u47 47) u77 77),(R u65 Z26 65)⟩,⟨Z1101,(R Z4893 u78 78),Z1101,Z1101⟩,⟨(R Z2264 u42 42),(R Z5474 u91 91),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),Z6370,(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z238,Z4493,(R (R Z7360 u77 77) u94 94),Z238⟩,⟨Z1508,(R Z5010 u103 103),Z1508,Z1508⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5579,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3498,Z6630,Z3498,Z3498⟩⟩,⟨⟨Z515,Z4689,(R (R Z7518 u46 46) u92 92),Z515⟩,⟨(R u68 Z1860 68),(R (R (R Z5145 u86 86) u103 103) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2735 53),(R Z5836 u124 124),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3739,(R Z6803 u47 47),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z843 65),(R Z4794 u78 78),(R Z7752 u94 94),(R u65 Z843 65)⟩,⟨(R u57 Z2097 57),(R Z5326 u91 91),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2934 121),(R Z6126 u92 92),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨(R (R Z3992 u78 78) u91 91),(R (R Z6989 u47 47) u92 92),(R (R Z3992 u78 78) u91 91),(R (R Z3992 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4258,(R (R Z7228 u88 88) u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u57 Z1242 57),(R (R Z4910 u86 86) u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2322,(R (R Z5496 u91 91) u124 124),Z2322,Z2322⟩,⟨Z3321,(R Z6440 u47 47),Z3321,Z3321⟩⟩,⟨⟨Z303,(R Z4533 u103 103),(R (R Z7412 u80 80) u92 92),Z303⟩,⟨(R u95 Z1599 95),(R Z5047 u56 56),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨Z2608,(R Z5683 u56 56),Z2608,Z2608⟩,⟨Z3582,(R (R Z6692 u46 46) u47 47),Z3582,Z3582⟩⟩,⟨⟨(R u4 Z561 4),(R Z4718 u56 56),(R Z7592 u94 94),(R u4 Z561 4)⟩,⟨(R Z1919 u103 103),(R (R Z5183 u56 56) u86 86),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2752 117),(R Z5858 u56 56),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3794,Z6861,Z3794,Z3794⟩⟩,⟨⟨Z917,(R Z4814 u78 78),(R (R Z7827 u46 46) u47 47),Z917⟩,⟨(R u106 Z2171 106),(R (R Z5370 u103 103) u124 124),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2953 57),(R Z6186 u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩,⟨(R Z4027 u78 78),(R (R Z7056 u77 77) u88 88),(R Z4027 u78 78),(R Z4027 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4311,(R Z7284 u47 47),(R u4 Z151 4)⟩,⟨Z1308,(R Z4934 u124 124),Z1308,Z1308⟩,⟨Z2428,Z5527,Z2428,Z2428⟩,⟨Z3378,(R (R Z6494 u92 92) u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u4 Z346 4),Z4616,(R (R (R Z7440 u46 46) u80 80) u92 92),(R u4 Z346 4)⟩,⟨(R u106 Z1755 106),(R Z5079 u86 86),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2662,(R Z5731 u103 103),Z2662,Z2662⟩,⟨Z3635,(R Z6749 u80 80),Z3635,Z3635⟩⟩,⟨⟨Z654,(R (R Z4747 u56 56) u78 78),(R (R Z7646 u88 88) u94 94),Z654⟩,⟨Z1966,Z5223,Z1966,Z1966⟩,⟨(R u53 Z2818 53),(R Z5966 u77 77),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3861,(R Z6907 u94 94),Z3861,Z3861⟩⟩,⟨⟨(R u4 Z982 4),(R Z4848 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u106 Z2188 106),(R Z5405 u124 124),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z3013 57),(R (R Z6254 u77 77) u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩,⟨(R Z4052 u86 86),(R (R Z7078 u46 46) u80 80),(R Z4052 u86 86),(R Z4052 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4134 u86 86),(R Z7160 u47 47),(R u1 Z12 1)⟩,⟨(R u117 Z1067 117),(R (R Z4880 u78 78) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2235,(R Z5445 u91 91),Z2235,Z2235⟩,⟨Z3158,(R Z6322 u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z174 68),(R Z4406 u56 56),(R (R Z7337 u77 77) u88 88),(R u68 Z174 68)⟩,⟨(R Z1415 u32 32),Z4974,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u128 Z2483 128),Z5564,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3456,(R (R Z6556 u46 46) u94 94),Z3456,Z3456⟩⟩,⟨⟨Z452,Z4666,(R Z7481 u80 80),Z452⟩,⟨(R u4 Z1831 4),(R Z5109 u86 86),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2716 u124 124),(R Z5814 u124 124),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3719,(R (R Z6783 u80 80) u94 94),Z3719,Z3719⟩⟩,⟨⟨(R u95 Z750 95),(R (R Z4773 u78 78) u103 103),(R (R Z7714 u46 46) u92 92),(R u95 Z750 95)⟩,⟨Z2068,(R Z5295 u124 124),Z2068,Z2068⟩,⟨(R u57 Z2918 57),(R Z6061 u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨(R Z3930 u103 103),(R (R Z6943 u47 47) u80 80),(R Z3930 u103 103),(R Z3930 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4198,(R (R Z7192 u80 80) u94 94),(R u65 Z30 65)⟩,⟨(R Z1153 u31 31),(R Z4897 u78 78),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u106 Z2269 106),(R Z5479 u91 91),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u128 Z3292 128),Z6382,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨Z250,(R Z4501 u124 124),(R (R Z7379 u46 46) u77 77),Z250⟩,⟨Z1518,(R Z5025 u56 56),Z1518,Z1518⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5583 u56 56),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3531,(R Z6644 u47 47),Z3531,Z3531⟩⟩,⟨⟨Z532,(R Z4693 u56 56),(R (R Z7528 u47 47) u94 94),Z532⟩,⟨Z1871,(R Z5164 u86 86),Z1871,Z1871⟩,⟨(R u117 Z2739 117),Z5842,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3759,(R Z6823 u88 88),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z854 65),(R Z4798 u78 78),(R (R Z7760 u47 47) u94 94),(R u65 Z854 65)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5337 u124 124),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2939 121),Z6138,(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨(R (R Z4006 u78 78) u103 103),(R (R Z6998 u47 47) u94 94),(R (R Z4006 u78 78) u103 103),(R (R Z4006 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4271 u103 103),(R (R Z7244 u46 46) u92 92),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u121 Z1268 121),(R Z4915 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2345 u77 77),(R (R Z5500 u91 91) u124 124),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3339,(R (R Z6454 u88 88) u94 94),Z3339,Z3339⟩⟩,⟨⟨Z321,(R (R Z4542 u103 103) u124 124),(R (R Z7420 u47 47) u80 80),Z321⟩,⟨(R u65 Z1689 65),(R Z5053 u56 56),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R Z5694 u56 56),Z2613,Z2613⟩,⟨Z3589,Z6717,Z3589,Z3589⟩⟩,⟨⟨(R u68 Z574 68),(R Z4722 u124 124),(R Z7619 u46 46),(R u68 Z574 68)⟩,⟨(R Z1945 u46 46),(R (R Z5188 u56 56) u86 86),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2760 53),(R (R Z5863 u56 56) u124 124),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3803,Z6884,Z3803,Z3803⟩⟩,⟨⟨Z940,(R Z4819 u78 78),(R (R Z7837 u46 46) u47 47),Z940⟩,⟨(R u106 Z2176 106),Z5388,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2979 121),Z6202,(R u121 Z2979 121),(R u121 Z2979 121)⟩,⟨(R (R Z4036 u56 56) u78 78),(R Z7063 u77 77),(R (R Z4036 u56 56) u78 78),(R (R Z4036 u56 56) u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4328 u91 91) u103 103),(R (R (R Z7296 u77 77) u80 80) u92 92),(R u4 Z157 4)⟩,⟨Z1314,Z4946,Z1314,Z1314⟩,⟨Z2439,Z5531,Z2439,Z2439⟩,⟨Z3386,(R Z6510 u92 92),Z3386,Z3386⟩⟩,⟨⟨(R u4 Z353 4),(R Z4634 u56 56),(R (R Z7447 u80 80) u94 94),(R u4 Z353 4)⟩,⟨Z1782,(R Z5086 u86 86),Z1782,Z1782⟩,⟨Z2668,(R Z5737 u103 103),Z2668,Z2668⟩,⟨Z3644,(R (R Z6764 u77 77) u80 80),Z3644,Z3644⟩⟩,⟨⟨Z660,(R (R Z4751 u78 78) u86 86),(R (R Z7650 u88 88) u94 94),Z660⟩,⟨Z1971,Z5229,Z1971,Z1971⟩,⟨(R u53 Z2822 53),(R Z5986 u92 92),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3874,(R Z6914 u47 47),Z3874,Z3874⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4854 u78 78) u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2212 u47 47),Z5411,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3037 121),(R Z6274 u77 77),(R u121 Z3037 121),(R u121 Z3037 121)⟩,⟨Z4076,(R Z7085 u94 94),Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4162 u86 86),(R (R Z7173 u77 77) u80 80),(R u1 Z17 1)⟩,⟨Z1087,(R Z4884 u78 78),Z1087,Z1087⟩,⟨Z2239,(R Z5453 u91 91),Z2239,Z2239⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z6336 u46 46) u80 80),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z181 1),Z4416,(R (R (R Z7343 u77 77) u92 92) u94 94),(R u1 Z181 1)⟩,⟨(R Z1470 u31 31),Z4978,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2491,(R Z5569 u124 124),Z2491,Z2491⟩,⟨Z3470,(R Z6562 u94 94),Z3470,Z3470⟩⟩,⟨⟨(R Z466 u42 42),Z4672,(R (R Z7502 u88 88) u94 94),(R Z466 u42 42)⟩,⟨(R u4 Z1837 4),(R Z5113 u86 86),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2722 53),Z5822,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3727,(R (R Z6789 u46 46) u80 80),Z3727,Z3727⟩⟩,⟨⟨Z771,(R Z4783 u78 78),(R (R Z7724 u47 47) u92 92),Z771⟩,⟨(R Z2077 u103 103),(R (R Z5307 u56 56) u124 124),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u57 Z2926 57),Z6078,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨(R Z3973 u78 78),(R Z6956 u47 47),(R Z3973 u78 78),(R Z3973 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4226,(R (R Z7199 u47 47) u80 80),(R u65 Z34 65)⟩,⟨(R u95 Z1172 95),(R (R Z4901 u78 78) u124 124),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨(R u106 Z2281 106),(R Z5487 u91 91),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z6402 u88 88),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4510,(R (R Z7388 u46 46) u77 77),(R (R Z275 u78 78) u86 86)⟩,⟨(R u96 (R u95 Z1581 95) 96),(R Z5033 u124 124),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨Z2581,(R (R Z5659 u56 56) u103 103),Z2581,Z2581⟩,⟨Z3546,(R Z6662 u47 47),Z3546,Z3546⟩⟩,⟨⟨(R Z544 u91 91),Z4701,(R (R Z7561 u46 46) u47 47),(R Z544 u91 91)⟩,⟨(R u53 Z1885 53),(R (R Z5174 u56 56) u86 86),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2743 117),(R (R Z5847 u56 56) u124 124),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3778,(R Z6833 u92 92),Z3778,Z3778⟩⟩,⟨⟨Z888,(R (R Z4804 u78 78) u91 91),Z7801,Z888⟩,⟨(R u121 Z2123 121),Z5354,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),(R Z6154 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨(R Z4016 u78 78),(R Z7028 u47 47),(R Z4016 u78 78),(R Z4016 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4290,(R (R Z7253 u46 46) u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 Z1280 121),(R Z4919 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2376,(R (R Z5504 u56 56) u91 91),Z2376,Z2376⟩,⟨Z3353,(R Z6469 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R Z332 u103 103),(R Z4550 u103 103),(R (R Z7428 u80 80) u88 88),(R Z332 u103 103)⟩,⟨Z1718,(R (R Z5058 u86 86) u91 91),Z1718,Z1718⟩,⟨Z2639,(R Z5704 u56 56),Z2639,Z2639⟩,⟨Z3595,(R Z6732 u77 77),Z3595,Z3595⟩⟩,⟨⟨Z602,(R Z4727 u124 124),(R Z7630 u47 47),Z602⟩,⟨Z1952,(R Z5192 u86 86),Z1952,Z1952⟩,⟨(R u117 Z2780 117),(R Z5867 u124 124),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3830,Z6893,Z3830,Z3830⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4823 u78 78) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u106 Z2180 106),(R Z5393 u56 56),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2999,(R Z6218 u46 46),Z2999,Z2999⟩,⟨(R Z4041 u78 78),(R Z7068 u80 80),(R Z4041 u78 78),(R Z4041 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4354 u56 56) u91 91),(R (R Z7302 u77 77) u80 80),(R u68 Z162 68)⟩,⟨(R (R Z1336 u92 92) u94 94),Z4951,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R Z2448 u103 103),(R (R Z5538 u56 56) u103 103),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3413,(R Z6537 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R (R Z384 u80 80) u88 88),Z4649,(R (R Z7451 u80 80) u94 94),(R (R Z384 u80 80) u88 88)⟩,⟨Z1799,(R (R (R Z5091 u86 86) u91 91) u103 103),Z1799,Z1799⟩,⟨Z2680,(R (R Z5749 u56 56) u103 103),Z2680,Z2680⟩,⟨Z3671,(R (R Z6768 u77 77) u92 92),Z3671,Z3671⟩⟩,⟨⟨Z669,(R (R Z4756 u78 78) u86 86),(R Z7671 u88 88),Z669⟩,⟨Z1975,Z5233,Z1975,Z1975⟩,⟨(R u117 Z2843 117),Z5998,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3878,(R Z6924 u77 77),Z3878,Z3878⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z4858 u78 78) u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2217,(R Z5416 u124 124),Z2217,Z2217⟩,⟨Z3072,(R Z6286 u77 77),Z3072,Z3072⟩,⟨Z4104,(R Z7097 u94 94),Z4104,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4174 u56 56) u86 86),(R Z7180 u77 77),(R u65 Z22 65)⟩,⟨Z1093,(R Z4888 u78 78),Z1093,Z1093⟩,⟨Z2247,(R (R Z5458 u91 91) u103 103),Z2247,Z2247⟩,⟨(R Z3209 u94 94),(R Z6354 u88 88),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u65 Z208 65),Z4478,(R (R Z7356 u77 77) u94 94),(R u65 Z208 65)⟩,⟨(R (R Z1498 u77 77) u94 94),Z5000,(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨(R Z2502 u80 80),Z5575,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3488,(R Z6614 u46 46),Z3488,Z3488⟩⟩,⟨⟨(R Z487 u78 78),(R Z4682 u124 124),(R Z7510 u88 88),(R Z487 u78 78)⟩,⟨(R u68 Z1853 68),(R (R Z5134 u56 56) u86 86),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),(R (R Z5832 u56 56) u124 124),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3733,(R Z6796 u94 94),Z3733,Z3733⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4788 u78 78) u103 103),(R Z7743 u94 94),(R Z783 u32 32)⟩,⟨(R Z2081 u103 103),(R Z5311 u124 124),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 Z2930 121),Z6102,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R Z3982 u78 78),(R Z6977 u88 88),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4246,Z7219,(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z4905 u86 86),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z5491 u91 91) u124 124),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z6418,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨Z281,(R Z4522 u103 103),(R (R Z7399 u80 80) u88 88),Z281⟩,⟨(R u96 (R u95 Z1588 95) 96),Z5040,(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2600,(R Z5676 u56 56),Z2600,Z2600⟩,⟨Z3551,(R Z6678 u47 47),Z3551,Z3551⟩⟩,⟨⟨(R u4 Z554 4),Z4707,(R (R Z7578 u92 92) u94 94),(R u4 Z554 4)⟩,⟨(R u117 Z1905 117),(R (R Z5179 u56 56) u86 86),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2748 117),(R Z5851 u124 124),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3787,(R (R Z6844 u46 46) u94 94),Z3787,Z3787⟩⟩,⟨⟨(R Z913 u86 86),(R (R (R Z4809 u56 56) u78 78) u91 91),Z7810,(R Z913 u86 86)⟩,⟨(R u106 Z2163 106),Z5362,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2947 57),(R Z6174 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4021 u78 78),(R Z7038 u80 80),(R Z4021 u78 78),(R Z4021 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4306,(R Z7274 u46 46),(R u4 Z144 4)⟩,⟨Z1299,Z4930,Z1299,Z1299⟩,⟨(R u106 Z2385 106),(R Z5508 u91 91),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3372,(R (R Z6478 u46 46) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u4 Z339 4),Z4598,(R (R Z7432 u80 80) u88 88),(R u4 Z339 4)⟩,⟨(R Z1738 u42 42),(R (R Z5073 u86 86) u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2649,(R (R Z5721 u56 56) u103 103),Z2649,Z2649⟩,⟨Z3620,Z6742,Z3620,Z3620⟩⟩,⟨⟨Z620,(R (R Z4736 u78 78) u91 91),(R (R (R Z7640 u47 47) u88 88) u92 92),Z620⟩,⟨Z1961,(R (R Z5218 u56 56) u91 91),Z1961,Z1961⟩,⟨(R u117 Z2785 117),(R Z5871 u56 56),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3854,(R Z6902 u80 80),Z3854,Z3854⟩⟩,⟨⟨(R u4 Z973 4),(R Z4842 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z2184 106),(R Z5399 u56 56),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z3003 57),(R Z6238 u77 77),(R u57 Z3003 57),(R u57 Z3003 57)⟩,⟨(R Z4045 u78 78),(R (R Z7072 u80 80) u94 94),(R Z4045 u78 78),(R Z4045 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4364 u91 91),(R (R Z7309 u77 77) u92 92),(R u68 Z166 68)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z4959 u91 91),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2452 u103 103),Z5552,(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3420,(R Z6545 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u1 Z398 1),(R Z4658 u56 56),(R Z7466 u80 80),(R u1 Z398 1)⟩,⟨Z1815,(R (R Z5096 u86 86) u91 91),Z1815,Z1815⟩,⟨Z2693,(R Z5792 u56 56),Z2693,Z2693⟩,⟨Z3683,(R Z6774 u77 77),Z3683,Z3683⟩⟩,⟨⟨Z706,(R (R Z4761 u78 78) u86 86),(R (R (R Z7682 u46 46) u47 47) u88 88),Z706⟩,⟨(R Z2001 u47 47),(R (R Z5265 u103 103) u124 124),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u128 Z2893 128),(R Z6018 u47 47),(R u128 Z2893 128),(R u128 Z2893 128)⟩,⟨Z3882,(R (R Z6929 u47 47) u77 77),Z3882,Z3882⟩⟩,⟨⟨(R u53 Z1030 53),(R (R Z4872 u56 56) u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2223,(R Z5422 u91 91),Z2223,Z2223⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6302 u80 80) u88 88),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,⟨(R Z4112 u124 124),(R Z7122 u92 92),(R Z4112 u124 124),(R Z4112 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4125 u86 86),Z7145,(R u1 Z9 1)⟩,⟨(R u117 Z1062 117),(R Z4877 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2230,(R Z5429 u91 91),Z2230,Z2230⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6310 u80 80) u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z171 68),Z4386,(R Z7327 u77 77),(R u68 Z171 68)⟩,⟨Z1396,Z4970,Z1396,Z1396⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5559,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3430,(R Z6552 u94 94),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z428 65),(R Z4663 u124 124),(R Z7477 u80 80),(R u65 Z428 65)⟩,⟨(R u4 Z1825 4),(R Z5103 u86 86),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2705,(R (R Z5811 u56 56) u124 124),Z2705,Z2705⟩,⟨Z3692,(R Z6780 u80 80),Z3692,Z3692⟩⟩,⟨⟨(R (R Z731 u31 31) u47 47),(R (R Z4766 u78 78) u86 86),(R (R (R Z7694 u47 47) u92 92) u94 94),(R (R Z731 u31 31) u47 47)⟩,⟨(R Z2055 u56 56),Z5290,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2914 57),(R Z6042 u80 80),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3898,(R Z6940 u80 80),Z3898,Z3898⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4186 u86 86),(R Z7189 u80 80),(R u65 Z27 65)⟩,⟨Z1102,(R (R Z4894 u56 56) u78 78),Z1102,Z1102⟩,⟨(R Z2266 u42 42),(R Z5476 u91 91),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),Z6374,(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z243,Z4496,(R Z7370 u77 77),Z243⟩,⟨Z1509,(R Z5011 u103 103),Z1509,Z1509⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5580,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3501,Z6634,Z3501,Z3501⟩⟩,⟨⟨Z517,Z4690,(R Z7520 u92 92),Z517⟩,⟨(R u68 Z1862 68),(R (R Z5146 u86 86) u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2736 53),Z5837,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3741,(R Z6808 u94 94),Z3741,Z3741⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4795 u56 56) u78 78),(R (R Z7755 u46 46) u94 94),(R u65 Z845 65)⟩,⟨(R u57 Z2100 57),Z5333,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2936 121),(R Z6129 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R Z3994 u78 78),(R Z6995 u94 94),(R Z3994 u78 78),(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4268,(R (R Z7235 u47 47) u88 88),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u57 Z1244 57),(R Z4912 u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2323,(R Z5497 u91 91),Z2323,Z2323⟩,⟨Z3323,Z6442,Z3323,Z3323⟩⟩,⟨⟨Z304,(R Z4534 u103 103),(R (R Z7413 u80 80) u94 94),Z304⟩,⟨(R u95 (R Z1605 u91 91) 95),Z5049,(R u95 (R Z1605 u91 91) 95),(R u95 (R Z1605 u91 91) 95)⟩,⟨Z2609,Z5686,Z2609,Z2609⟩,⟨Z3583,(R Z6694 u46 46),Z3583,Z3583⟩⟩,⟨⟨(R u4 Z563 4),(R Z4719 u56 56),(R (R Z7593 u46 46) u94 94),(R u4 Z563 4)⟩,⟨Z1924,(R Z5185 u86 86),Z1924,Z1924⟩,⟨Z2753,(R Z5859 u56 56),Z2753,Z2753⟩,⟨Z3795,Z6869,Z3795,Z3795⟩⟩,⟨⟨Z926,(R (R Z4815 u78 78) u103 103),(R Z7833 u46 46),Z926⟩,⟨(R u106 Z2173 106),(R Z5371 u103 103),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2955 57),(R Z6193 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩,⟨(R Z4028 u78 78),(R (R Z7057 u77 77) u92 92),(R Z4028 u78 78),(R Z4028 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4314 u91 91),(R (R Z7287 u46 46) u47 47),(R u4 Z153 4)⟩,⟨Z1310,Z4935,Z1310,Z1310⟩,⟨Z2430,(R Z5528 u56 56),Z2430,Z2430⟩,⟨Z3382,(R (R Z6496 u92 92) u94 94),Z3382,Z3382⟩⟩,⟨⟨(R u4 Z347 4),Z4622,(R (R (R Z7441 u47 47) u80 80) u92 92),(R u4 Z347 4)⟩,⟨Z1761,(R Z5081 u86 86),Z1761,Z1761⟩,⟨Z2663,(R (R Z5734 u56 56) u103 103),Z2663,Z2663⟩,⟨Z3637,Z6751,Z3637,Z3637⟩⟩,⟨⟨Z655,(R (R Z4748 u78 78) u124 124),(R (R Z7647 u88 88) u94 94),Z655⟩,⟨Z1968,(R Z5224 u103 103),Z1968,Z1968⟩,⟨(R u53 Z2819 53),(R Z5970 u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3866,Z6909,Z3866,Z3866⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4851 u78 78) u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2189,Z5407,Z2189,Z2189⟩,⟨(R u57 Z3014 57),(R (R Z6256 u77 77) u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩,⟨Z4056,(R (R Z7079 u47 47) u80 80),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4142 u86 86),(R Z7163 u46 46),(R u1 Z13 1)⟩,⟨(R u117 Z1069 117),(R Z4881 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2236,(R Z5447 u91 91),Z2236,Z2236⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6326 u80 80),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z175,(R Z4408 u56 56),(R (R Z7338 u77 77) u88 88),Z175⟩,⟨(R Z1420 u32 32),(R Z4975 u56 56),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2485,Z5565,Z2485,Z2485⟩,⟨Z3462,(R (R Z6557 u47 47) u94 94),Z3462,Z3462⟩⟩,⟨⟨Z461,Z4668,(R (R (R Z7483 u46 46) u47 47) u80 80),Z461⟩,⟨(R u4 Z1833 4),(R Z5110 u86 86),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2717 u124 124),Z5816,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3722,(R Z6786 u80 80),Z3722,Z3722⟩⟩,⟨⟨(R u95 Z751 95),(R (R Z4780 u56 56) u78 78),(R (R Z7719 u46 46) u92 92),(R u95 Z751 95)⟩,⟨Z2070,Z5297,Z2070,Z2070⟩,⟨(R u57 Z2920 57),(R Z6062 u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3946,(R Z6944 u80 80),Z3946,Z3946⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4206,(R Z7194 u80 80),(R u65 Z31 65)⟩,⟨(R Z1155 u31 31),(R (R (R Z4898 u56 56) u78 78) u124 124),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u106 Z2270 106),(R Z5481 u91 91),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z6386 u46 46),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z251,(R Z4502 u124 124),(R Z7383 u77 77),Z251⟩,⟨Z1519,Z5027,Z1519,Z1519⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5584 u124 124),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3540,Z6646,Z3540,Z3540⟩⟩,⟨⟨(R Z540 u91 91),(R Z4694 u56 56),(R Z7529 u94 94),(R Z540 u91 91)⟩,⟨(R u53 Z1874 53),(R Z5166 u86 86),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2740 117),(R Z5843 u56 56),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3762,(R (R Z6826 u47 47) u88 88),Z3762,Z3762⟩⟩,⟨⟨Z864,(R (R Z4799 u78 78) u91 91),(R (R (R Z7763 u46 46) u47 47) u94 94),Z864⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5338,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2940 121),Z6142,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨(R (R Z4007 u78 78) u103 103),(R Z7023 u46 46),(R (R Z4007 u78 78) u103 103),(R (R Z4007 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4272 u103 103),(R (R Z7245 u47 47) u92 92),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u121 Z1270 121),(R Z4916 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2346 u77 77),(R Z5501 u91 91),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3341,(R (R Z6456 u88 88) u94 94),Z3341,Z3341⟩⟩,⟨⟨Z328,(R (R Z4544 u103 103) u124 124),(R Z7421 u80 80),Z328⟩,⟨(R u65 Z1698 65),(R Z5054 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,(R Z5698 u56 56),Z2623,Z2623⟩,⟨Z3591,(R Z6719 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u68 Z581 68),(R Z4724 u124 124),(R Z7620 u47 47),(R u68 Z581 68)⟩,⟨(R Z1948 u46 46),(R (R Z5189 u56 56) u86 86),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2761 53),(R Z5864 u56 56),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3806,(R Z6885 u77 77),Z3806,Z3806⟩⟩,⟨⟨Z941,(R Z4820 u78 78),(R (R Z7843 u46 46) u47 47),Z941⟩,⟨(R u106 Z2177 106),Z5389,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6206,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,⟨(R (R Z4038 u78 78) u124 124),(R (R Z7064 u46 46) u77 77),(R (R Z4038 u78 78) u124 124),(R (R Z4038 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4338 u91 91),(R (R (R Z7297 u77 77) u80 80) u94 94),(R u4 Z158 4)⟩,⟨Z1322,(R Z4948 u56 56),Z1322,Z1322⟩,⟨Z2440,(R Z5533 u103 103),Z2440,Z2440⟩,⟨Z3388,(R Z6514 u92 92),Z3388,Z3388⟩⟩,⟨⟨(R u68 Z361 68),(R Z4638 u124 124),(R (R Z7448 u80 80) u94 94),(R u68 Z361 68)⟩,⟨Z1787,(R Z5087 u86 86),Z1787,Z1787⟩,⟨Z2669,(R (R Z5743 u56 56) u103 103),Z2669,Z2669⟩,⟨Z3645,(R Z6765 u77 77),Z3645,Z3645⟩⟩,⟨⟨Z663,(R (R Z4752 u78 78) u86 86),(R Z7660 u88 88),Z663⟩,⟨Z1972,Z5230,Z1972,Z1972⟩,⟨(R u117 Z2833 117),(R Z5989 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3875,(R (R Z6920 u77 77) u88 88),Z3875,Z3875⟩⟩,⟨⟨(R u4 Z990 4),(R (R (R Z4855 u56 56) u78 78) u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2214 u47 47),(R (R Z5412 u56 56) u124 124),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z3039 121),(R (R Z6278 u46 46) u77 77),(R u121 Z3039 121),(R u121 Z3039 121)⟩,⟨(R Z4080 u103 103),Z7087,(R Z4080 u103 103),(R Z4080 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4166 u86 86),(R (R Z7176 u77 77) u88 88),(R u1 Z18 1)⟩,⟨Z1088,(R (R Z4885 u56 56) u78 78),Z1088,Z1088⟩,⟨Z2240,(R (R Z5455 u91 91) u103 103),Z2240,Z2240⟩,⟨(R Z3183 u46 46),(R (R Z6338 u47 47) u80 80),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u1 Z186 1),Z4418,(R (R Z7347 u77 77) u92 92),(R u1 Z186 1)⟩,⟨(R Z1471 u31 31),Z4993,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u128 Z2492 128),Z5570,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3471,Z6602,Z3471,Z3471⟩⟩,⟨⟨Z469,Z4673,(R Z7506 u88 88),Z469⟩,⟨(R u4 Z1838 4),(R Z5114 u86 86),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2724 53),(R Z5824 u56 56),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3729,(R (R Z6790 u47 47) u80 80),Z3729,Z3729⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4784 u78 78) u91 91),(R (R (R Z7727 u46 46) u47 47) u92 92),(R Z779 u32 32)⟩,⟨(R Z2078 u103 103),(R Z5308 u56 56),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2927 57),Z6082,(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨(R Z3976 u78 78),(R Z6961 u94 94),(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨Z35,Z4230,(R Z7200 u80 80),Z35⟩,⟨(R u95 Z1175 95),(R (R Z4902 u78 78) u124 124),(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨(R Z2293 u124 124),(R Z5488 u91 91),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u128 Z3304 128),(R Z6406 u92 92),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R Z277 u86 86),Z4512,(R (R Z7389 u47 47) u77 77),(R Z277 u86 86)⟩,⟨(R u96 (R u95 Z1582 95) 96),Z5035,(R u96 (R u95 Z1582 95) 96),(R u96 (R u95 Z1582 95) 96)⟩,⟨Z2582,(R (R Z5660 u103 103) u124 124),Z2582,Z2582⟩,⟨Z3547,(R Z6664 u47 47),Z3547,Z3547⟩⟩,⟨⟨(R Z545 u91 91),Z4704,(R (R Z7567 u88 88) u92 92),(R Z545 u91 91)⟩,⟨(R u53 Z1888 53),(R (R Z5175 u86 86) u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2744 117),(R Z5848 u56 56),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3780,(R (R Z6836 u47 47) u92 92),Z3780,Z3780⟩⟩,⟨⟨Z892,(R (R Z4805 u78 78) u91 91),Z7803,Z892⟩,⟨(R u121 Z2125 121),(R Z5359 u56 56),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),(R Z6160 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨(R Z4018 u78 78),(R (R Z7031 u46 46) u47 47),(R Z4018 u78 78),(R Z4018 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4298 u56 56),(R (R Z7254 u47 47) u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1282 u91 91),(R Z4920 u86 86),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2379 106),(R (R Z5505 u56 56) u91 91),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3355,(R Z6470 u88 88),Z3355,Z3355⟩⟩,⟨⟨(R Z333 u103 103),(R Z4552 u103 103),(R (R Z7429 u80 80) u88 88),(R Z333 u103 103)⟩,⟨Z1724,(R Z5059 u86 86),Z1724,Z1724⟩,⟨Z2645,(R Z5705 u124 124),Z2645,Z2645⟩,⟨Z3596,(R Z6733 u80 80),Z3596,Z3596⟩⟩,⟨⟨Z603,Z4730,(R (R (R Z7633 u88 88) u92 92) u94 94),Z603⟩,⟨Z1954,(R Z5205 u124 124),Z1954,Z1954⟩,⟨(R u117 Z2781 117),Z5868,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3833,(R Z6897 u46 46),Z3833,Z3833⟩⟩,⟨⟨(R Z968 u91 91),(R Z4824 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u106 Z2181 106),(R Z5394 u124 124),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z3000 57),(R Z6222 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩,⟨(R Z4042 u78 78),(R Z7069 u80 80),(R Z4042 u78 78),(R Z4042 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4356 u56 56) u91 91),(R (R (R Z7303 u46 46) u77 77) u80 80),(R u68 Z163 68)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z4952 u91 91),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R Z2449 u103 103),(R (R Z5539 u103 103) u124 124),(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3415,(R Z6538 u94 94),Z3415,Z3415⟩⟩,⟨⟨Z387,Z4652,(R Z7462 u80 80),Z387⟩,⟨Z1805,(R (R Z5093 u86 86) u91 91),Z1805,Z1805⟩,⟨(R Z2689 u56 56),(R (R Z5750 u103 103) u124 124),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3672,(R (R Z6769 u77 77) u94 94),Z3672,Z3672⟩⟩,⟨⟨(R Z675 u46 46),(R (R (R Z4757 u78 78) u86 86) u103 103),(R (R Z7674 u46 46) u88 88),(R Z675 u46 46)⟩,⟨Z1976,Z5234,Z1976,Z1976⟩,⟨(R u117 Z2845 117),Z6006,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3879,(R Z6926 u77 77),Z3879,Z3879⟩⟩,⟨⟨(R (R Z1018 u88 88) u92 92),(R Z4868 u78 78),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2220,Z5417,Z2220,Z2220⟩,⟨(R Z3073 u64 64),(R Z6294 u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩,⟨(R Z4106 u56 56),(R (R Z7108 u88 88) u94 94),(R Z4106 u56 56),(R Z4106 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4177 u86 86) u124 124),(R Z7182 u77 77),(R u65 Z23 65)⟩,⟨Z1095,(R (R Z4890 u56 56) u78 78),Z1095,Z1095⟩,⟨Z2248,(R (R (R Z5460 u56 56) u91 91) u103 103),Z2248,Z2248⟩,⟨Z3211,(R Z6358 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z213 65),Z4482,(R (R Z7357 u77 77) u94 94),(R u65 Z213 65)⟩,⟨Z1505,Z5001,Z1505,Z1505⟩,⟨Z2507,Z5576,Z2507,Z2507⟩,⟨Z3489,(R Z6618 u47 47),Z3489,Z3489⟩⟩,⟨⟨Z493,(R Z4683 u124 124),(R (R Z7512 u92 92) u94 94),Z493⟩,⟨(R u68 Z1854 68),(R (R Z5135 u86 86) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2729 53),(R Z5833 u56 56),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3735,Z6798,Z3735,Z3735⟩⟩,⟨⟨(R Z784 u32 32),(R Z4791 u78 78),(R (R Z7744 u46 46) u94 94),(R Z784 u32 32)⟩,⟨Z2082,Z5312,Z2082,Z2082⟩,⟨(R u121 Z2931 121),(R Z6106 u77 77),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨(R Z3986 u78 78),(R (R Z6978 u46 46) u88 88),(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4248,Z7220,(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z4906 u86 86) u91 91),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z5492 u91 91),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u128 (R Z3311 u124 124) 128),Z6422,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨Z289,(R Z4526 u103 103),(R (R Z7400 u80 80) u92 92),Z289⟩,⟨(R u96 (R u95 Z1589 95) 96),Z5041,(R u96 (R u95 Z1589 95) 96),(R u96 (R u95 Z1589 95) 96)⟩,⟨Z2601,(R Z5677 u124 124),Z2601,Z2601⟩,⟨Z3566,(R Z6680 u47 47),Z3566,Z3566⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4710 u56 56) u124 124),(R (R Z7585 u47 47) u92 92),(R u4 Z555 4)⟩,⟨(R u117 Z1907 117),(R (R Z5180 u86 86) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2749 117),Z5852,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3789,(R (R Z6845 u47 47) u94 94),Z3789,Z3789⟩⟩,⟨⟨Z914,(R (R (R Z4810 u78 78) u91 91) u124 124),(R (R Z7812 u46 46) u47 47),Z914⟩,⟨(R u106 Z2166 106),(R Z5364 u103 103),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2948 57),(R Z6176 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4023 u78 78),(R Z7042 u92 92),(R Z4023 u78 78),(R Z4023 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4308,(R Z7279 u46 46),(R u4 Z145 4)⟩,⟨Z1300,Z4931,Z1300,Z1300⟩,⟨(R u106 Z2386 106),(R Z5521 u103 103),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3373,(R (R Z6484 u47 47) u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z340 4),(R Z4606 u56 56),(R (R (R Z7434 u80 80) u92 92) u94 94),(R u4 Z340 4)⟩,⟨(R u106 Z1743 106),(R Z5074 u86 86),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2658,(R (R Z5722 u103 103) u124 124),Z2658,Z2658⟩,⟨Z3625,(R Z6744 u46 46),Z3625,Z3625⟩⟩,⟨⟨Z621,(R (R Z4740 u78 78) u103 103),(R (R Z7641 u88 88) u92 92),Z621⟩,⟨Z1962,(R (R Z5219 u91 91) u124 124),Z1962,Z1962⟩,⟨(R u117 Z2787 117),(R Z5872 u124 124),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3858,Z6904,Z3858,Z3858⟩⟩,⟨⟨(R u4 Z976 4),(R Z4843 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u106 Z2185 106),(R Z5400 u124 124),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z3010 57),(R (R Z6246 u77 77) u88 88),(R u57 Z3010 57),(R u57 Z3010 57)⟩,⟨(R Z4046 u78 78),(R Z7074 u80 80),(R Z4046 u78 78),(R Z4046 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4366 u91 91),(R Z7314 u77 77),(R u68 Z167 68)⟩,⟨Z1349,(R (R Z4962 u56 56) u91 91),Z1349,Z1349⟩,⟨(R Z2453 u103 103),(R Z5555 u56 56),(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3422,(R Z6546 u94 94),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z415 65),(R Z4659 u56 56),(R (R Z7470 u46 46) u80 80),(R u65 Z415 65)⟩,⟨(R Z1816 u103 103),(R (R (R Z5098 u56 56) u86 86) u91 91),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2695,Z5795,Z2695,Z2695⟩,⟨Z3684,(R (R Z6775 u46 46) u77 77),Z3684,Z3684⟩⟩,⟨⟨Z707,(R (R Z4762 u78 78) u86 86),(R (R Z7685 u47 47) u88 88),Z707⟩,⟨Z2030,(R Z5266 u103 103),Z2030,Z2030⟩,⟨(R u128 Z2896 128),(R Z6020 u47 47),(R u128 Z2896 128),(R u128 Z2896 128)⟩,⟨Z3883,(R (R Z6934 u80 80) u88 88),Z3883,Z3883⟩⟩,⟨⟨(R u53 Z1032 53),(R (R Z4873 u78 78) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2224,(R Z5423 u91 91),Z2224,Z2224⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6304 u80 80) u88 88),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,⟨Z4116,(R Z7131 u94 94),Z4116,Z4116⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27112 ok27112)
