import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s35107 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326247) (lf 1153024868229808142) (lf 90117)) (node (lf 819747502366670982) (lf 125351037140999) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 55531042086981) (lf 8043708256622689763380) (lf 55531042086981) (lf 55531042086981)) (node (lf 8121098343) (lf 1135033558257041510) (lf 8121098343) (lf 8121098343))) (node (node (lf 1646761) (lf 3440987) (lf 7010591492808599076886) (lf 1646761)) (node (lf 8707709976289488437388) (lf 11543412780) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 8486484158687564480566) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 124804636835862) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 810742499986800684) (lf 17180622880) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 9371927868729675431980) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704933443) (lf 1026932871938080844) (lf 5704933443) (lf 5704933443)) (node (lf 7852433461) (lf 1130506872911527992) (lf 7852433461) (lf 7852433461))) (node (node (lf 14698373275) (lf 98961684070407) (lf 855785090444673080) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 14362001492) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825608357357961290) (lf 1144031961552699476) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249067261) (lf 7231790286609372577804) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1597575) (lf 3359035) (lf 140747018584078) (lf 1597575)) (node (lf 11879653543) (lf 1026938371845161046) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821732469624815622) (lf 9298122882434240004148) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1007725) (lf 1022420478901846028) (lf 1007725) (lf 1007725))) (node (node (lf 13624369291) (lf 3539301) (lf 6789194537325686030362) (lf 13624369291)) (node (lf 1080961228892078224) (lf 8855247897879028072492) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1062963875027697860) (lf 7896125300132025040954) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13577312605488510795824) (lf 103360737280032) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12147925139) (lf 1144008872412823596) (lf 140748494962724) (lf 12147925139)) (node (lf 105015777091751) (lf 125356405981236) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972254741) (lf 1026932873280389196) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783975) (lf 855787289937690684) (lf 17114783975) (lf 17114783975))) (node (node (lf 12819062935) (lf 981884783251111990) (lf 140749837140024) (lf 12819062935)) (node (lf 103916399665325) (lf 126458467762266) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825364451415) (lf 131949449314388) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260681) (lf 7231916387398939181068) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1613957) (lf 3260741) (lf 792714904452071444) (lf 1613957)) (node (lf 12550758539) (lf 1144034160575987717) (lf 12550758539) (lf 12550758539)) (node (lf 5436416071) (lf 9372080995515052818484) (lf 5436416071) (lf 5436416071)) (node (lf 1941675) (lf 1022424877082640398) (lf 1941675) (lf 1941675))) (node (node (lf 1216014781417381894) (lf 3391859) (lf 828759092217905184) (lf 1216014781417381894)) (node (lf 12282388627) (lf 7600977387255553949740) (lf 12282388627) (lf 12282388627)) (node (lf 114912858300559) (lf 1026922976333430842) (lf 114912858300559) (lf 114912858300559)) (node (lf 958515) (lf 1022431475628900388) (lf 958515) (lf 958515))) (node (node (lf 1253401) (lf 13825531982) (lf 828759094768107568) (lf 1253401)) (node (lf 31339772813353) (lf 138550679928886) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232641372183) (lf 1080977167783460942) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056411) (lf 140754334220348) (lf 2056411) (lf 2056411))) (node (node (lf 8338730055520019054755) (lf 112159246417996) (lf 882809986743828542) (lf 8338730055520019054755)) (node (lf 12819325111) (lf 139654083887216) (lf 12819325111) (lf 12819325111)) (node (lf 843875) (lf 8855473100950141190230) (lf 843875) (lf 843875)) (node (lf 3277077) (lf 6493920524759159963662) (lf 3277077) (lf 3277077)))) (node (node (node (lf 335897) (lf 3260753) (lf 140747421237268) (lf 335897)) (node (lf 95119232770189) (lf 1144040758250029158) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302231115) (lf 8043708257722201391158) (lf 5302231115) (lf 5302231115)) (node (lf 8389501029) (lf 1022425976996937748) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879456911) (lf 3506557) (lf 103360267517984) (lf 11879456911)) (node (lf 101716973740181) (lf 1080958476085788716) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396716465226540187664) (lf 9371927876426256826426) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056403) (lf 1022418282294476848) (lf 2056403) (lf 2056403))) (node (node (lf 14564139161) (lf 15436144742) (lf 936845485690978352) (lf 14564139161)) (node (lf 101717040758936) (lf 119860458373196) (lf 101717040758936) (lf 101717040758936)) (node (lf 1108003719927611542) (lf 8855464089352839921742) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1139548161054703804) (lf 1022435876628267088) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 125906229502117) (lf 113255335444487) (lf 108857960136774) (lf 125906229502117)) (node (lf 1441185969646010400) (lf 7896044232040197341236) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1099004218327990436) (lf 9371981937213971415130) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3277089) (lf 1153011674090078222) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 155659) (lf 3457325) (lf 7674737325460087685134) (lf 155659)) (node (lf 1384489) (lf 131948912214023) (lf 1384489) (lf 1384489)) (node (lf 125907840311491) (lf 9298086853637220974644) (lf 125907840311491) (lf 125907840311491)) (node (lf 8121016361) (lf 9372081028500401651824) (lf 8121016361) (lf 8121016361))) (node (node (lf 1812045835) (lf 3195229) (lf 828744801116946454) (lf 1812045835)) (node (lf 7583703085) (lf 126455380754476) (lf 7583703085) (lf 7583703085)) (node (lf 44535388872717) (lf 9371927874227233570870) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735143) (lf 1022408385213284378) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013756563) (lf 927836086473162759) (lf 7231916400593078714404) (lf 12013756563)) (node (lf 34638441930791) (lf 9298194935630231552044) (lf 34638441930791) (lf 34638441930791)) (node (lf 14698602707) (lf 1144026463994544204) (lf 14698602707) (lf 14698602707)) (node (lf 138554908639412) (lf 1022424879901212728) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 14698111115) (lf 981883683873701940) (lf 882806688208945208) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 16107044948) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825607806998102042) (lf 119854821228628) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162371) (lf 6051207673089068548108) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335443) (lf 3506491) (lf 792714901499150356) (lf 1335443)) (node (lf 12416589993) (lf 117655797940229) (lf 12416589993) (lf 12416589993)) (node (lf 127008023060679) (lf 8855419039062914973748) (lf 127008023060679) (lf 127008023060679)) (node (lf 1007727) (lf 1022431474018287628) (lf 1007727) (lf 1007727))) (node (node (lf 9887652990688889487364) (lf 3309929) (lf 1153018271965249562) (lf 9887652990688889487364)) (node (lf 3959873587) (lf 8043600165833586163756) (lf 3959873587) (lf 3959873587)) (node (lf 1062962225558880396) (lf 918836586618650682) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303419347153) (lf 124808529051680) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10256632912558071889926) (lf 12214255621) (lf 1153022670817132582) (lf 10256632912558071889926)) (node (lf 100617327796375) (lf 138550545711156) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632852) (lf 1035940072535146572) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781943) (lf 891816086956720188) (lf 16577781943) (lf 16577781943))) (node (node (lf 12751945878) (lf 1135007170716205110) (lf 7969876248729490063420) (lf 12751945878)) (node (lf 139100906021037) (lf 139652607492186) (lf 139100906021037) (lf 139100906021037)) (node (lf 1576312102422495310) (lf 139646433427540) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3195149) (lf 7010591487311040937996) (lf 3195149) (lf 3195149)))) (node (node (node (lf 319495) (lf 3211591) (lf 7010591491709087449108) (lf 319495)) (node (lf 33538393350181) (lf 1035953267681312868) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973286981) (lf 9297996782744185028662) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 124804099964942) (lf 1958059) (lf 1958059))) (node (node (lf 1187857) (lf 3252619) (lf 96763197653024) (lf 1187857)) (node (lf 1482805) (lf 8412634126500250615852) (lf 1482805) (lf 1482805)) (node (lf 131405532684431) (lf 1144016568389894202) (lf 131405532684431) (lf 131405532684431)) (node (lf 974899) (lf 1022413883576811558) (lf 974899) (lf 974899))) (node (node (lf 5972893719) (lf 14362386518) (lf 7674692308155511570480) (lf 5972893719)) (node (lf 8120639543) (lf 12482936890) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748167) (lf 8043744299713359953998) (lf 119311441748167) (lf 119311441748167)) (node (lf 68726792364093) (lf 138001460723774) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 55528894308389) (lf 1026932874152804428) (lf 140750239793214) (lf 55528894308389)) (node (lf 139650796044470) (lf 7527091336166825705524) (lf 139650796044470) (lf 139650796044470)) (node (lf 1892579) (lf 9298239994716249522262) (lf 1892579) (lf 1892579)) (node (lf 3211543) (lf 7305586271203111387150) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1187975) (lf 3473749) (lf 936831191234117654) (lf 1187975)) (node (lf 103915728511117) (lf 138547525812344) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107521091) (lf 9298086854736732602422) (lf 6107521091) (lf 6107521091)) (node (lf 8389500973) (lf 140752723279892) (lf 8389500973) (lf 8389500973))) (node (node (lf 14027202705) (lf 3408255) (lf 104459913379872) (lf 14027202705)) (node (lf 103916265447573) (lf 8043744281021662281772) (lf 103916265447573) (lf 103916265447573)) (node (lf 114912858316945) (lf 9371972912422530613306) (lf 114912858316945) (lf 114912858316945)) (node (lf 1728691) (lf 1022421580829409328) (lf 1728691) (lf 1728691))) (node (node (lf 1270046982567772170) (lf 16107233392) (lf 1153040263674527792) (lf 1270046982567772170)) (node (lf 33539064422427) (lf 13691191372) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526426865737) (lf 9371981930616901648462) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544902398014) (lf 124809066037336) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8412526040113556504708) (lf 1035941173053407310) (lf 114355518275664) (lf 8412526040113556504708)) (node (lf 4765294659) (lf 9297996781644673400884) (lf 4765294659) (lf 4765294659)) (node (lf 7986798663) (lf 1144034160576233562) (lf 7986798663) (lf 7986798663)) (node (lf 3424547) (lf 747675609777618958) (lf 3424547) (lf 3424547))))) (node (node (node (node (lf 548899) (lf 3309875) (lf 1153030365788028942) (lf 548899)) (node (lf 335911) (lf 138547525812308) (lf 335911) (lf 335911)) (node (lf 1026930679425286276) (lf 1026919677798547508) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121000009) (lf 1022398488668962828) (lf 8121000009) (lf 8121000009))) (node (node (lf 5033385995) (lf 3277151) (lf 1153025968278323222) (lf 5033385995)) (node (lf 11216124826914660876304) (lf 139649520484396) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 100344827939109294114947140) (lf 9298194941127789690934) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194319) (lf 1022425977399590938) (lf 16175194319) (lf 16175194319))) (node (node (lf 46732801122323) (lf 963864887317676076) (lf 7231952429390097743908) (lf 46732801122323)) (node (lf 34638307581975) (lf 9372080991117006307372) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569875) (lf 9298122895628379537484) (lf 14698569875) (lf 14698569875)) (node (lf 8121147479) (lf 101161714286648) (lf 8121147479) (lf 8121147479))) (node (node (lf 12684845197) (lf 1035926879268028468) (lf 7969885253729721565240) (lf 12684845197)) (node (lf 8389107771) (lf 119861129461846) (lf 8389107771) (lf 8389107771)) (node (lf 1126020317460381850) (lf 1080989262411497556) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293443) (lf 855760899175350284) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3408193) (lf 6493992585651732906004) (lf 1089541)) (node (lf 3020251147) (lf 1026940570734198874) (lf 3020251147) (lf 3020251147)) (node (lf 127008023109831) (lf 8486529193584326639668) (lf 127008023109831) (lf 127008023109831)) (node (lf 811051) (lf 1022399588314824718) (lf 811051) (lf 811051))) (node (node (lf 13758472331) (lf 3457387) (lf 1153022670011826202) (lf 13758472331)) (node (lf 3959840787) (lf 7527109346167288709164) (lf 3959840787) (lf 3959840787)) (node (lf 44535523106831) (lf 8043708259921224646714) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153054011731837136) (lf 17181728800) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12282175639) (lf 12483338298) (lf 7674737338654227218470) (lf 12282175639)) (node (lf 7010591510958326464662) (lf 113261912113206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232775721043) (lf 9298239989218691383372) (lf 52232775721043) (lf 52232775721043)) (node (lf 8120901689) (lf 972880880249536572) (lf 8120901689) (lf 8120901689))) (node (node (lf 2617548835) (lf 963872583899070522) (lf 1153030368875036732) (lf 2617548835)) (node (lf 16980091061) (lf 138553766936676) (lf 16980091061) (lf 16980091061)) (node (lf 17248755921) (lf 8855419057754612645974) (lf 17248755921) (lf 17248755921)) (node (lf 3326221) (lf 1153022669072302092) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1368199) (lf 3342663) (lf 828743701471100948) (lf 1368199)) (node (lf 90671650296583557193433100) (lf 1135032459483644004) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 729161) (lf 8043699250522946633782) (lf 729161) (lf 729161)) (node (lf 2056363) (lf 124804502126612) (lf 2056363) (lf 2056363))) (node (node (lf 5435957263) (lf 3449251) (lf 855785088431357984) (lf 5435957263)) (node (lf 33538930286613) (lf 9371864818334892130348) (lf 33538930286613) (lf 33538930286613)) (node (lf 1071971074416623758) (lf 963872582892437562) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2023669) (lf 1022424878693253158) (lf 2023669) (lf 2023669))) (node (node (lf 3825475609) (lf 14630821978) (lf 855780692398161968) (lf 3825475609)) (node (lf 8120639529) (lf 126456320278586) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415255) (lf 9298122896727891165262) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020088513050138345532) (lf 124807723843652) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88255274414891845003001860) (lf 1080976069815566412) (lf 107758448508996) (lf 88255274414891845003001860)) (node (lf 4228325425) (lf 8043600170231632674868) (lf 4228325425) (lf 4228325425)) (node (lf 7315693637) (lf 9372081014206750490710) (lf 7315693637) (lf 7315693637)) (node (lf 3326231) (lf 1153006176531857422) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1187973) (lf 3178841) (lf 7674584207470803320854) (lf 1187973)) (node (lf 130304812884133) (lf 1144052852743716988) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698520779) (lf 100063611879478) (lf 14698520779) (lf 14698520779)) (node (lf 16175177933) (lf 1022413882503069718) (lf 16175177933) (lf 16175177933))) (node (node (lf 5570207763) (lf 3539327) (lf 107758314094624) (lf 5570207763)) (node (lf 134702591025301) (lf 963864886311043116) (lf 134702591025301) (lf 134702591025301)) (node (lf 16174948557) (lf 1144016568390189114) (lf 16174948557) (lf 16174948557)) (node (lf 8121131109) (lf 1022435874480783408) (lf 8121131109) (lf 8121131109))) (node (node (lf 1269907) (lf 16912449541) (lf 7231970454783723536440) (lf 1269907)) (node (lf 94905178124558541550665770) (lf 117661569302606) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384969) (lf 1144027563506466894) (lf 14564384969) (lf 14564384969)) (node (lf 141304358953151) (lf 17181728860) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10846928731713944436742) (lf 1135020364855738446) (lf 17180639324) (lf 10846928731713944436742)) (node (lf 14161584323) (lf 8043699249423435006004) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 9371981942711529554020) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260709) (lf 792711606051405838) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 972855591146553358) (lf 1335429)) (node (lf 3825606697) (lf 981902375437156438) (lf 3825606697) (lf 3825606697)) (node (lf 56630151012419) (lf 1135006070466052148) (lf 56630151012419) (lf 56630151012419)) (node (lf 13282160192310947151912) (lf 1022407284762116108) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 13624254603) (lf 3375461) (lf 82469681070102) (lf 13624254603)) (node (lf 131953275011240) (lf 810742496564248620) (lf 131953275011240) (lf 131953275011240)) (node (lf 114912724082885) (lf 1144014369366933558) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974385) (lf 124805710135328) (lf 1974385) (lf 1974385))) (node (node (lf 83418980840614172431630340) (lf 1135001672419213317) (lf 7010609514903689986084) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855638) (lf 113261777895476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995625029) (lf 981896877006602316) (lf 51132995625029) (lf 51132995625029)) (node (lf 8523800631) (lf 124806918553656) (lf 8523800631) (lf 8523800631))) (node (node (lf 12617728140) (lf 1135006070465789957) (lf 1153035866164822072) (lf 12617728140)) (node (lf 4094074925) (lf 14362280022) (lf 4094074925) (lf 4094074925)) (node (lf 68725718605901) (lf 1080990361923141716) (lf 68725718605901) (lf 68725718605901)) (node (lf 3383707) (lf 6493992581253686394892) (lf 3383707) (lf 3383707)))) (node (node (node (lf 565253) (lf 3359043) (lf 6789194534027151147028) (lf 565253)) (node (lf 11611234467) (lf 1080983766396960858) (lf 11611234467) (lf 11611234467)) (node (lf 8486466157489772093574) (lf 9371981916323250487348) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958125) (lf 1022408384407977998) (lf 1958125) (lf 1958125))) (node (node (lf 7527046280383705464964) (lf 3408241) (lf 846766893925957664) (lf 7527046280383705464964)) (node (lf 12148170915) (lf 8043618180232095678508) (lf 12148170915) (lf 12148170915)) (node (lf 100949364644900102929465414) (lf 927843785873408058) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1153054011597390000) (lf 1022420480512458788) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 14429642899) (lf 13691314252) (lf 6936804530807277813808) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 125356540198966) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232775720983) (lf 9372081008709192351820) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007707) (lf 103360737558588) (lf 1007707) (lf 1007707))) (node (node (lf 11208532131) (lf 1144016568860000314) (lf 1153040264479834172) (lf 11208532131)) (node (lf 4228341815) (lf 138553901154406) (lf 4228341815) (lf 4228341815)) (node (lf 2097360) (lf 8486529212276024311894) (lf 2097360) (lf 2097360)) (node (lf 3260687) (lf 7674728317161321299980) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598023) (lf 3457359) (lf 1153024868632461332) (lf 598023)) (node (lf 90673421238059478307602444) (lf 126452897874022) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027399365) (lf 9298077847537477845046) (lf 14027399365) (lf 14027399365)) (node (lf 7584194661) (lf 1022418280415428628) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288604689) (lf 3391869) (lf 101161378447392) (lf 3288604689)) (node (lf 93091568025198314593337364) (lf 8855364991469339918380) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535523155985) (lf 8486484160886587736122) (lf 44535523155985) (lf 44535523155985)) (node (lf 2023651) (lf 124805710577702) (lf 2023651) (lf 2023651))) (node (node (lf 12416393367) (lf 15301927012) (lf 882802290162434096) (lf 12416393367)) (node (lf 101717107974297) (lf 139650460008506) (lf 101717107974297) (lf 101717107974297)) (node (lf 972895731106496662) (lf 981897976518230094) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1153060609606975724) (lf 1022435875957178438) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 125906229436579) (lf 1144026463994478597) (lf 936857580318883910) (lf 125906229436579)) (node (lf 4094107681) (lf 9371765743541136310324) (lf 4094107681) (lf 4094107681)) (node (lf 134705543946405) (lf 9298185953719744233562) (lf 134705543946405) (lf 134705543946405)) (node (lf 3277083) (lf 936826793187606542) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1384593) (lf 3293529) (lf 6789194535126662774806) (lf 1384593)) (node (lf 8707709976289488486564) (lf 100067101294636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893197963) (lf 8486466144289054965814) (lf 13893197963) (lf 13893197963)) (node (lf 15906676909) (lf 1022424877619511318) (lf 15906676909) (lf 15906676909))) (node (node (lf 5570256915) (lf 11543085061) (lf 114355383959584) (lf 5570256915)) (node (lf 6936804533563976614036) (lf 8486484153190006341676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8855378520966094717072) (lf 8486430127586663841868) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8389566549) (lf 140749300523056) (lf 8389566549) (lf 8389566549))) (node (node (lf 12550627475) (lf 17046683653) (lf 846777891324133432) (lf 12550627475)) (node (lf 94905178124557991190806554) (lf 131955220676686) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52233044189211) (lf 1035945568885194836) (lf 52233044189211) (lf 52233044189211)) (node (lf 1153061709118619838) (lf 6789041407241773760524) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10847144912192639614982) (lf 117656804573268) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8338874188302428700867) (lf 9298077846437966217268) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108012517094375590) (lf 1144039658134372452) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3211559) (lf 7305739393590442262542) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 1153025967741452302) (lf 155653)) (node (lf 1035920284480454790) (lf 125353386082388) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926090784102505085681668) (lf 8412643138097551884340) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584145481) (lf 1144040757646000230) (lf 7584145481) (lf 7584145481))) (node (node (lf 7379454317793767374980) (lf 3473755) (lf 7674674279463350894614) (lf 7379454317793767374980)) (node (lf 1450033) (lf 117659287601196) (lf 1450033) (lf 1450033)) (node (lf 51132727140427) (lf 8855419040162426601526) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584211047) (lf 124804636852246) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403111059) (lf 918828890909671468) (lf 17180639264) (lf 10403111059)) (node (lf 9002857885867424645268) (lf 8855464070661142249516) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704933395) (lf 1035940071327039564) (lf 5704933395) (lf 5704933395)) (node (lf 16980549861) (lf 855785090914435128) (lf 16980549861) (lf 16980549861))) (node (node (lf 12550627475) (lf 963869285364187188) (lf 855785090578890808) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 14630469716) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357961242) (lf 1026940568519524436) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249067249) (lf 7674512144379207122956) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1204363) (lf 3391803) (lf 675621310113693716) (lf 1204363)) (node (lf 12416524455) (lf 1035945568885194759) (lf 12416524455) (lf 12416524455)) (node (lf 98531217821735768226848774) (lf 9371909858729212428340) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 893003) (lf 1022421578413490188) (lf 893003) (lf 893003))) (node (node (lf 7453250302387237781643) (lf 3424615) (lf 6936768489915630878746) (lf 7453250302387237781643)) (node (lf 1466419) (lf 9297969755648862617644) (lf 1466419) (lf 1466419)) (node (lf 936861435992506508) (lf 8043699252721969889338) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141303419363537) (lf 124807186710560) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12147957909) (lf 12080021509) (lf 6789194543922755797030) (lf 12147957909)) (node (lf 105015777091735) (lf 126455917625396) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327672045637) (lf 9298185946023162839116) (lf 64327672045637) (lf 64327672045637)) (node (lf 17114783959) (lf 1022421581634715708) (lf 17114783959) (lf 17114783959))) (node (node (lf 12819062927) (lf 981884783385329718) (lf 140749837156408) (lf 12819062927)) (node (lf 12685107381) (lf 131956025983066) (lf 12685107381) (lf 12685107381)) (node (lf 69825364451407) (lf 1135039055815114836) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293449) (lf 7674638245168773726220) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3293509) (lf 792714904586289172) (lf 1105927)) (node (lf 837764100167843978) (lf 1144034160575987719) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5973286983) (lf 7600896327959819272246) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 1022425976594284558) (lf 1958115) (lf 1958115))) (node (node (lf 13892722831) (lf 3424627) (lf 846773490995822624) (lf 13892722831)) (node (lf 12550824099) (lf 918828887621337132) (lf 12550824099) (lf 12550824099)) (node (lf 114912858267791) (lf 1080966172667183162) (lf 114912858267791) (lf 114912858267791)) (node (lf 1007735) (lf 124805576359972) (lf 1007735) (lf 1007735))) (node (node (lf 1677910037) (lf 688133) (lf 1153022671488221232) (lf 1677910037)) (node (lf 66524279136309) (lf 139650191573046) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038939215151174) (lf 113257751412814) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056379) (lf 1022424880303865918) (lf 2056379) (lf 2056379))) (node (node (lf 1351717) (lf 963882479503720524) (lf 891817185998585918) (lf 1351717)) (node (lf 140200551866551) (lf 16912449656) (lf 140200551866551) (lf 140200551866551)) (node (lf 811075) (lf 1035945570093285462) (lf 811075) (lf 811075)) (node (lf 3293461) (lf 1153002877996924942) (lf 3293461) (lf 3293461)))) (node (node (node (lf 598041) (lf 3342673) (lf 792716001010778134) (lf 598041)) (node (lf 103915460059277) (lf 1144046255204073477) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107537483) (lf 8486430115492035936310) (lf 6107537483) (lf 6107537483)) (node (lf 7315693645) (lf 1022431474555158548) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940559) (lf 3539325) (lf 103360401735712) (lf 14026940559)) (node (lf 103915996995733) (lf 94566053740588) (lf 103915996995733) (lf 103915996995733)) (node (lf 12396716465226405969936) (lf 8486529196882861523002) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056371) (lf 846773493613166640) (lf 2056371) (lf 2056371))) (node (node (lf 1269787) (lf 16107044869) (lf 936845485825196080) (lf 1269787)) (node (lf 101716906541208) (lf 125358016593996) (lf 101716906541208) (lf 101716906541208)) (node (lf 1777753) (lf 1026933972792016974) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 124808529150032) (lf 2089087) (lf 2089087))) (node (node (lf 6641602578041397330052) (lf 113258758045774) (lf 140750776664134) (lf 6641602578041397330052)) (node (lf 1441185969645944864) (lf 8043618184630142189620) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 9003074083391570215076) (lf 9298239996915272777818) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293473) (lf 6789149494732342476814) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 286731) (lf 3522861) (lf 7969885230639977381902) (lf 286731)) (node (lf 2751782949) (lf 131950455947348) (lf 2751782949) (lf 2751782949)) (node (lf 125907840344261) (lf 9371873829932193398836) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121098341) (lf 1144052852273938552) (lf 8121098341) (lf 8121098341))) (node (node (lf 2885787659) (lf 3162463) (lf 1153022669743390742) (lf 2885787659)) (node (lf 62125695672337) (lf 131952938975276) (lf 62125695672337) (lf 62125695672337)) (node (lf 59929625501773) (lf 8486529194683838267446) (lf 59929625501773) (lf 59929625501773)) (node (lf 8523735119) (lf 1022413882771505178) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161240211) (lf 94563637493765) (lf 792723700545093668) (lf 14161240211)) (node (lf 65425170178103) (lf 9372026947921477763116) (lf 65425170178103) (lf 65425170178103)) (node (lf 14430134467) (lf 8412679180088710447180) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 1022425979412856888) (lf 2023543) (lf 2023543))) (node (node (lf 14698373275) (lf 1026919677798285317) (lf 882806688343162936) (lf 14698373275)) (node (lf 1548349) (lf 983124) (lf 1548349) (lf 1548349)) (node (lf 137453652033738) (lf 1135026961187029076) (lf 137453652033738) (lf 137453652033738)) (node (lf 3195139) (lf 6789077436038792790028) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3522875) (lf 828743699054985236) (lf 1597587)) (node (lf 1400875) (lf 117656804851798) (lf 1400875) (lf 1400875)) (node (lf 118211393151171) (lf 981883682867068980) (lf 118211393151171) (lf 118211393151171)) (node (lf 909387) (lf 1022435872064864268) (lf 909387) (lf 909387))) (node (node (lf 9887797105876965343236) (lf 3342697) (lf 6936804518712649908250) (lf 9887797105876965343236)) (node (lf 3691405347) (lf 819749698234925100) (lf 3691405347) (lf 3691405347)) (node (lf 1062963875027648652) (lf 9298077849736501100602) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 141303419347121) (lf 124809065988128) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10256777027746147745798) (lf 12214902838) (lf 846767995585265702) (lf 10256777027746147745798)) (node (lf 105015642742935) (lf 139650057355316) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974708232082422267924) (lf 9298194953222417596492) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577650871) (lf 1022425979681292348) (lf 16577650871) (lf 16577650871))) (node (node (lf 12751945870) (lf 1144014369970962486) (lf 882808887232200764) (lf 12751945870)) (node (lf 16980091067) (lf 126459138850916) (lf 16980091067) (lf 16980091067)) (node (lf 1576329145188302934) (lf 1144052852273938516) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3244301) (lf 7305739392490930634764) (lf 3244301) (lf 3244301)))) (node (node (node (lf 581639) (lf 3227975) (lf 7231952420594004721684) (lf 581639)) (node (lf 26941055082509) (lf 1080989263955099748) (lf 26941055082509) (lf 26941055082509)) (node (lf 598085) (lf 9371783759039157452854) (lf 598085) (lf 598085)) (node (lf 1859787) (lf 124804099981326) (lf 1859787) (lf 1859787))) (node (node (lf 1140973581) (lf 3375481) (lf 96763331870752) (lf 1140973581)) (node (lf 33538661834773) (lf 8486421102795223040044) (lf 33538661834773) (lf 33538661834773)) (node (lf 1071971074416656582) (lf 8043744288718243676218) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 811059) (lf 1022418281623388198) (lf 811059) (lf 811059))) (node (node (lf 2214797333) (lf 14362001415) (lf 846773493143404592) (lf 2214797333)) (node (lf 3825639465) (lf 117660227125306) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748119) (lf 8412679181188222074958) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020088513050675347548) (lf 1022425980218163268) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 55528894341157) (lf 1026932871938015239) (lf 7674737355146901635140) (lf 55528894341157)) (node (lf 4228358201) (lf 7600878312461798129716) (lf 4228358201) (lf 4228358201)) (node (lf 1859779) (lf 9372026971011221946454) (lf 1859779) (lf 1859779)) (node (lf 3227927) (lf 7674521152677973508110) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1253511) (lf 3490133) (lf 140747554947094) (lf 1253511)) (node (lf 130304812916909) (lf 139646903238776) (lf 130304812916909) (lf 130304812916909)) (node (lf 6107521035) (lf 9371873831031705026614) (lf 6107521035) (lf 6107521035)) (node (lf 7315497005) (lf 124804636344342) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 3441023) (lf 140750239547424) (lf 1204243)) (node (lf 134702859493557) (lf 8412679162496524402732) (lf 134702859493557) (lf 134702859493557)) (node (lf 16174948559) (lf 9298239979323086733370) (lf 16174948559) (lf 16174948559)) (node (lf 9224480056518695862450) (lf 1022424879364341808) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1270064574753816586) (lf 1089656) (lf 140749300269104) (lf 1270064574753816586)) (node (lf 34638576115739) (lf 138552156323916) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426865689) (lf 9298239990318203011150) (lf 66526426865689) (lf 66526426865689)) (node (lf 14093884496544365527102) (lf 140752723837016) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8412526040113757855876) (lf 1080977169327194190) (lf 140751447752784) (lf 8412526040113757855876)) (node (lf 97322144410151951708749891) (lf 9371783757939645825076) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7986798631) (lf 9372081016405773746266) (lf 7986798631) (lf 7986798631)) (node (lf 3178789) (lf 1153012773601722382) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 936826793993306126) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 139646903238740) (lf 3288670245) (lf 3288670245)) (node (lf 1026932878448541828) (lf 1035926877187506228) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8120999977) (lf 1022399588180606988) (lf 8120999977) (lf 8120999977))) (node (node (lf 9597722763) (lf 3318163) (lf 7674737329858134196246) (lf 9597722763)) (node (lf 132503030833321) (lf 6862999537914772619308) (lf 132503030833321) (lf 132503030833321)) (node (lf 100344827939109294114947084) (lf 9371981917422762115126) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718439) (lf 1022431474957811738) (lf 17114718439) (lf 17114718439))) (node (node (lf 46732801155093) (lf 981879285827190828) (lf 828752497564123172) (lf 46732801155093)) (node (lf 65425170161703) (lf 100067638165556) (lf 65425170161703) (lf 65425170161703)) (node (lf 981902380672499858) (lf 8412697194487219961932) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147447) (lf 124806918537272) (lf 8121147447) (lf 8121147447))) (node (node (lf 12684796045) (lf 1080962875676033076) (lf 891813887597920312) (lf 12684796045)) (node (lf 33539064504365) (lf 125358687682646) (lf 33539064504365) (lf 33539064504365)) (node (lf 1126020317460381850) (lf 125352379449428) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3416479) (lf 882782497342226444) (lf 3416479) (lf 3416479)))) (node (node (node (lf 106501) (lf 3440961) (lf 6789140490831622602772) (lf 106501)) (node (lf 3959775267) (lf 1026940570868416602) (lf 3959775267) (lf 3959775267)) (node (lf 7896134315035445444742) (lf 8855464075059188760628) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1007659) (lf 1022401787338113038) (lf 1007659) (lf 1007659))) (node (node (lf 11611021453) (lf 3539307) (lf 846761398515499034) (lf 11611021453)) (node (lf 92484965266054652776169490) (lf 7600896322462261133356) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 61029271347279) (lf 8412643141396086767674) (lf 61029271347279) (lf 61029271347279)) (node (lf 1153054011731837104) (lf 1022408385884373028) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14429659287) (lf 12482723847) (lf 891803991993270310) (lf 14429659287)) (node (lf 9076653869361651925158) (lf 12214501430) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106587159) (lf 9372026965513663807564) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872496543863466033208) (lf 103360737542204) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2885984291) (lf 981886982408585274) (lf 936852082760745020) (lf 2885984291)) (node (lf 16980091053) (lf 139653278580836) (lf 16980091053) (lf 16980091053)) (node (lf 17181638864) (lf 981902374564741206) (lf 17181638864) (lf 17181638864)) (node (lf 3162383) (lf 1153024868095590412) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1630343) (lf 3375437) (lf 1153022669609173012) (lf 1630343)) (node (lf 90673421238059478307651620) (lf 1144039658604183652) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13490512069) (lf 8412634131997808754742) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 1022407285298987028) (lf 1663147) (lf 1663147))) (node (node (lf 2214731789) (lf 3187075) (lf 891813885987192864) (lf 2214731789)) (node (lf 31339638464533) (lf 927836086876094508) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071970524325265550) (lf 9298122885732774887482) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2007267) (lf 1022425978204897318) (lf 2007267) (lf 2007267))) (node (node (lf 5972959257) (lf 14630469639) (lf 855780692532379696) (lf 5972959257)) (node (lf 8120639513) (lf 131953878499386) (lf 8120639513) (lf 8120639513)) (node (lf 118211661586583) (lf 8412697195586731589710) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852565098911132447113276) (lf 124807723860036) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 99517145063587) (lf 112158239719431) (lf 140750642446404) (lf 99517145063587)) (node (lf 4228325409) (lf 8486322028001467220020) (lf 4228325409) (lf 4228325409)) (node (lf 7315693605) (lf 8486529214475047567450) (lf 7315693605) (lf 7315693605)) (node (lf 3162395) (lf 792711602964267022) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1253509) (lf 3211609) (lf 738672808435154966) (lf 1253509)) (node (lf 130303739076749) (lf 1144052852273938439) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 1135007169977679926) (lf 13758980235) (lf 13758980235)) (node (lf 16175177901) (lf 1022418280549646358) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812127763) (lf 1089543) (lf 107758448312352) (lf 1812127763)) (node (lf 103915996881045) (lf 9298122878036193493036) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027432081) (lf 9372080998813587701818) (lf 14027432081) (lf 14027432081)) (node (lf 8121131093) (lf 124806381666352) (lf 8121131093) (lf 8121131093))) (node (node (lf 1269899) (lf 16912523388) (lf 7305757431078695960632) (lf 1269899)) (node (lf 94905178124558541550665754) (lf 119860592590926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384921) (lf 9372081009808703979598) (lf 14564384921) (lf 14564384921)) (node (lf 141304358887615) (lf 17180680286) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10847144904496058220550) (lf 1144027563976278094) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13624729795) (lf 8412634130898297126964) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 9298240002412830916708) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309861) (lf 1153018271159943182) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 1153040261392826382) (lf 1138823)) (node (lf 401449) (lf 981902375571374166) (lf 401449) (lf 401449)) (node (lf 56630687948871) (lf 1144013269855010868) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196221107966115880) (lf 1022408384273760268) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 10403045515) (lf 3424613) (lf 140747555438614) (lf 10403045515)) (node (lf 1080961228892078224) (lf 8043591158634331406380) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 114912724082829) (lf 9372080996614564446262) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211025) (lf 124806381305888) (lf 7584211025) (lf 7584211025))) (node (node (lf 10182981059645284720644) (lf 1144008871808172037) (lf 846766896073637924) (lf 10182981059645284720644)) (node (lf 93696104730989123407757334) (lf 12080283700) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51132995624981) (lf 9371927886321861476428) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986798679) (lf 140749837197368) (lf 7986798679) (lf 7986798679))) (node (node (lf 103364428988556) (lf 1144013270325116980) (lf 972878680756518968) (lf 103364428988556)) (node (lf 8389107765) (lf 138552827412566) (lf 8389107765) (lf 8389107765)) (node (lf 68725718556749) (lf 126451891093588) (lf 68725718556749) (lf 68725718556749)) (node (lf 3178761) (lf 6789149493632830849036) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1155205) (lf 3178821) (lf 6936768486617095995412) (lf 1155205)) (node (lf 12550774955) (lf 119855828107354) (lf 12550774955) (lf 12550774955)) (node (lf 8486466157489704943750) (lf 9372026952319524274228) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941731) (lf 1022413881966198798) (lf 1941731) (lf 1941731))) (node (node (lf 1171471) (lf 3457393) (lf 90166127788064) (lf 1171471)) (node (lf 12148170899) (lf 837764096744439852) (lf 12148170899) (lf 12148170899)) (node (lf 100949364581849158054887438) (lf 9298086856935755857978) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 974965) (lf 1022421580024102948) (lf 974965) (lf 974965))) (node (node (lf 118209782145171) (lf 13825064965) (lf 7010591507102250238000) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 126456051843126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106488855) (lf 963883575726997582) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007675) (lf 140750105632828) (lf 1007675) (lf 1007675))) (node (node (lf 12013838499) (lf 1144016568389681159) (lf 103360401997884) (lf 12013838499)) (node (lf 8523341883) (lf 139653412798566) (lf 8523341883) (lf 8523341883)) (node (lf 17181638864) (lf 8855464093750886432854) (lf 17181638864) (lf 17181638864)) (node (lf 3326223) (lf 1153029266142167052) (lf 3326223) (lf 3326223)))) (node (node (node (lf 204817) (lf 3178833) (lf 855765299235373076) (lf 204817)) (node (lf 103915728511147) (lf 1144040757645852677) (lf 103915728511147) (lf 103915728511147)) (node (lf 14564270277) (lf 9371864823832450269238) (lf 14564270277) (lf 14564270277)) (node (lf 8389533805) (lf 846758100450377748) (lf 8389533805) (lf 8389533805))) (node (node (lf 5436088337) (lf 3416479) (lf 140749836845088) (lf 5436088337)) (node (lf 93091568007182266614972436) (lf 927836089292013612) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 62127843434513) (lf 8855419042361449857082) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023635) (lf 124805710594086) (lf 2023635) (lf 2023635))) (node (node (lf 14563877015) (lf 15435874309) (lf 1153029268558086192) (lf 14563877015)) (node (lf 101717040857256) (lf 113263388508236) (lf 101717040857256) (lf 101717040857256)) (node (lf 1108004270019068054) (lf 9298140911126400680014) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 9445872513900345131196) (lf 124807858061382) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 99517413531813) (lf 1144026464464650316) (lf 936857580453101638) (lf 99517413531813)) (node (lf 4094042145) (lf 7527109350565335220276) (lf 4094042145) (lf 4094042145)) (node (lf 1099008066820260036) (lf 8855473103149164445786) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3178785) (lf 78071634067470) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1646737) (lf 3342681) (lf 7010555464011580047382) (lf 1646737)) (node (lf 8707655931444491223180) (lf 102266124582956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698504387) (lf 8855401025763917086774) (lf 14698504387) (lf 14698504387)) (node (lf 16980484301) (lf 1022425977131155478) (lf 16980484301) (lf 16980484301))) (node (node (lf 10134659219) (lf 11543814188) (lf 114355518177312) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 8855419034664868462636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 8855365009061525962828) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 140754334122032) (lf 8389566517) (lf 8389566517))) (node (node (lf 14698111123) (lf 17046741118) (lf 1153024871048380472) (lf 14698111123)) (node (lf 105016045559963) (lf 13825409102) (lf 105016045559963) (lf 105016045559963)) (node (lf 51133398278171) (lf 1080981565829988436) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153061709118554302) (lf 1152999579327774732) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 100616656707747) (lf 119852807913477) (lf 100616656707747) (lf 100616656707747)) (node (lf 1613893) (lf 9371864822732938641460) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 9372081021903331885156) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227943) (lf 7674674275065304383502) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 155655) (lf 3375405) (lf 7305793436785970806798) (lf 155655)) (node (lf 8486322021408760414342) (lf 126452897726548) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681079912863791333380) (lf 8855364995867386429492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584145449) (lf 9372081023002843512934) (lf 7584145449) (lf 7584145449))) (node (node (lf 1138699) (lf 3490139) (lf 7969822184643240591382) (lf 1138699)) (node (lf 3288703017) (lf 119858310889516) (lf 3288703017) (lf 3288703017)) (node (lf 44535388921869) (lf 981884782378696758) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523751535) (lf 124804904779802) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013723795) (lf 918828891043889196) (lf 1153012775078117412) (lf 12013723795)) (node (lf 1499191) (lf 9371972904725949218860) (lf 1499191) (lf 1499191)) (node (lf 6107619411) (lf 1080976068271833164) (lf 6107619411) (lf 6107619411)) (node (lf 16980549813) (lf 1022421581366280248) (lf 16980549813) (lf 16980549813))) (node (node (lf 14698111123) (lf 981883680853491717) (lf 1153025970560024632) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 15301640276) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608357357895706) (lf 1035947767908483156) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050865) (lf 7969660049559096819724) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1335435) (lf 3440955) (lf 6789077440436839301140) (lf 1335435)) (node (lf 11879653541) (lf 1035945571099918422) (lf 11879653541) (lf 11879653541)) (node (lf 118211393167559) (lf 8412697181293080428596) (lf 118211393167559) (lf 118211393167559)) (node (lf 892971) (lf 1022424876948422668) (lf 892971) (lf 892971))) (node (node (lf 1155085) (lf 3457383) (lf 7010555466210603302938) (lf 1155085)) (node (lf 3691421747) (lf 9371756731943835041836) (lf 3691421747) (lf 3691421747)) (node (lf 8707800064226900869260) (lf 8412634134196832010298) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141303419363505) (lf 124807723647008) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 810731505810817156) (lf 12080685108) (lf 792724800190939174) (lf 810731505810817156)) (node (lf 101717107859607) (lf 131953475846196) (lf 101717107859607) (lf 101717107859607)) (node (lf 51132995510293) (lf 9371972922318135263308) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114783927) (lf 882808887701962812) (lf 17114783927) (lf 17114783927))) (node (node (lf 12819030159) (lf 1135007169977434117) (lf 855787289467928636) (lf 12819030159)) (node (lf 139100906021045) (lf 14630715482) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364418639) (lf 1144046255204073556) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326217) (lf 792710506405560332) (lf 3326217) (lf 3326217)))) (node (node (node (lf 122887) (lf 3342661) (lf 1153018271562596372) (lf 122887)) (node (lf 1417261) (lf 1144034161180262490) (lf 1417261) (lf 1417261)) (node (lf 598087) (lf 837769591886659638) (lf 598087) (lf 598087)) (node (lf 2056431) (lf 1022431474152505358) (lf 2056431) (lf 2056431))) (node (node (lf 13892706443) (lf 3506547) (lf 855780690384781344) (lf 13892706443)) (node (lf 12550824083) (lf 7896125292435443646508) (lf 12550824083) (lf 12550824083)) (node (lf 131405666967695) (lf 102262635135034) (lf 131405666967695) (lf 131405666967695)) (node (lf 974947) (lf 124805576376356) (lf 974947) (lf 974947))) (node (node (lf 2214797335) (lf 1089620) (lf 7010609521500759752752) (lf 2214797335)) (node (lf 3825655849) (lf 112162668904506) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215151126) (lf 1135020364117213262) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 1022431477373730878) (lf 2072701) (lf 2072701))) (node (node (lf 55528894275619) (lf 981896877879017548) (lf 936853182272372798) (lf 55528894275619)) (node (lf 17114325179) (lf 17046683768) (lf 17114325179) (lf 17114325179)) (node (lf 811043) (lf 9298194958719975735382) (lf 811043) (lf 811043)) (node (lf 3326229) (lf 6051207674188580175886) (lf 3326229) (lf 3326229)))) (node (node (node (lf 598057) (lf 3375445) (lf 828744798566613014) (lf 598057)) (node (lf 103915728511141) (lf 1144046255204073479) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214723) (lf 8855364996966898057270) (lf 5302214723) (lf 5302214723)) (node (lf 7315693613) (lf 1022435872601735188) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456909) (lf 3359103) (lf 140750105313312) (lf 11879456909)) (node (lf 99517816152213) (lf 1135001672419541036) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027448525) (lf 8855464078357723643962) (lf 14027448525) (lf 14027448525)) (node (lf 1859795) (lf 1022420481317765168) (lf 1859795) (lf 1859795))) (node (node (lf 50031738707987) (lf 16107217008) (lf 1153035865627951152) (lf 50031738707987)) (node (lf 1531963) (lf 126457528238156) (lf 1531963) (lf 1531963)) (node (lf 66526426882133) (lf 9298185947122674466894) (lf 66526426882133) (lf 66526426882133)) (node (lf 14093884496544902529118) (lf 124808529166416) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8412490009117514285188) (lf 963883579015348302) (lf 140750776680518) (lf 8412490009117514285188)) (node (lf 1441185969377509408) (lf 8412553066105004310580) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1892455) (lf 9372026973210245202010) (lf 1892455) (lf 1892455)) (node (lf 3326241) (lf 7305658328797149446158) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548875) (lf 3309873) (lf 891790797719519246) (lf 548875)) (node (lf 3288670247) (lf 8053751815) (lf 3288670247) (lf 3288670247)) (node (lf 918844288368394372) (lf 963869282075836468) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7584129097) (lf 138001326563388) (lf 7584129097) (lf 7584129097))) (node (node (lf 5033271307) (lf 3211615) (lf 846759199492243478) (lf 5033271307)) (node (lf 7583703081) (lf 11543707692) (lf 7583703081) (lf 7583703081)) (node (lf 51132727140365) (lf 9371972910223507357750) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194343) (lf 846761398985261082) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 94563637493767) (lf 1153018272636338212) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 1135001672419835948) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 8486466156383682871372) (lf 14430134419) (lf 14430134419)) (node (lf 8523817079) (lf 1022431476971077688) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094669) (lf 1026919680013271092) (lf 1153029269094957112) (lf 10403094669)) (node (lf 4094124085) (lf 16912449620) (lf 4094124085) (lf 4094124085)) (node (lf 137453652033690) (lf 1144034160575987796) (lf 137453652033690) (lf 137453652033690)) (node (lf 3227907) (lf 792710503452639244) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597603) (lf 3350935) (lf 846758097832902676) (lf 1597603)) (node (lf 3020251171) (lf 1135024762902249558) (lf 3020251171) (lf 3020251171)) (node (lf 127007486173379) (lf 9298140896832749518900) (lf 127007486173379) (lf 127007486173379)) (node (lf 909355) (lf 124803965747212) (lf 909355) (lf 909355))) (node (node (lf 9887797121270329483268) (lf 3359083) (lf 828747000005984282) (lf 9887797121270329483268)) (node (lf 3691405331) (lf 9297978762848117375020) (lf 3691405331) (lf 3691405331)) (node (lf 1695823) (lf 9371864826031473524794) (lf 1695823) (lf 1695823)) (node (lf 132507057660081) (lf 15234465824) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 84023517546404981246148614) (lf 12214255623) (lf 1153024869840420902) (lf 84023517546404981246148614)) (node (lf 135802505322647) (lf 102266795671606) (lf 135802505322647) (lf 135802505322647)) (node (lf 102762974726246480931749908) (lf 9371981929517390020684) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147481) (lf 936852083230507068) (lf 8121147481) (lf 8121147481))) (node (node (lf 12751913102) (lf 918836587625283642) (lf 1153029269363392572) (lf 12751913102)) (node (lf 12685058221) (lf 131956697071716) (lf 12685058221) (lf 12685058221)) (node (lf 1576329145188302926) (lf 8412697199984778100822) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3260685) (lf 7674674273965792755724) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1171591) (lf 3260743) (lf 7674674278363839266836) (lf 1171591)) (node (lf 33538393350157) (lf 125352379449351) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973352521) (lf 7600977392753112088630) (lf 5973352521) (lf 5973352521)) (node (lf 1859755) (lf 140752723230734) (lf 1859755) (lf 1859755))) (node (node (lf 2214731791) (lf 3408249) (lf 140749299908640) (lf 2214731791)) (node (lf 29140480991253) (lf 8855355984270085161004) (lf 29140480991253) (lf 29140480991253)) (node (lf 936862535504150670) (lf 8412679170193105797178) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 679987) (lf 846767996055027750) (lf 679987) (lf 679987))) (node (node (lf 3825410069) (lf 14362402902) (lf 846773493277622320) (lf 3825410069)) (node (lf 3825639449) (lf 119859250413626) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415303) (lf 8855401038958056620110) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020088513050675347516) (lf 1022431477776384068) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88253503491431971867082756) (lf 1035940073407561804) (lf 1153030369411907652) (lf 88253503491431971867082756)) (node (lf 4228358193) (lf 819754093865517108) (lf 4228358193) (lf 4228358193)) (node (lf 1859747) (lf 1135024762164019286) (lf 1859747) (lf 1859747)) (node (lf 3277079) (lf 675618015739559950) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384583) (lf 3539285) (lf 6789140491931134230550) (lf 1384583)) (node (lf 130304007577741) (lf 139646433427463) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893214411) (lf 981884780365381686) (lf 13893214411) (lf 13893214411)) (node (lf 16175177957) (lf 1022407285433204758) (lf 16175177957) (lf 16175177957))) (node (node (lf 1543675923) (lf 3473791) (lf 891820483057057824) (lf 1543675923)) (node (lf 101716973625493) (lf 8486466138791496826924) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178595473) (lf 9372026955618059157562) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007157) (lf 1022425978875985968) (lf 2007157) (lf 2007157))) (node (node (lf 1270064576834265106) (lf 983047) (lf 140749300285488) (lf 1270064576834265106)) (node (lf 34638576050203) (lf 139651667968076) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691760790363645214744) (lf 9372026966613175435342) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 115457101795695841518534718) (lf 15234482268) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1368103) (lf 113258758340686) (lf 140751447769168) (lf 1368103)) (node (lf 13356277955) (lf 7600977391653600460852) (lf 13356277955) (lf 13356277955)) (node (lf 6912794663) (lf 1035953266674679908) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 6936768483318561112078) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 936826794127523854) (lf 1138821)) (node (lf 3825541157) (lf 139646433132551) (lf 3825541157) (lf 3825541157)) (node (lf 1026932878649892996) (lf 1080962874132299828) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8121098313) (lf 1022401787203895308) (lf 8121098313) (lf 8121098313))) (node (node (lf 10403029131) (lf 3342687) (lf 891795195900248086) (lf 10403029131)) (node (lf 132503030833297) (lf 7527082324569524437036) (lf 132503030833297) (lf 132503030833297)) (node (lf 100344827939107644646129676) (lf 9372026953419035902006) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911055) (lf 124804905287706) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182836929063844724740) (lf 1080958476085460997) (lf 828752497698340900) (lf 10182836929063844724740)) (node (lf 93694038668630720082395158) (lf 102266661453876) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133264076883) (lf 8486484170782192386124) (lf 51133264076883) (lf 51133264076883)) (node (lf 8523800679) (lf 101163324899384) (lf 8523800679) (lf 8523800679))) (node (node (lf 10335977612) (lf 98964972961844) (lf 1153030368606601272) (lf 10335977612)) (node (lf 68723570860085) (lf 126458199326806) (lf 68723570860085) (lf 68723570860085)) (node (lf 51133398294605) (lf 1135032458745249876) (lf 51133398294605) (lf 51133398294605)) (node (lf 3514795) (lf 936825693675978764) (lf 3514795) (lf 3514795)))) (node (node (node (lf 172037) (lf 3522881) (lf 7010501419716539875348) (lf 172037)) (node (lf 3959775243) (lf 1080983764853276677) (lf 3959775243) (lf 3959775243)) (node (lf 8486430125394151096454) (lf 1026919679140855860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 614443) (lf 124804099473422) (lf 614443) (lf 614443))) (node (node (lf 13758505101) (lf 3285391) (lf 1153024869035114522) (lf 13758505101)) (node (lf 12282405043) (lf 837764094328520748) (lf 12282405043) (lf 12282405043)) (node (lf 52232238784527) (lf 8486430117691059191866) (lf 52232238784527) (lf 52232238784527)) (node (lf 1085498367919390896) (lf 1022418281489170468) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 118209782161559) (lf 12483354682) (lf 936839988267057190) (lf 118209782161559)) (node (lf 9076653869361651925142) (lf 117659958689846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232775721031) (lf 1135019264605880396) (lf 52232775721031) (lf 52232775721031)) (node (lf 1024123) (lf 124807186972732) (lf 1024123) (lf 1024123))) (node (node (lf 3422904355) (lf 1135009369739460666) (lf 1153035866433257532) (lf 3422904355)) (node (lf 1135011022429913260) (lf 131956831289446) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1769680) (lf 9298140915524447191126) (lf 1769680) (lf 1769680)) (node (lf 3211535) (lf 855760901188861964) (lf 3211535) (lf 3211535)))) (node (node (node (lf 139271) (lf 3457357) (lf 7010609506107596963860) (lf 139271)) (node (lf 90673421238059478307651596) (lf 1144039658738401380) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399367) (lf 8855355989767643299894) (lf 14027399367) (lf 14027399367)) (node (lf 9224444023323630321834) (lf 1022408384810631188) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3288473613) (lf 3219847) (lf 936849882931986464) (lf 3288473613)) (node (lf 33538661720085) (lf 7896134299634698403884) (lf 33538661720085) (lf 33538661720085)) (node (lf 1712209) (lf 9371909862027747311674) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 1022431475763118118) (lf 2007251) (lf 2007251))) (node (node (lf 5973155865) (lf 14630838362) (lf 1153025970023153712) (lf 5973155865)) (node (lf 94300641405253634983526424) (lf 12483231802) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 135804116066455) (lf 8486484171881704013902) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088509751603462204) (lf 140752723673156) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 99517413499043) (lf 112159246712908) (lf 140750642462788) (lf 99517413499043)) (node (lf 4228259873) (lf 8855256909476329340980) (lf 4228259873) (lf 4228259873)) (node (lf 6778560549) (lf 8855464095949909688410) (lf 6778560549) (lf 6778560549)) (node (lf 3195163) (lf 828740400520101902) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1384581) (lf 3227993) (lf 7305658333195195957270) (lf 1384581)) (node (lf 130304812884109) (lf 1144052852877934716) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893198019) (lf 1144014369366638646) (lf 13893198019) (lf 13893198019)) (node (lf 16980484325) (lf 846759199962005526) (lf 16980484325) (lf 16980484325))) (node (node (lf 3422740499) (lf 9060384773) (lf 936857579513495584) (lf 3422740499)) (node (lf 134702859460773) (lf 9371909854331165917228) (lf 134702859460773) (lf 134702859460773)) (node (lf 16174948553) (lf 8043708269816829296716) (lf 16174948553) (lf 16174948553)) (node (lf 8121131061) (lf 124806381682736) (lf 8121131061) (lf 8121131061))) (node (node (lf 1532059) (lf 16912449543) (lf 7674692312553558081592) (lf 1532059)) (node (lf 94905178124558541550600218) (lf 125358150811726) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311374549144) (lf 981902372551442516) (lf 119311374549144) (lf 119311374549144)) (node (lf 1153061709118619886) (lf 639588115048153100) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 88859811120682653817520134) (lf 1144027563506122759) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14161600707) (lf 8855355988668131672116) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720846534) (lf 9372026978707803340900) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3326245) (lf 6936804512115580141582) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 78071634558990) (lf 1204359)) (node (lf 466985) (lf 1026938371710943318) (lf 466985) (lf 466985)) (node (lf 98530627489893313900199942) (lf 8043744285419708792884) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909421) (lf 1022413881831981068) (lf 909421) (lf 909421))) (node (node (lf 11476787339) (lf 3457381) (lf 882790193923620890) (lf 11476787339)) (node (lf 131953275011216) (lf 8412526040109193527340) (lf 131953275011216) (lf 131953275011216)) (node (lf 112713566560397) (lf 7600977394952135344186) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210993) (lf 101161713991712) (lf 7584210993) (lf 7584210993))) (node (node (lf 10268876947) (lf 1144008872278605868) (lf 855774095328395300) (lf 10268876947)) (node (lf 93696104730988573316399126) (lf 117659824472116) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133264076869) (lf 8486529206778466173004) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986798647) (lf 140752723574840) (lf 7986798647) (lf 7986798647))) (node (node (lf 12617678988) (lf 1144013270459334708) (lf 972878680890736696) (lf 12617678988)) (node (lf 8389107757) (lf 139652339056726) (lf 8389107757) (lf 8389107757)) (node (lf 1567320846287667276) (lf 1135033558256894036) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 3211529) (lf 6789194529629104635916) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1220741) (lf 3195205) (lf 7010555462912068419604) (lf 1220741)) (node (lf 11611234443) (lf 1135026961187028997) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 1135006070466347060) (lf 1646665) (lf 1646665)) (node (lf 2056429) (lf 1022418280012775438) (lf 2056429) (lf 2056429))) (node (node (lf 1215980696489771014) (lf 3482023) (lf 792724797103849504) (lf 1215980696489771014)) (node (lf 12550856883) (lf 9297996777246626889772) (lf 12550856883) (lf 12550856883)) (node (lf 100949364644900102929465358) (lf 9371873833230728282170) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 958563) (lf 1022424878559035428) (lf 958563) (lf 958563))) (node (node (lf 14429905047) (lf 13825515598) (lf 7674674293757002055728) (lf 14429905047)) (node (lf 1515577) (lf 131953610063926) (lf 1515577) (lf 1515577)) (node (lf 52232641470487) (lf 981897974504915022) (lf 52232641470487) (lf 52232641470487)) (node (lf 2072827) (lf 140752723607612) (lf 2072827) (lf 2072827))) (node (node (lf 11476983971) (lf 1144016568994218042) (lf 140750105575484) (lf 11476983971)) (node (lf 8523341879) (lf 16107110512) (lf 8523341879) (lf 8523341879)) (node (lf 17181638864) (lf 1026938370838528086) (lf 17181638864) (lf 17181638864)) (node (lf 3178773) (lf 1153035863212032012) (lf 3178773) (lf 3178773)))) (node (node (node (lf 335889) (lf 3211601) (lf 882786897133862932) (lf 335889)) (node (lf 97318390292621) (lf 1144040758115811430) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564335817) (lf 927841584434233398) (lf 14564335817) (lf 14564335817)) (node (lf 7584194637) (lf 1022420479438716948) (lf 7584194637) (lf 7584194637))) (node (node (lf 5436219409) (lf 3441021) (lf 855787287454646304) (lf 5436219409)) (node (lf 93091568025196665124454420) (lf 963864884029325356) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 62127843418129) (lf 981886981401952314) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023603) (lf 140752723427366) (lf 2023603) (lf 2023603))) (node (node (lf 12416393365) (lf 15436128358) (lf 891809489551409200) (lf 12416393365)) (node (lf 101717040857240) (lf 13690896460) (lf 101717040857240) (lf 101717040857240)) (node (lf 9076770979996205891734) (lf 9371927887421373104206) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153060609606975676) (lf 124807858077766) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 125905692598437) (lf 1144026463994478599) (lf 1153035867104346182) (lf 125905692598437)) (node (lf 3825606689) (lf 7600896326860307644468) (lf 3825606689) (lf 3825606689)) (node (lf 1099008066820260004) (lf 1035947769116541018) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3211553) (lf 140747018076174) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1384601) (lf 3359067) (lf 1153018271696814102) (lf 1384601)) (node (lf 8707709976289488486540) (lf 112161729380396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698504331) (lf 9298122883533751631926) (lf 14698504331) (lf 14698504331)) (node (lf 16980484269) (lf 1022431474689376278) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403094675) (lf 11543085063) (lf 140751447654432) (lf 10403094675)) (node (lf 9002857885867424759956) (lf 981879284820557868) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 927853681478058060) (lf 5839167571) (lf 5839167571)) (node (lf 7852564565) (lf 846777891659677752) (lf 7852564565) (lf 7852564565))) (node (node (lf 12550627467) (lf 17046683655) (lf 7674701319752812838968) (lf 12550627467)) (node (lf 103916399648939) (lf 138552290541646) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398212635) (lf 117655797940308) (lf 51133398212635) (lf 51133398212635)) (node (lf 1148555360443678910) (lf 6493920523659648335884) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 127005875314855) (lf 119855827861588) (lf 127005875314855) (lf 127005875314855)) (node (lf 55531042021443) (lf 927840484922605620) (lf 55531042021443) (lf 55531042021443)) (node (lf 7584145509) (lf 9298240003512342544486) (lf 7584145509) (lf 7584145509)) (node (lf 3260711) (lf 828740403070435342) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 548871) (lf 3440941) (lf 1153029266276384782) (lf 548871)) (node (lf 1035927981128999046) (lf 131948912214021) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 97926681115941660810297348) (lf 927840487338524724) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8121016393) (lf 1135039055815180400) (lf 8121016393) (lf 8121016393))) (node (node (lf 1006739467) (lf 3539291) (lf 828744800982728726) (lf 1006739467)) (node (lf 3288702993) (lf 125355869110316) (lf 3288702993) (lf 3288702993)) (node (lf 51132727140421) (lf 9298140897932261146678) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211023) (lf 1022407285701640218) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161207443) (lf 927836086473162757) (lf 6936768495413189017636) (lf 14161207443)) (node (lf 34638441930803) (lf 1035922480349102124) (lf 34638441930803) (lf 34638441930803)) (node (lf 6107586579) (lf 112158239785036) (lf 6107586579) (lf 6107586579)) (node (lf 16443547829) (lf 1130507972423172152) (lf 16443547829) (lf 16443547829))) (node (node (lf 12550627467) (lf 981883680853491719) (lf 7969876246530466807864) (lf 12550627467)) (node (lf 9224218816401005428890) (lf 15435874388) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584816600607743361050) (lf 1080983764853276756) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141304291885296) (lf 1153002877862707212) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1597579) (lf 3473723) (lf 738671705165398036) (lf 1597579)) (node (lf 12416524453) (lf 1080981567373705302) (lf 12416524453) (lf 12416524453)) (node (lf 127007486189767) (lf 8486484157588052852788) (lf 127007486189767) (lf 127007486189767)) (node (lf 909411) (lf 1022425976460066828) (lf 909411) (lf 909411))) (node (node (lf 42334217707533) (lf 3260777) (lf 792718202986954778) (lf 42334217707533)) (node (lf 3959857203) (lf 7527091331768779194412) (lf 3959857203) (lf 3959857203)) (node (lf 1062963875027697804) (lf 8855355991966666555450) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507191877809) (lf 124807857881120) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1237015) (lf 12080021511) (lf 1153018272770555942) (lf 1237015)) (node (lf 135802102669479) (lf 12080578612) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632900) (lf 8855473095452583051340) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781975) (lf 1022424880169648188) (lf 16577781975) (lf 16577781975))) (node (node (lf 10335993998) (lf 1135007169977434119) (lf 1153025970828460092) (lf 10335993998)) (node (lf 12685107373) (lf 138553095848026) (lf 12685107373) (lf 12685107373)) (node (lf 12913288357382577635406) (lf 138546787582036) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3178765) (lf 1153018271025725452) (lf 3178765) (lf 3178765)))) (node (node (node (lf 188423) (lf 3162439) (lf 6936804515414115024916) (lf 188423)) (node (lf 24741897609229) (lf 1035953267547095140) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416069) (lf 8043618185729653817398) (lf 5436416069) (lf 5436416069)) (node (lf 1958091) (lf 1022435872199081998) (lf 1958091) (lf 1958091))) (node (node (lf 927820697673220230) (lf 3539315) (lf 936845484885409824) (lf 927820697673220230)) (node (lf 6863008549520194945170) (lf 8043699245025388494892) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 113813078204559) (lf 1135009369000935482) (lf 113813078204559) (lf 113813078204559)) (node (lf 974931) (lf 140752723410980) (lf 974931) (lf 974931))) (node (node (lf 3825410071) (lf 14362001413) (lf 7305757426680649449520) (lf 3825410071)) (node (lf 3825655833) (lf 113262180548666) (lf 3825655833) (lf 3825655833)) (node (lf 103367511405016791359471638) (lf 1144027563506171982) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 68727329366077) (lf 104460249169982) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 55528357437477) (lf 981896878013235276) (lf 104459913625662) (lf 55528357437477)) (node (lf 17114325175) (lf 139654889193596) (lf 17114325175) (lf 17114325175)) (node (lf 1876195) (lf 1080981566367072342) (lf 1876195) (lf 1876195)) (node (lf 3162391) (lf 6789077437138304417806) (lf 3162391) (lf 3162391)))) (node (node (node (lf 79791760605869320014184452) (lf 3424597) (lf 882787994900365334) (lf 79791760605869320014184452)) (node (lf 97318390243469) (lf 1144046255808168048) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107553867) (lf 927841586850152502) (lf 6107553867) (lf 6107553867)) (node (lf 8389501005) (lf 124804502618132) (lf 8389501005) (lf 8389501005))) (node (node (lf 14026940557) (lf 3383707) (lf 104459779162144) (lf 14026940557)) (node (lf 103916265447589) (lf 1144008871808499756) (lf 103916265447589) (lf 103916265447589)) (node (lf 132505178595533) (lf 9298185936127558189114) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859763) (lf 855780692867924016) (lf 1859763) (lf 1859763))) (node (node (lf 50031738707979) (lf 16107044871) (lf 972874282710007856) (lf 50031738707979)) (node (lf 34638710399003) (lf 131955086458956) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426882121) (lf 9298194954321929224270) (lf 66526426882121) (lf 66526426882121)) (node (lf 14093884496544902529086) (lf 124809066020952) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8412526037914533249156) (lf 981897977524863054) (lf 972891875030270032) (lf 8412526037914533249156)) (node (lf 1441184869865881632) (lf 8855274923874838855732) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 7449927751) (lf 1135026961187274842) (lf 7449927751) (lf 7449927751)) (node (lf 3359011) (lf 7674593210272011567118) (lf 3359011) (lf 3359011))))) (node (node (node (node (lf 286739) (lf 3162419) (lf 891790797853736974) (lf 286739)) (node (lf 3825541159) (lf 9060679764) (lf 3825541159) (lf 3825541159)) (node (lf 8412634141899923931268) (lf 981883680853753908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584129065) (lf 1022395190134030348) (lf 7584129065) (lf 7584129065))) (node (node (lf 1812062219) (lf 3244383) (lf 1153024868766679062) (lf 1812062219)) (node (lf 7583703057) (lf 138550008840236) (lf 7583703057) (lf 7583703057)) (node (lf 51132458639373) (lf 8855473083357955145782) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114734831) (lf 1022424877887946778) (lf 17114734831) (lf 17114734831))) (node (node (lf 1220629) (lf 94567060373548) (lf 7010591500505180471332) (lf 1220629)) (node (lf 34638307680295) (lf 1144008871808794668) (lf 34638307680295) (lf 34638307680295)) (node (lf 14698569923) (lf 8855401037858544992332) (lf 14698569923) (lf 14698569923)) (node (lf 8121147495) (lf 1022435875017654328) (lf 8121147495) (lf 8121147495))) (node (node (lf 12684845205) (lf 1026919677798285319) (lf 7674737348549831868472) (lf 12684845205)) (node (lf 4094124077) (lf 17046683732) (lf 4094124077) (lf 4094124077)) (node (lf 137453651968154) (lf 1035953265466703956) (lf 137453651968154) (lf 137453651968154)) (node (lf 3260675) (lf 828739301008474124) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 936830091722489876) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 1144031961552699399) (lf 3959791659) (lf 3959791659)) (node (lf 127008023044291) (lf 9371927873127721943092) (lf 127008023044291) (lf 127008023044291)) (node (lf 811083) (lf 124803965763596) (lf 811083) (lf 811083))) (node (node (lf 11610988683) (lf 3391851) (lf 828747000140202010) (lf 11610988683)) (node (lf 3959840803) (lf 9371765739143089799212) (lf 3959840803) (lf 3959840803)) (node (lf 52232238784583) (lf 7896134307331279798330) (lf 52232238784583) (lf 52232238784583)) (node (lf 141303419117745) (lf 15234482208) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10256777044238889312262) (lf 12214919222) (lf 1153029267886997542) (lf 10256777044238889312262)) (node (lf 135801968320663) (lf 112162400469046) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 1080976068808933452) (lf 1761367) (lf 1761367)) (node (lf 8121147449) (lf 1022431477239513148) (lf 8121147449) (lf 8121147449))) (node (node (lf 158331889188880) (lf 927843786880041018) (lf 891816086486958140) (lf 158331889188880)) (node (lf 139100905971885) (lf 15301804132) (lf 139100905971885) (lf 139100905971885)) (node (lf 1576329145188270158) (lf 8486484176279750525014) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3293453) (lf 828739303558807564) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1237127) (lf 3293511) (lf 7969822183543728963604) (lf 1237127)) (node (lf 33538124849165) (lf 1135032458745249797) (lf 33538124849165) (lf 33538124849165)) (node (lf 663625) (lf 7896125297933001785398) (lf 663625) (lf 663625)) (node (lf 2056395) (lf 140754333843470) (lf 2056395) (lf 2056395))) (node (node (lf 3288473615) (lf 3424633) (lf 846777889042399264) (lf 3288473615)) (node (lf 33538930286629) (lf 918828890037256236) (lf 33538930286629) (lf 33538930286629)) (node (lf 1071971074416656526) (lf 8855401027962940342330) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 111830139851395718072385586) (lf 1022420480646676518) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972893717) (lf 14630469637) (lf 1153024870511509552) (lf 5972893717)) (node (lf 8120639541) (lf 125356808634426) (lf 8120639541) (lf 8120639541)) (node (lf 119311441649815) (lf 963883578008715342) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050675216444) (lf 1022435875822960708) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88255274378863047984037892) (lf 1035940073541779532) (lf 1153035866970128452) (lf 88255274378863047984037892)) (node (lf 4228358177) (lf 7896026217641687826484) (lf 4228358177) (lf 4228358177)) (node (lf 1876069) (lf 1144031961552978006) (lf 1876069) (lf 1876069)) (node (lf 3293463) (lf 1153003977508569102) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1646727) (lf 3424599) (lf 6936714444521079078934) (lf 1646727)) (node (lf 103915460010125) (lf 139647037456504) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980291) (lf 1035927976699134006) (lf 13758980291) (lf 13758980291)) (node (lf 16980517101) (lf 1022408384944848918) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812111379) (lf 3506559) (lf 936856480001851424) (lf 1812111379)) (node (lf 134702591025317) (lf 8855401020266358947884) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027432137) (lf 1135009369001230394) (lf 14027432137) (lf 14027432137)) (node (lf 8389599349) (lf 1022431476434206768) (lf 8389599349) (lf 8389599349))) (node (node (lf 1270064576834265098) (lf 1106040) (lf 7010609525898806263864) (lf 1270064576834265098)) (node (lf 32439015923739) (lf 13825114190) (lf 32439015923739) (lf 32439015923739)) (node (lf 12691900403601495359512) (lf 1135020364117508174) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141304358953199) (lf 17180680284) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 56628540153895) (lf 1135020364117164037) (lf 140751984640088) (lf 56628540153895)) (node (lf 13624713411) (lf 918833285667848244) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563297027211302) (lf 9298194966416557129828) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227941) (lf 7674638246268285353998) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3473717) (lf 1153035863346249742) (lf 1204357)) (node (lf 335909) (lf 139647037456468) (lf 335909) (lf 335909)) (node (lf 1630279) (lf 98964100251700) (lf 1630279) (lf 1630279)) (node (lf 8121098281) (lf 124803965255692) (lf 8121098281) (lf 8121098281))) (node (node (lf 11476770955) (lf 3514795) (lf 936831192174034966) (lf 11476770955)) (node (lf 97318323159184) (lf 7600869300864496861228) (lf 97318323159184) (lf 97318323159184)) (node (lf 100344827939109294114897932) (lf 1135007169977974838) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718415) (lf 124805575901216) (lf 17114718415) (lf 17114718415))) (node (node (lf 10182981044251920580612) (lf 94567060668460) (lf 1153022670682914852) (lf 10182981044251920580612)) (node (lf 93696104730989123407855654) (lf 112162266251316) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972369429) (lf 8855419052257054507084) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523800663) (lf 101161714303032) (lf 8523800663) (lf 8523800663))) (node (node (lf 12617728148) (lf 98964099989511) (lf 936849883871707192) (lf 12617728148)) (node (lf 68723570860077) (lf 131955757547606) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718605909) (lf 1144039658134208596) (lf 68725718605909) (lf 68725718605909)) (node (lf 3547567) (lf 76971988221964) (lf 3547567) (lf 3547567)))) (node (node (node (lf 303109) (lf 3547567) (lf 738671708923527188) (lf 303109)) (node (lf 10994520700901422022666) (lf 1080983764853276679) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8486466154191170060422) (lf 9371972909123995729972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133264657432618) (lf 1022407284896333838) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13758734477) (lf 3375473) (lf 828752495148040224) (lf 13758734477)) (node (lf 12550840499) (lf 7896044227642150830124) (lf 12550840499) (lf 12550840499)) (node (lf 52232104501263) (lf 8855364999165921312826) (lf 52232104501263) (lf 52232104501263)) (node (lf 1153054011731607728) (lf 846766896543399972) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 12282159251) (lf 13691297868) (lf 140748629180454) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 119858981978166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65427317923927) (lf 1144026463994839116) (lf 65427317923927) (lf 65427317923927)) (node (lf 1040507) (lf 138001326506044) (lf 1040507) (lf 1040507))) (node (node (lf 87650737709102135901454371) (lf 1144016568389681157) (lf 972880879779774524) (lf 87650737709102135901454371)) (node (lf 1564735) (lf 15436021862) (lf 1564735) (lf 1564735)) (node (lf 2097368) (lf 9371927891819419615318) (lf 2097368) (lf 2097368)) (node (lf 3244303) (lf 1153025967607234572) (lf 3244303) (lf 3244303)))) (node (node (node (lf 204807) (lf 3490125) (lf 846758099980615700) (lf 204807)) (node (lf 90673421238057828838834188) (lf 1080990363466727526) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564270279) (lf 918834387595395126) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 1022413882368851988) (lf 1941613) (lf 1941613))) (node (node (lf 5435957261) (lf 3375485) (lf 101161244229664) (lf 5435957261)) (node (lf 93091568025198314593337380) (lf 8412643133699505373228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62127843434573) (lf 8412697184591615311930) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007219) (lf 1022435873809694758) (lf 2007219) (lf 2007219))) (node (node (lf 10268893333) (lf 15301910628) (lf 7674728336952530599984) (lf 10268893333)) (node (lf 101717107974313) (lf 138550948364346) (lf 101717107974313) (lf 101717107974313)) (node (lf 1108004270019068102) (lf 8855419053356566134862) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 141304224653501) (lf 1022431477910601798) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 125905692565667) (lf 1135019265344110668) (lf 7969930297422576746566) (lf 125905692565667)) (node (lf 4094107697) (lf 9297978767246163886132) (lf 4094107697) (lf 4094107697)) (node (lf 107598678076771388835266596) (lf 1026940569861783642) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244315) (lf 891790796242812942) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1253521) (lf 3277145) (lf 747680007824130070) (lf 1253521)) (node (lf 6936768500368374268044) (lf 98967589650476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698537163) (lf 8043744286519220420662) (lf 14698537163) (lf 14698537163)) (node (lf 15906676941) (lf 1022420479572934678) (lf 15906676941) (lf 15906676941))) (node (node (lf 3422773267) (lf 131950455947269) (lf 108857959956512) (lf 3422773267)) (node (lf 134702322458773) (lf 8412697176895033917484) (lf 134702322458773) (lf 134702322458773)) (node (lf 16174948497) (lf 8412643151291691417676) (lf 16174948497) (lf 16174948497)) (node (lf 8389566565) (lf 140749300326448) (lf 8389566565) (lf 8389566565))) (node (node (lf 1794203) (lf 16912539772) (lf 846777891189915704) (lf 1794203)) (node (lf 94905178115550791936065562) (lf 126457662455886) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1794139) (lf 1026938369496236116) (lf 1794139) (lf 1794139)) (node (lf 9445881521099734106302) (lf 6493893502061884063756) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10847144912192706764806) (lf 1144027564110495822) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14161633475) (lf 918833288083767348) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846502) (lf 1135032458745413732) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3162407) (lf 7010591488410552565774) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3277113) (lf 140747018567694) (lf 1335431)) (node (lf 11342766245) (lf 1026938369496236039) (lf 11342766245) (lf 11342766245)) (node (lf 98531217785703672605851654) (lf 8855401024664405458996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893027) (lf 846753702403866636) (lf 893027) (lf 893027))) (node (node (lf 13624270987) (lf 3506533) (lf 936833390257373210) (lf 13624270987)) (node (lf 131953274978448) (lf 8486313016404165951532) (lf 131953274978448) (lf 131953274978448)) (node (lf 114912724033677) (lf 918836584202731578) (lf 114912724033677) (lf 114912724033677)) (node (lf 7583965233) (lf 124806918242336) (lf 7583965233) (lf 7583965233))) (node (node (lf 99516071190675) (lf 1144008871808172039) (lf 1153030367264423972) (lf 99516071190675)) (node (lf 101717107957911) (lf 119858847760436) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133264076821) (lf 8855464088253328293964) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986667575) (lf 140749837393976) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403111055) (lf 918834388602028086) (lf 101161378742328) (lf 10403111055)) (node (lf 68723570810925) (lf 125358956118106) (lf 68723570810925) (lf 68723570810925)) (node (lf 52232909938767) (lf 1144040757645852756) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227913) (lf 7010555458514021908492) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1351813) (lf 3227973) (lf 7674638249566820237332) (lf 1351813)) (node (lf 12550758563) (lf 1135026961925505114) (lf 12550758563) (lf 12550758563)) (node (lf 4899528773) (lf 1144013269855305780) (lf 4899528773) (lf 4899528773)) (node (lf 1941707) (lf 846754801915494414) (lf 1941707) (lf 1941707))) (node (node (lf 9961593089371192508422) (lf 3359091) (lf 140748628738080) (lf 9961593089371192508422)) (node (lf 12282388643) (lf 9371783753541599313964) (lf 12282388643) (lf 12282388643)) (node (lf 100949364644899552838074382) (lf 981886979388637242) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 958547) (lf 1022425978070679588) (lf 958547) (lf 958547))) (node (node (lf 7896026202252887867526) (lf 13825064967) (lf 828759094633889840) (lf 7896026202252887867526)) (node (lf 3825655861) (lf 12214796342) (lf 3825655861) (lf 3825655861)) (node (lf 65427317907527) (lf 1026933971449708622) (lf 65427317907527) (lf 65427317907527)) (node (lf 2089211) (lf 140750105829436) (lf 2089211) (lf 2089211))) (node (node (lf 12013854883) (lf 112155823800327) (lf 140750105591868) (lf 12013854883)) (node (lf 69823216705591) (lf 138554572243056) (lf 69823216705591) (lf 69823216705591)) (node (lf 827491) (lf 9298185951520720978006) (lf 827491) (lf 827491)) (node (lf 3195157) (lf 140746884349964) (lf 3195157) (lf 3195157)))) (node (node (node (lf 598033) (lf 3244369) (lf 140747421220884) (lf 598033)) (node (lf 103915460059301) (lf 1144040757645852679) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663051) (lf 7896134305132256542774) (lf 1663051) (lf 1663051)) (node (lf 7584194605) (lf 1022424877485293588) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731956877) (lf 3473789) (lf 936852081955274784) (lf 9731956877)) (node (lf 93091568025198314593222676) (lf 1026915279752036396) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12396576851988690042896) (lf 9298140900131284402234) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056419) (lf 828759095103651888) (lf 2056419) (lf 2056419))) (node (node (lf 14563877013) (lf 15435874311) (lf 1153030368069730352) (lf 14563877013)) (node (lf 833265998702641304) (lf 117661435084876) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1108004270018969750) (lf 8486529207877977800782) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1153060609606910140) (lf 140752723689542) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 125906229469349) (lf 1144026464598868044) (lf 972886377472131142) (lf 125906229469349)) (node (lf 1441185969646010416) (lf 837768492375031860) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1062975421309026468) (lf 9298194960918998990938) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3244321) (lf 6789140487533087719438) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1646745) (lf 3391835) (lf 6936804516513626652694) (lf 1646745)) (node (lf 8707709974640019669132) (lf 113261241024556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8043708269824413548682) (lf 8412697182392592056374) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906480301) (lf 1022435872735952918) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013707411) (lf 11543830572) (lf 6308986912) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 9298140892434703007788) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6107603027) (lf 981896874993287244) (lf 6107603027) (lf 6107603027)) (node (lf 7852564533) (lf 1022420481854636088) (lf 7852564533) (lf 7852564533))) (node (node (lf 14698111115) (lf 17046757502) (lf 7969849224932702535736) (lf 14698111115)) (node (lf 105015911276699) (lf 139651802185806) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 1135024762163740756) (lf 52232909840411) (lf 52232909840411)) (node (lf 141304359002353) (lf 6789068428839538032652) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 127005875298467) (lf 125353251864660) (lf 127005875298467) (lf 127005875298467)) (node (lf 55531042054213) (lf 7896134304032744914996) (lf 55531042054213) (lf 55531042054213)) (node (lf 8121016421) (lf 9372026979807314968678) (lf 8121016421) (lf 8121016421)) (node (lf 3309863) (lf 1153022669206519822) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p35107 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x160a931c74d11cb498c4724859917a21629a8c3bb12614d3e2d08764a69b238c3cb83dea5571cd4955874ca6971524375512fa25e17b48e65349854e0b5a9a3c03d007e0adc1d18300913b227445e8816a68b08bc1c792e2a687226c4688806a6830a9419f83169187234427d88c2a63f4c7c033533f80ce4c7c056533d8d2213ac358533b80e201d414b47778d1e1dda99cc64904f54cde34685f6a66b445c2ea918ca66748b44175331874e09fa997c8bd11391e7e464879f00cd4cb643181af105a1f92983c4e1260e019a984c06726120732995c89b11a22372994c15901054c9e2a781aca64b21c43e3c8d30f8d230646d88c10d9d1e863d08066a64706bc989d3130f951efe46a87bea643019c054931fa61e1e723d4c0ed025505be0b787a8a63b13dc041531b87762f1a40ec8d110394c6637f931791a2230e46186cea62b1f6c3d9c8d30f6521d643a931391921f7a6a8d3131aa236d2989c5a10b4a356a988c3bb077a3122987c8d50f514c3609e8336816702cc13e4a31946628c40414d4b8b42168c6a5530b80ce073c984c7ed0f391e863d08117116a1f0292fc06724be21da983c79f1192217a982c29501054c0e11482968fdf23243f7530194a6295404152ff81c6020a97ec5951b294bee8fe83dea5f305840414d518b46354297bc22f072e0dd297ad1ff0df2188c3a552e78e82163c2c6864725cd4bce0ba9205874e4812978c2c505864a5a415c82b106e221a977c73b077e4aca437c8d110dd4bb60748082a5d720dc41548a5917a2292937c73b077e49ba472c8e510421d9e39b87670d920dc2974d22d11ad4b9e36d877ca5cb18f431c83c723e94b8e39d83b924dd4b8638a86890ec94b7e32586e50b214b761148362a5b711b4250529b8e8647dc1c391f905860b1494d52d98fb61f4e46987d2a5af1f8496ad25f00cd47de3a18653047e09048fb52d38a0a15123ccc79910094b4633886b0a59f1a143b248b1916218da966c68f0ee94b2e3ae86d50b154b263918774a5331cd438b87688b271d0c37482c3058a4a642c948d98e8606042c7858d0ca61ba41c447938f262362963c2bd24f14b1633984f1094d4a0e39c84630cce4a0a961c7450f0d4b060ba92b0a57b19fc95e52bf84760e9c95ec0b704f921f6473887c8ed71cdc3b552bb8d161daa910c74324414ae6347877aa56f0f8c95ac8d911b620c2959c7190ed149ce3a182bd24e54ac63a182bd07820e0a14ec743078a1df214cc29d00f20a622afc72b027a0cea2acc55f0db61562957c47908ea00ba956c7370e964aae93b92a98e6e1c5434487668bdf17042f752a78df2305a3aac6670df21d52952c21f0bb922b63cc88ad0c6d491e3399247040522162e485cd04051e563ca8884a547199c2cc92a18b461cdc94f874b11ae1e6443e88e510694a7e2d184670d161cdc35d86bf0eca48a42c0529d91b621fa94dc47d253311ec017529788e611bc01752958eca48a6914887e9147228c47552938b96173401752918a12164a947c7170b4a1d9242ac8bd10a94a3633d875ea517060c0c3802e9173236446d88b8a51347ec45b52878cfe4902942c4ff0b2a1602941c8e90f2621fc472879911ae16643a586bf0b0149b631f85c924da177421386d10be94a06342927f8e6e1d9a936c63f08da11d4936527d85121a8293dc5c70cf2490293cc72b027a0cd293bd26311c9228e46888a286bb0d7431b527581ca0a7a939c3c1070149c605b827ea4df0aa41b8526d881a177a935c4fd0a851d9639b8764a4d321f44738852a4cf05841b1526590fa498e47388d6a4c303ec092420180a2080240fc067103e497e45a87a0a4bb0fb421a4303807e087c0dc81e685f30be436b8302a4b701441108200a4b31efc0b7c8d50fb905b6284858c820305bc004816c81ff040407f86eaa4af0adc1c05255856a0cd2929c6dd0dd2155a928c21b043a4302927c03d02ba020a2f8c5c90be21952926c1b903c9492e02983f308da10ca924c0510472080a923c221043e09e2876c445089643b20dec1bd04854916227844b21dd490e2298455094149063a1823b0ca948fe2368654a47b01441118082a47709a415052398b921cfc39086ea8fdb23543f65237843e01440dc8204908f234c423523589de020a919c73d0cea1c0c3ad5231a4261d4c917c8d70f32208445f83710c621b3a909c61f0c4a1b3c1b888c311a220920c4c741242506160c28189005d48b64738820a4571cdc154871906f248443b352298f2623a2905c5bf0dfe19949055227867e0f82912c13d0ab5488e43e84ff08021e6443285268bb7171c2ed522187060e1436b86410ec1487e39586eaa43b070c1418252a4370a0c12a48358e6e1a2c23387650d8e16023cbc797106948663a8862506e1485e204802ea42b1d04284921388ee162a906c6fb0cd20e7c3a648238e6e48343cc88d72412208c3c988e90ed21dac35d861d0e9948261b986c124114846474920f91b6208a906c737104223941b986c90ed1482e0e585d6a4130dd4312874ca40f1cdc43e887f0f321e4c46b88e90e9618743b2520584760e12457c63711d20d7646d88ae86b70d7403e835aa4071bbc333874ca4031bd41a78732a3ff1ce427f85970b0147f641791fb91ce23928fcc5910dd20e1a8fbc5910a1e144401751f58e4a1df28f9c22f1519) (ReplayFast.packedGroup 6 0x19fc05b84a6a78f19a41ce874ca40f481c2c086230c561d2c93b8764a78b1c0498b53bb8df2165c46392070b0223a49dd53c3906e217a9e0c74b277f18743b253bda3f616049ddc62b0ec94ed620b85f4a54b17d42fc8639254a4ed410053b9a4ee1d329dbc86b11c14ed60dc85dca7670fb421953b18e9a4ba41b953af8802149c248885510d14eb637885050aca48629d5c6930e42115c2fa53a98b2e198495050618a4241829d3d29d0b014e962b28542a74719d438187588fd31e543f4538b8cea4e2a90cc40124314e863c988cca73f08ec1c3539d911622029cdc3a3070d4e663ce87ff03e148662ca921911354e5e0f082faa72b23a494e889aa72749943a953918802474a463d29d0f26231a9c7c78b0f694e3609687c70f1d4e2e38185daa71318fc3ac533f89ca4bde23684caa5eb149c965c86b113d4ace333874aa50b199c2cc924724ca1d2a938c697259149b633d8758a48f14142cc923b88c61602918c6470ee907ae11281eaa45713fc912c4670b01486629388671101484e284858aa41319843a951f98d2e1dd28d1c86f0a85133632384cc91cf468c39891ee91ab0fb421b48d38f121e3a44dc46311352346019933e919f1cd491848c98e6a4862463c73525e9231602892468c43188490948bf8e6a482245ec741259522ee34a926c916b1d0c8fc48358b4620d2459c3bf245522c639592248f53011c3d445838e6e160a455c73b25ed22a633f9270914f1cdc959489b8e724a1244bc0e524750dd639d8374822b00d408a41cf806e073a0e8c03703a1073601b81cc880b00e420244038072100a203c039080d02a601980a8815700cc05540ad806602b2096c047025904ae023812a825f011c0974129808e04a208cc035023102f602280bc817f011405f40c1808a03020f9c04903e507d602481f483e301240f841f9809207e208dc035023507de02481f6822f00d408b441f8096107a210c04b08411076025841c8847012c21147698e6e1da23f3c8e70fcd0fae47383ea8f47239c3d14013916a004a420c8b510811ff645a87fc8fe322d43f847ad916a1eb2430c8b5114d1ee645a87b8909b22d4430484b916a21323c6c8c90f1920fe464883e8ff723243fd47cb91921f2a41bc8c91095206641b8818901720dc405486b912e21aa42bc89710ad225645e88b0912722f445d41b791a206da445c8d1119d2056468881490cf2344433488991a2226a416c82d11292116416884490f720b44554863905a21ea428c82d10c520f641688508f4b224c3d24839912622a2406c89310191ffe44987fe8fe7224c3f9478b91aa1e2a408c8d51111203e46a883c8fab23543ea42b391a60aca11bc8d3046d1e2646987889007234c44547f791a61fda367c8c70d9d1fa646286ce8fcf22fc3674637916618da1f5c83907d50ace40782b28f4b20441594237900608da0dbc7e9036d1e8e3f381b680cf1e94033479d8f46019a3cdc79d00cd1e3e3cd806680271e3c00947918f22004a3c6c78d00251e2e3c58012a70f100433186fd092a029413f88db8386175a43fc8e911b621fc2c452bb8e6e4aea1b8c73b06e10de639d837886e71cec1b943778e760dda3a5c7350e951d4e39a87528ea31cd43a852038e6a480a3b6c7370ed9161639c85848b131ce42c445818e7216022c3c7390b0d175e2df85d6a6cb172c9b247778e7e1dda99bc5c9266d4d8e2739362a57f19fc95f53598ce24d62902c74324094bce3a192f2a5731cfc95c52cd8e7e4b32964c73f25914e1610f8200a54b171c9525261807a498292ec05324b94a3639e928ca51f1a2c94752918e824a420b6c74102d9495e3a19256a49b087c926420380a2080a102c051040910de02984368877014c21d443580a610d2219c053086510e602984388ef31cfc3bc477b8e7e1dea3bac73f0ee91df639f877ca3eb1cfc8fa420780a2081a0f2c03f03c9163e3a0858e8b1b1d042c643898e860e222c5c7410b1516463a085908ebb1cf43ae41c18b9a07021fcc5cb07f1031e02680c68bf717242fd413f809e04fa05cc03b0171049601e81248bbb171c2ee45e18b8e17822fcc5c90bf117de2e485f68beb17242fa41e3807e078a0f5c03f03d5079e01f81e683d300fc0f4440f8082103a206c0410819104e0208412882301042084415808210521c0c74307010e0e3a18382870b1d0c1c243878e860e1a906c7352419177e2e385de8bc7171c2f147618e7a1d823afc73d0ebd1d6e39e875a8eb31cf43ac536d8e6a4db29b0c03f26c14b7e3a092de910b014444247898f12004a04fc09f0ca94e0e03381150f7e1e729c0cbbf05122a3a9bfc4370b960fd4375537d8dd60434051537b8c9a090411f86eb26f3142c286802e8147193432580a325254dde872917b07ba453a9bac02b004611fa9b9c19d032e025405c53718cca072c129536f857a0f042af536d8e721cdc6f5536b80a615629b4c689177142ee87885d521754d9e23c80c501454d9622b845b07f14d8e348846d099d4d86036801f03cd498e02780510675208639a92628f331e64410535f8dee19842df87351132204c46b85d705ba14943a9535d8dee19843a6c7350e994d6e40b8809917a20229acc03b008213c4255535788ce47fa9aac69109d613428fed1fd07c11d3e39a874e84b7096c32a53538d1a1aca2c1c5050b42)) (q (ReplayFast.packedGroup 6 0x40447278e4d037e518c197810706560c9480183d31ffd041e02590111c9a06fc72780491fd617cc37583f5020a518c083813f1ffe01fc1ee84330b763fcc275943ea8c7154c2aa86ea837f01247f5954f065206fcaa894631ffd55461ee925b1fe5553e11082232a9b3fcc1ee8ffe943f1f743df8114820f05641af813f0576041c375432fa03601247f5804b2022393c46a9007065e48dc7f085e10baa280450f856514990cbe027832f06524dfc22a85baaa97088c102526182ae4982aa4c6fb0dee2c82aa3c2c3047e0e02aa2c6770812178aaa1c67f04fd54fe35686a70ca9164e0c585932a7d5506238858eaa7f062c8fb83888b271ba42c9553d82c654ee2828588a7ff0ef4453834927fe23aaa9cc3c323e94eee27f85a3277554de38c927ea7a311b427393d0aa6b1ee43ec540b8b121e54477928ea48f491c2cc940aaa674ee43b246b983964fe235bc6b90c721adaa98c67109e21ac2a97d2650b0d54b634b829caa570a9438f87e6a617085c985534fa7421cca2c9c59108fa164a8f7c4310e4e155a8eac717269d41868ea906123dd54a697588f124fd549e1de927eaa4b089414b5523856a1cac19a5521a4fe18b41b8551f902a222c98b82d90a2e1ccaa8ec28904a54d261a79348aa370af41c0436f8c620dbc46055198d165272a8bc68f259154563988526aa27516c93f53f9a91a0a949fc5511a65e220aa87c857113d543615287e6aa171a141dd949caa130eec1179498aa0f216425c550586920ee49a29333a6660f7aa81c73f0e4a540615a86eaa9ff0a241ef54fd845e0dc296dc4e525b553ee8fd927ea9f30aec09082fca9ef1bec1ca874ca5134a243b24939926e24e49f88b6091b70fec46d54098cf25022a7ac6f90e9553ce1e3813ea983530420654f1827e041608381050dd51eee20e84ab907a1eea251c4ab0c7e128aa77c0db265a137aa76c2c3047e0e1a201c43f07d2045ca698402a9d717b40f954e98fbe06ba1afc15904460c941af523f8822103433b923ea9cf1f1c09454e58066035c3c754e38c82194c25354e185da0492a6fc7070bc5134641e87d0899b1334268480d8d261df2148c79d101a0a42985c049006e06c498581f30fee1fac3c7860d039d5176040945ca87f01f4a1f54dd8252003c0f854db848a0a62a6cc7ab0155535e31c8647094d528e2bc94a2a9ab051c46854d3908a1f12a68c5fd1b85533e41783e0a61700dc30185fd261553363f681cea99711143cf54c981020a7a913d227256a531e32d86fb07361d32a62c63f0ca609e2a61c67d06731c143b0433186721b74198548781be521aa60c4e50865042608486ea8f5f038c26180c6837703b408b40658376079a031c06300be01940e687f30f861ebca5fc115001202a2a5ec0ef022d52ee3dc8890a973027406354b78f921efc08b54b58af21f5aa59c009015552c60e894af83ea52b63fb87eaa9571fcc3e154a5810e5292a54d30f0f69529e33c865504c21772a26c115289a04aaa52c0bf294a1ed23ebc0f302d604ac3e587d6a94b4c3c05554a3811202a40b587d30f4d1d9e8fd922d0ecd5286418882f241e47ec3b3549f8dce1b6419b549d8e76526c44a882711da1d9aa4dc6c50d96526693f9497a4220dc2a4ac4770b21524e11d939f074e0adc161827d04fe524611281e6a91f089c0f2548d854a0cfc16b548b889a036c9834aa397d20e3c551548987320e3455e5487812602e2a42c46d27914f7e2d093de982f1bf437f86f1182d520e28284fd1b15520630e927ea8ff1f9c465547d8552233aa3dc6c906e151e60798128a8ef033c06690c6a8eb05741748362a8e7023c05f547181b603447e9546f9eb217b476b546d8a3e045aa35c22928d302dc14b54678fe61e72a32c32328c705641b054618cd21be43a6545f905a1f42a2ec07f06c1235622988d4a8b7222c475545983620732a2bc26703c951560708296a8a719843348aea95270e741c8839b1525514611d8384a89f0454a26c7bf0f91512e40a82d8a89319041c354478dde1d3aa22c6632845510e3d687c0a8830a9c1c68372a87f01dc14f543d88c61252a1dc70d0ed150e63338750a86f0cfc1528318a86b08ec1d3838091c323bc470876b0ed2187435d874aa86719241c442df83860b7aa18c6950e4e10c42fa542f854a4c5aa16c6f90e9d50ae15f8202a85318943a9542781a602b2a12c1cb05ad501e3339406960719843348b02a84710042eb540187465002913c39b244d50861a48732a83f35ac2188dfca83b4abc32a53978e0e4e5aa0dc74b24ee1da2a0cd37b070d505e272846d27a31a549e854158e0e176aa02c6fb0cd25012a09c093005d5046334874aa81f1c9c2fd540d8aca149aa05c667272550260f085dca80f19a45665405873e1d4aa01c5c10e3a4c5aa00c2b707054ffe4458732a7fb1f9c46b53fb85520dca9fcc8190d9d4fde15b82fca73f0e9c9cf427184e219529d2c4fd27494fd60f086790bc54fce1d28760a7e3060494d53ef88e24f229f1c18127c54fb633e93eb87661d829f4c38f045e0dd29f3c88b10494f9627e8526a7c711c42c853e18f2a23bc3b453df8e1a1bbc90353dd91d21e4c3a553db8cc21bdc3a553d98476495a9ebc1d504f14f5627f93baa7a711c42c553d18862132a9e7c3f108194f3639086930ee94f2e0528256a793) (q (ReplayFast.packedGroup 6 0x51b6077814f28d9595e33986b4acab0b4c08d56538a4a56a2b28c6390c9209e2b27c7f30fc5593607180c68217039c085564b893e57dab00c7ed2c01592615c802eac8f03a414d56458d2211b43388654ac87199c2318599092154161c79504ac830ae415d92aeac7f4e7c920963d82fa58ee0bc9292a7cb166c9f2563988c21242b1bc289278e22e645c86a0ac6b172c2e486e50db2155cb19c45508691b1606687b701811b0e34b869316ed18de36286c30c6d58c61e09400ac5f170434188ac930319d44c05257a4ae1c14b16c6410ec158ae478876aac534cbc2eb51e78dae0cd28efc6ef2a65406680c91e70962477ab13c1cb220d564e0769592ac4b111c1f484af2bb506ee0a181baac474b5443bc8770add492e26688d52bee492c34a84ceac431034afb83ef099557ce98795f2ac3f19b42ee410b893e02e2084c10b02115876246961b810e032c05556198cee1772b0bc2610ca9585625795ecac2706c40f856118072111c96a560f819a57aa00bc01d002e057c22e8082ac1b115c041560b8af24532ab9d5730155582622a84c3086520f641e8066ac0f116424f840cac0b4b543f081aeac07120420642818fb606ba13bc2770c820a02b00c7dd035d57fe2978574abfb13442104a1f943e06baafdc1e300b2079aafcc45b0ae957de1f68453081952ee06884b50af202fca5d85acabeb035c24480aaabe7022405555f18296577aaf7c7232b8957b6220841cabd70514991812aab27050ca5b9592abd312d4a5255e7810e579606580beabc705841b055e188ae10caaefc0ed2b5157761f495db8a821072aecc7250ef1575e34b877aa997012ca6555d5802e00740414015802a006c04155d3888212bc26f54bfa61e52faae8c48f0155573e09282e105e21baaa5ec14b2979025e04b80990ca9573625a80beab9701e404080b9004e10323d0c0350f4157261f485ed083d571e26084c50ca9571634b877cab870f1c10055c18dde1d32adfc3bb045e1d9aadec719077a0cfc97d927ea9870ebca6143f187e2104aaddc66d2679132626384c90ca956e629d812a8937039c24d80990171096607782d302290946128862504b156de28f8875835e21d42b655b580fa0204208802b024956ce0168029082201fc09255b180f601e4208802d03cd56be0a280f3264604a2aa7d54f022d56b610581b103a156ae11385dc8fd301dc03d857481eb03cc07a87e90b0d56a60d79259022d569e04780bcab4b0f541e78ee49dc33b8477283dd1dfd3b861ec83db1dc1568e04d9292ab43013c028949eab3f394c75a8eff05aa3962722c0cd1c8956768fd8768ab3739440a78eaaa7d719f436993ea9b1f18046c755998b8e17245078a030bfe2812acbc1432b2703b409455798b92564cabc84011a5e56562fe8d28ab27182c2ff8d2708023662ac8c2d528b1563e0a9814b1cc9563601f803b04fd53460698e5d811202a26e3c5c70b9a52426dec5c70b92371ca688dbc9ca7563472e82cf1ca5563616882d31d71562e10b82111d655626227844b1e994c260d89308ab0f034c06d8e28ab0b1e7c3cd87ab297f1efca5f5567aace35f2ac1c2ed2aa5560604980c6aaff1a7c1484ec984360844764557d8f9a04aa6e1c07900ee0d8a6e0c07f01020d8a6dcc5c70b9236e46e1860b1b8155ee2bc8e80aaf3171c2e48da11b37364c2fe8d9a9a07341c68185ff1a014c9609593250ad955de06980892aeb02a4ab9c16f035d554e2e385cd2aa555c69168812aadf130c21a556d8baa3a92ab5c145025555a60ac9564aacf171c2e48d790bfe35daab2c6d90dca156aab1c0c3099d3dae7aa85211ed555862e385cb0821557e1868e6aa00700f4801555d8b8e17246cb8da50bfa367aaadc8e92ab3483c1b955579d5a3c4c1ee8ef2aaab1fdc3c75553844e079aaa8c6ff0baa0b5aa04cf5d1ed214ec741525f8442080a801c0fd012a4a4a727c77f2599265e1d989818e061d82420c69723e90bbe342870d24fd04663839408800f011c0038fce820f497c2b640598cf2176a02bc15b0a9e04fa003c0491fd6012c8088107000e0c947ff80570e0e17cc80d811908a6016208cc707009640445008059a00e1cc47278a0d1fc2148417b8fc280af012c80880570be6406a02bd2611f8601247f58007064a3ffc025901100b21484803845300ad01663988a0c80af49847e1804b20220fb44cb4007820e012c80882ef0a9e406c42090031f86001c80383ed14021c1c4cb4007a0063f0c025901105de153c80d852f00923fac29080571302001c2e783031fc20b4c1af8ffe80af1484297800500ae016416481192a9f1f14431856ca0072104025901105de153c80d810724c20bdc17887071fc23ffc50090071c9f1cc42ea8a4c94030fb4208484180964044177854f203614bc0248feb0852114c91b90071fc21754003851d203d001e003805700b215b4203884110ed0bbe02590111c9e406c177807f0102114c09f900701f63f0c2908a0d0e620d847ff42ef9c9e406c177813f02ae05647e18fff0e62283428f901e85df041c01580fb1f86265c3838411200e14845068a010e6217547ff82ef1fc1265e08380491fd60d7c7ff8731141a265c29082d3200e3f842ec84109c9f012c808815b037d041e0259011020e17ce0ad832f8a9e06fe22b8574820f3f740248feb0096) (ReplayFast.packedGroup 6 0x413e82787830f0a2f1ab8ac0e5017148863358894a2a30e8c15b915102ea0e1c320864904824c0c0cc80b9214713c435a504fa442413c851518787de11fa852d1890a3e14948c3504f878a4292825d04b0a3a413ab87c0b70339429697990a4ada30e849ec50a58f024e040ba90a4a2a301e403b8360a14b0f14852513ba27630f419f8c96a2770d24b6850a5853250043c096d711b20d6c89d970f214a4542b89c4e5099d5c462c6858f0dd2194c1c352178e0e485ab87cc2d069e379a6f9ce071be617fc6fe570d8c163802852c3c522a615e485250a3a1460ea43c356ff8dfa1004b7f970989fe5c221d4c23b075219f43b086d702ea0e1ab85d32f10aa4e1ab84c4630b0d5c1e8b7913b07b64342b82c8a92b630894b39829f2b6203a4251570396da16545d457018fce2262b7fd5110bad428e8518786adfb18e4b78c6470941582e1f78412a1475bc414c90a2a53708a41b050a382ea0eacb7f83ab21465bf41cc8c3b13362674144929b185e4ac41ad96cf21434284883d13f0af24502851c3ab29da07a4b7e90a3187637d40e596a7220d428e14490a32296441cb80899b133a4a6cb058c2eae030a240e58df9069e44e4958835aadff0adc382962dac5a0e1ab7ecb051616182c58756f1ade226043c35373833a03949b952178cee176c90b85dcadf7076401756f987de1032b7bc06710a2137ab7acd37069e2feab79c7110aca1ccab53d6a715215bc61d58786ad9f5b9461f833f1931488691087812d9d5b2e33e8760a4435b2c9108bc6addf057c09256278732589ab76c0810ae95ba60df85f4a44305d41db9220ad970eacb6596e8adaf05d4b6b96c6adb72034b6d56eb8bfa3812b74c3ab178d5b9e1448a90ad4f0a245e05191ad4e162a78acf151e221f9a842d19d210a15048c8519b8c0237c28c4d19b20a214848c456e5869e0d245ec56e389fe161ab70c04f009a06b26e7d5f70bb50fde1fb85129ae337a46b8859f1b9d5b7e6e180c6adbb0eac4c056db8c022ee2b6cc1750705546ea8d96d78c9247d2b6ac65f04a95b4e39c84ff11815b461a78bd6ad9f1e1cb65c3b7101a2ee4b658bbead9b5a140ca56cb8c022f0ab64c1752d8d485e0ec9216ad8f0af41e08388ad8b0ef4a9b53a7a3aa14142d093a711d14f5e11c93d6988b31141dd83b918e9311666483bd18895b0e05b8198ad831c648fd922d24fe18b497156bfa6ba235c91691fb0dee19849d883750d9218b493f56bd8e1a1c6463856bb8e1a1bbc418882f0f2647eca40874c862b0f8418a83170e3e57aab5cc67309e202dc45484a703aa4a5ab5bd6b3030a16342c7851108fa00bab5ac1ff03815ace287847b0b155ac623880b70cfe12a2b56c23b056e22a40ea96acad5f00fc03a803d00e60d8417c56ad84764afc454867f044a0a7c01f80692cfa58fab55c0532d015aa60ea81c0ad4f1b9432a56a587925a8e0ba96a1856e4e7a46dc4f1016e538c25188db115148d62799234ad3f11ec23e8185005e5a760908196ad375a6c374858aad37163c2c586d50a1e0bec0ea8184ad331a4426756978de21bdc6d35695a9da4e7c0f25693871a072c3ec957126911e661c686592d1e1e643ec55bd8d0a0e6414495bcad2319bc33e8ae0ad1f072c117951cad1b0e443a688d7245a0eec38c92e30c5a4ee2b45d3b92cef235c3169676ad131394a4254fd8a124f4aa48c67f2a86524413e48bd8ebe18fc45e53b9a77249fa98ec4f526391f66153839329f9004e00987d902d5363e3058d8e81eb141c07a54198e865062457c737115d4f7632d93dcacf7196cb3d56538296594aadbc1532b6d573e0ae95cea7ff1c349ff55a9829656a2a60c4552981529e2e394a6a917054ca45537b8e864dea9bfc05326fd49be38c926eaa8b0eb4aa255e981a657a29f2c6f927c958de32d9636ab7f0e3cadf560f81e6583aaf5c0f32bd552ee04794baa3bf1c348ef4633828a06ba1b7c63306dd526e313949aa4331bf490c568385525a0ab40c6932d0154de3429536acab0534b2a4259829a0962ae6c0d12b99572622595c8ab730524adc559184165642b43c14b022d529606594a4a9d70844a7548c78b2e231a1f5c5c307d506de2e281b68f4717143d1567381ca59cab37c15b2cdd0ce61d88338a4af0e9492b5459841651624cbc675132d53860ae94e0a8af0894a2b547781a251daa38c0dd28e1501e32d94069607196c58147a982861ea244bc229112d001e02280069403114c500568581be5602420c3c7108154a622d9560901b1c8440653f58e0e4fd29d9c45327654e160dc9384a4bb114c92e524d807e4932937c3bf2a5249bab41c22f077e0dc2b40c7210be922be2e088af255159fe1e1951aa7bb4f74a9b564985765922b3ed29725e205e41c3567ba77254da9a4c6f52691553e0a7954eacf30ecc3af5677a45a0dc2aa2c70703c222a4aa2823d047200bc15d8121060159d6afb85f48b0b168c2c2482b90560ddaa4cc61d0c4a526297cc22925f159ce1128267054159c611281e2acdf154409f566d9182206c18b566b881a5864208566988ba15d2b33c67b0ec15996040807b04ce515c01280b8acc71c9c2fc5661810201fc1008029027d597e02381490f3d50560f1941503c9597610885d5297306c40e7409f81c2031ca5c809eacb71a4435a863f099d5966114943f06c1)))) (q (q (ReplayFast.packedGroup 6 0x23f437c865b0b2e1d2c46e888b06921c4c30096f30c1620745a58b51126a24c45a787230d2617dc40695451e2b07b41db9341162923f60b1871306920c1437c865b0b2e1d2c46b84ff2d420d6c47cd39f05463c52469c65b0e96235c43e87350b0e117c317846908d6119c3f382ab055a313c883829911a623e242dc5af1006216a47cc175214d234e144828f11f223f44694c4f989e441e5a38b4b196b50c45a84c4f8d864a1c93d8c4d8b922eaa553c36f2d6232d45538c4d2ec2058c14c8c4f193b0af41e194332a71313e1ad8a79189e0d3c5894c4f8512441a626d6b1196a1be432d85970e962374300830506b60d24471879709fe1cd414c8c4d051253fc76f83b7285e20345914c4d8df2196c2cb874b11ba575453b4aa78df2196c2cb874b11c61e5c46b887d09fe5c242c3862b08ce5d6455387252a362f6c5588c9d069e57141db94fe954f238c3cb88dd11162f245538c4d069e5bcca7f8c4f076e57baa8dc3c30e4a2034ae2860119f132d6b58951b2ec65d945968b450e4a1be453d83c723ea2034ae286812c6e135c3008cb4aecb058c1e29400aec71be432d85970e96237444583050692182cb79860128321be432d85972ebb1d2c47187972eb729eca7f83b7101a2d42a0cc1630df2196c2cb874b11c61e5c1d194012d5e0edc3b8941929ff0e74a7f5419856e23fc5438a830e0e5062a8dc6f90cb6165c3a588d710fa13fcb8485870c56119cbac8b4507462cbc1e1951aaeb3238c3cb88dd11161be41a487132de61ccc30a86010ad65d641ce82892c6e53bc1f3575995822b14a188acaad635ac4bac975b2eba5d8659686f90cb6165c3a588dd11162c541a796f31696058c1e39332aebf0edc406575d8df2196c2cb874b11ba0c141ad8b152bab1c4c1a4873507360a94aea575b82c60f1490257598df2196c2cb874b11ae21f446e84ff2e12161c22f862f08ce2d1439a823b074e59fc597860b285e2fcc5f6869724f55ac6b5881632d42182cbabc119169d5ac637c865b0b2e1d2c46b887d2e1204643058b6289df11c433f96b1279213bc9e996b72d66104436a81d70bb95d560a8844f29dd5d3e23b858ea5974b2c2eb574982ee5adc0ec858f0c7e1772a82c4010b7e118c2ca865d10aa225434d849088f711f423d9649005e075417d436faa0a0dbc5e25747821e14a2b82c5630b69543e1dc93faa87b543c6e1436faa0a0dbca1e96db8f0a2f02aeac6f3102a222ca8f82d90e66147c78855b582ee1632ad8c563116156ae339965709ea5adc20681d70bbd50f6a828bc69b871654a1e436fae925b6ca82974f1b860dba999c13d0351459e160802e9b871a643c3867b1b862cac548865f0c162ecc381904f03861772827c22f071a094c9ad93489b8719ec1d98997016e5d54ad8943f2e0a5cbca71970f0952116427981252b6a57521b7d74f2e925b6c1b795050d321e1c595834f16da25ec4bf86992e8e2a4414c904f0c160edc5d987030cea4ccc5d48595227e37046e195ab249e020c820816122ce15942908b9d22b24f3c4585601ac0207421bac5870c6a0dd2b79c6f32de5503627e940cae7f1bccb9f57558cf60ecc4cb80b7257a09dc329823909525c3cada81e6aea718d41bb574faa0a1a64ba78786aea30e349a4574f8d325a9cba3c9972e8d5d3620884a2ae93541434c878707625d22ba5c1630b1d5d264c097478c162ecaba1c67b06715ceea6f82ff07f65c6e087852c86df54141b78b42adcb05dcaa0482b90565c22999c1772e8d413e1c793330fb120ceb8d84a686df5b94a8283492e86413c1c596db2e5a2a94b9d883302c62094971836f09fe13f4580816d15e95d1e0d481ab24c25cf6a438194a09f5b94a8286990f0e413cb9e57458c1633a2ba1d6e52a0a1a643c3904f07625cf6b9e972d1302182c582573d8c16260467456e5aa0a2d0ca8286990f0e0eccb6d973d2a0a413c1dc835b2dca0f248b7838d16555cf6a82869929861e1ab6dd04f16b2541682787810f065cf45e18bbf2db62d5c9c08b412a0a2a3ab9ec78117861e043c18bbf0f025cf4b6dc3c72db55cf63c0904f2e7a44ec5ab824516522d041c6973b1066058c41292e306de13ec27f858d174d5cf63c0973d17855d062f984cca46b05dc97350a5816e429491a573f8b821c3cb6947918fe61e42b9ec7810f065cf45df56a985725aa2b9ec60b02322ec2b9cc6932e6f1c842fb53f98aca14a2419c3b9071a20cc1ef828f054e1bccb9c436f87720e3441983df051e5cec38982a70e761bcc318836f0d9e4fe440d88192e6d5cee1c682a70de60ee441993fb07be20941479739902a20749a4973785b2044c98548338e260e34153834f0e7620cc418951f241e18c49715735a4c20652a8fc6f32a3d4c2e389930b26815cce22d840cae131654b8457318c1e113c26e814f2c455c860578198a3130eb4b6150a5875a048cb87504ba14a412c8c4569b88ce161aaa1c3ad2e625adcb4d81d52e425cba91ac67f0c92535caa1958d03b648d2b98c2b504520c8414f807100d25adcb54c2392d515cbe31f865304fd5c4e2369712ae5b0a24a82572b807e00ec13b4485890a1a82b94c4ef08215c9e272972588da129ab91c2772e43063417c571fa82a177ab8ec63f0d695c6e22f8586adff1654b7f542f8e2650bab8cc727266d5c5e03e8077052d) (ReplayFast.packedGroup 6 0x24d4498802e85670acc23485ab8c022e843499539166d0e869e392b529fd0ace15983a10e26196c37c85ab11ba238c40a881d11161e5c39994ff0ad623e41c583df051e234c23483a3153516aeae093c7071623e2234c1812a810ace15983a1876e180446c880d17410ace12287130df2180423488dd11c6205440e888b0f2e5bcc30587330ad622441ef828f11a61c2ca7e82b307422c72234c65b2b82531c1c582b317422c7c34996ac856708ec33f873f08e24f4c8c886e90ee60e02155c01106de0aac234865b056618045a8860b165a2d344988b4f126a5adc11c82bf03ae5ad224bc1ff2d6d11a632d86f9092e11a447187970c0223f41db880d0b560edc4068b3b2a722a2434086c309ae58da47ed4ff14f20f0c40688fc88d31be43a5859b08d1125e3058601092e1a4c39085f70bea54e49c295f716721a7633c85de892f2cec15e83c328690aae00882ab06de196c24b82b385661a7247fc55b03da049c18d469d8df21d2c9e3859b1561125e1b784972de61a741b786f90cb61d2c46e881d0e26182c30096f31e29234e152930b05ad1a762cd8ca3194212ee0bb816c892f196c37c88cd0f261d2c2cd8b4485570044389836f0cb61be425d88d30e962374471888b0f2e5bcc30087330c2a185c2b5869d0cb61d2c471879711ba207446f889310aa0aac1db880d11fa0e7414483e709ba06bc3ef88ff2c6e125c340879f0efa1c8c51148ff901a135c36188d90efa1c8c6d748fd91b22be2155c65b29fe23e41c583e107be0a3c34f84970556597ca7442ab86320c6c15580492aaa07ca47cc8ff11f64fc454248d38cb61be42cd846911ba238c44587972de6180434ec8d329fe2b1c56285a7830205b225dc0110e260dbc32d86f90d3a1d2c46e888b2de6180430587330c2a185c2b585a70975234e1db880d0b5734544e789cd0b25169e1b788910df2196c3a588e30f2e237c4498855060a169c1ef83e7076e5b441ad84dd035e1f6c40185ab233d137626e80d30d4218ac249489187160e6c38587a583025c42385cb1f02322e7a2d3c36f0cb60a3c34f83050b4e0edc1e696d106b60e9c8bb45a786de1be43a588df10aa125c14188dd103a0c140da870b0b4e118424980a5074e08ec13b827d270a18e433c973717551c2e87f83db074e46ea24bc0390066125a0dac891111e06d496a469d8b3612ee1d3893888d357049e3838b120624149f88ac6846f4c540d741b5acbe012418d401186de2a9c24088d3002208dc234835306a20d3c37c859709fe196c3a588dd10ce546c471879711ae21f446f88090e6a24cc53d839d051212ec2c3860116a220341db83e309b65b5431686312c6e036c30a872f036a1e3a26dc08901a655ca25dc289073a18d431584672daa58dc06b86152ded11a611b801106de1be432d85970e960ace47187970c025d6a11bc01111a62a9c240836f046e0acc3008163193a23e459d42b38df2196c2cb874b11ae21f446e886711be202427f85870c6a18ac23484670c021b0ca9c8a79073a0a24b6a963701ae182c30a873109be313c293423786de1be432d85970e96238c3cb88d710fa237444584ff2de6180411b8163193a2ceca0c8a78846f161c23386c32a7229e4a7f83b7101a1df43918c788023234c553836f0e1612ec47e8933046e1be427f865b0b2e1d2c46b88df11262374300893306a60d441a788672a36120443787350c161854398872f0a4e14a407782b316a21a4c39085f5082e185430584810cb61cd426d86a10c4e1a1c3f391070a8e04a43e787c90f4a203c008840489b72d4434987210bea105c26d91070a8e15fea2781288567019c3ce88450afe101211bc35306a21be432d85970e96235c46e82450902219c1478236836b1f9c45680f7036a0aca11bc6f90b2e13fca8d865b0e6a182c30a87310d3a1e3c0338527108a10142e1800d002211a411b88ac8aff170c00887a50fcd12ee1b788fd0df2196c2cb874b11ba222cb7988d70c0221f425d922b220d12ee37c865b0b2e1d2c46e888b2de613fc46f88930c02219c471879710b215fc8838b510d0e1a4c390880d0bea0edc20b84bb0d420f7c1f284d509b60e6c50f97050a51287e077814b143d496692c81ae89771a1c30b86152a360a3c34f84bb008a569c04787b70f6a1e7c3ea856b0a5203bc0b4551b806a00e429650a78cfe02dc25483fb2e360652627c85f107e101247ec6f90cb6165c3a588d710fa13fc2c3845f08ce313c397859709fe1be432d874b11ae21f42c3846908ce180422f88dd10de219c24084ff0c16185439888fd0a4e14a4202883b108e1f1c20f95970a8d313e37c86010cb61d2c46e888b2de623f2385caa711a60dbc62781632d421804385834f193a2f4c47cc6930e420a72385c16311f21c2c64e8b3b0d260a7247cc1630df2196c2cb874b11ae13fc11d83a7257e23e4b3f9658989f2a9c33f88d306de1be432d85970e96235c43e84ff0b0e117c23386010d8654e492085c9167523f63058c4e91a72a9c1b786f90cb6165c3a588dd111613fc1a487130c165bcc39986150c2e18042b588d311fa429c32d975ca8335d7ca7f50a791fa0a6485352878cee177a853c6f90cb6165c3a588dd11160d24b79860b060a13fc39a941906b63c4489f942f051229da78acb4b16a22d3c39186930bee203408c8f1491fb)) (q (ReplayFast.packedGroup 6 0x32860c596c692db0fec2ed48cf889e137a1d0c33f0741207e1cd839d17f62b443fed6a52da11b0e05b829889df16d40cb85632e8d00461b7801125850d461ef83e3089e087406d81512c0908ce1c5839b073a30bc58096a527b100461b7801104660d445de83b9076e0e4437c87350d861d3c46e88d710fa13bc1db880d09fe2cf439295c5176a2de42e0870f12660dac98b46c38b2e13be91a8ba286a30d445de4355a5d24f1a1a8c6f906a20d545d184ef15164f1c46b922d0ffa4fa2277c35106aa25a44b28ba3072213bcb5b8b670b36480c46b922d0d861ff60b183c725cd1b0e4b4896528822c941d696a903aa42cc8d283212a865c8a1aac3910df20d543a78af916790d562cd835506db0e4437c836d15f21894ae0436d87221be41a4871305524b8c57c88252b82222c31085150e650d5664196e518a90d461c886f90b2e1d3c46b887d06a20f1c4208b79245624cc2cf816326662e5a1a8c6f90722165c27f8939167908ce1b7801107220d4411983b9076e1be432d874d11ae203459f87252b8a2dec5db86c310fa196c39a85971266119c1b6962e851b207c1aa423384660a341e386c3a46a2e92146c6f90722196c3a688d710fa165c1e3884116f648ac499859f02c64ccc5cc423384660a3459f82330df20e4432d874d11ae48b4a87816305522e942c6816d09f62e6438f88ce851b166c1464315867e0b62146cba52dca2da2119c6f90722196c3a688d709fe165c46f922d11c61e5c46e881d102a219c42a8735167e0aa49a2950f25c6500c4678a8d02c608cc38f86c3164e489c19f82d902960f7c146828f062a06bc0f987fd0fc11b0e4b686f90b2e13fca8d918902322da45d784012c8614b4b98852686a30dbc37c80110722196c3a688d710fa0d4465083b723ea203485085970c021b0c4998f15245532861a8801106de3b7c6508ee7214320348504ee78df20e4432d874d11be1cd4300829923ea203434086c31512119c11782891dce2252650c80d1942428691a8601174132868fa8647101a0e4437c865b0e9a237446b887d10ce165c27f86010d8642846508b64a1435c2444d8f1582c64ccc2cf8b949dbf0f1c1a845fb80a2014c2fd4daf8ca609ea66cc1f10ffa1f32553c3490e260aa41dc950f2de60f841ef8319051e57aa1a8c35100222a9c1dc880d09b92a9e1a8836f00222a9c40686f90722196c3a68af909b92a9e1a8836f154e0042650c93302c6429a553c80d0df20e442cb84ff127213763008b3a86a30dbc37c80110722196c3a683b7154e137457c835119422cda1a8c6f90722196c3a68af90b360d4453c44dd876e1be41c8865b0e9a238c3cb88d7245a237c404859709fe24e453c822f05120e84b6a835127d20f8c1a984da86a31be41c8865b0e9a235c91687d90c160e4432d874d11c61e5c46b922d11be224c4048855045e0a241d0837107c6094c26e835106a60abcb004c79ac9e0742553c3b706de1be400883910cb61d3446f8855154e2be463c8ca10b36182c0bb858f0b1a18fc23b86d51662135cb1c83fb0bb62ce2650c1772a822cba63cc6f90722196c3a683b7166e2be646b922d11ba222c40e83490e260aa4a8792e32de61ccc18c82350ad61f5a553c245076e0dbc37c83910cb61d34471879711ae48b446e88150b2e13fc49c8af9154e2c4a57cc119158b182c59c4aa7869e0a9c9a483e107be0dc416c828d051e08cc0a581af0c1653343ee49398e2651f2008c011177a00445a9801106de0f0c1e288d91271288e1a496f292730f1439a8939144623744e696d702ea0d6c14c8c79158a2be45538c2919063b7c1554c79869e0d245ea4af985322b148508aa7964a0f5474e8aa6958b3c0c5928aa785562cf2511c6f9278e1d3c2cb8afa927324e44e6c175280124e61cd839d154124ce27f969a85571c4c15548f9874e1e92469c46309250aae152951e80230dbc00882aa9123057c0df42ab96aa0aac183c3c511b10aae155865b07860f1447c88d710fa0c1c5d2859709fe234a183c65b11f223745d286f909fe23f4406833f0e6a24cc183889092672a341ce8299164e0e8c8a248fd85122a3247cc6f90e964f1c2cb8afc87870f1497942ab85560f0c46c86f9076e0e8454643c3855625ac4b782b3874e4fc2155cba50cb61be42cb84ff0e96235c15582b3078621f4469cb3f0e4a3274ae281632d362dea1e1c3b707860e8455542b3878a1be432d85970e96237427f8735101a234c40682b30b2e13fc18286f90cb61d2c46e88672a36238c3cb88df114a1cd414c896d151a2edc593839d05120e84341871d280617f41f39637061e2ebc227860501b617bc33b87070bb617741fd93850a4e44940a985352c450ace37c865b0b2e1d2c46e84ff0e6a0f1440682b311a70a94448d403176d0ace1e286f90cb6165c3a588d70e6a2c9c40682b710fa2da45db84632e1258bc0b1822b07110aae15592f307862cfa155c5970df2196c3a582ab11ba13fc39a8b27054a500c1e2880d176d0aae1e296d08023004415982aa8e1718045a845ab8372080a159c349056618045a8880d078e2cb2159c349069e0acc46c83c3125e2c4c49583a327e10ace1a485aa855700441b782ab05661c2cb7286f915720e841db8601101a3362385c2b3169a4f4c28896b308e219fc39f860116a21a4c8c8823d0472) (q (ReplayFast.packedGroup 6 0xe443a788d710fa5c240b1866711ba222c8a883b7148548767738a40a2a3235c43e970908c60914471879711ba205446f885516564d24153834f05b225f41f083df022655dc06c81af0426370c24996110fc10dae008878306d62f12557c66d0d6a48742ee436ba2a224e41b780110f0650645b682c909fe0dbc37c809f07221d3c46b887d11ba219c46f885500221e0c39a866708c65c240b1836b0cda1c1c9318aaf076e4ccc5ce896d8aca25b429352638cda13544b69642955f235c91686cb0e0e19b415a88dd10ce237c4048a91045e22543408f13067a5cec0e18aaf04a53a76395930c86d71be41c8874f11ae21f4b8484ff11ba3a741b590ad17653a7633386f907221d3c46e886709fe546c471879711be21549978bb32846100474e8611042e370cb21852d0a4e247c06b856b2b0945461b780110f06506404f83ad16da0dbc37c83910e9e235c27f887d11be215433384632e12058c8a8925389aa124c0528198a2a3058c1b786f907221d3c46e886709dd44fe1db9333173924e60088783178a00443c1836f013e506449c50d789fe312c5a150ad90ce1be439a85bf08024c5c39685269e27238c3cb94349d3b13fca1184011b86149c125873107bd312e1c88c4a92730e4437c84ff258624e45a14c4b877224e2119c3c102ea4cca04fc09f00221e0c5d4409f813e00443c18b58813f027c11948338db20af41e096c7030e498cb1d409f89fe0dbc2cb80110ce213c43c186f9013e20cc74e874f11ba373c43396c70ca6312a773cb2b069e2f1274ec38b1dce08ec9394dcf91ae21f446e886709fe165c37c81630b0e117c625c4a1160b0fec2da85630a4d20ce04f881f87464b0204fc0110e8613fc1b785970ce213c43c186f9103e0d6cb678b050e9e45dc46e88d7111621f441990ad18960edc78980110ce213c43c18bc52de6435c5ce83d5227e16d40d581a90d4a027c09c805725ed312e37c85970e9e238c3cb88dd2d9e13fc39a83e107be0d6cb678dcf168520ce0b1819110652c169ac84f107160e6c773899d04764af49e488a905264bc4b3e81d702ea5a5240fc36f0df2165c0088783160a1d3c46f880907461ff49ac867109e205d4853881f0456538c3349151014a43848bb83dd04a92c163fe93590ce213c41ce8175103f24841d184ff0b2e1be485394ed0ca60904250819707f6043c090852d005e219c20488dd27b62c12119c0110f062db4008878304662ea2317c15925b908ce008878316b20dbc0088783283218bc119836f00221e0c40f4a4396560d3c9998a41ade62e7240fcbc50df2199c3a588d710fa2374445881f069e2caa40fd70902c65bcc5ce83c1266518be008878316da00443c18ba906de00443c1941904662d6437c86670e96235c43e970902c658c2119c0110f0608ccb67835b06de506437c873518961d3c46e862f1a6e316c96b8bfa8c5f0dbc37c80110f0650641198c4b0e9e2374445881511be2154b67835b0e6a199c40f8de91482290c6448c2f0e260aac152948d0e6618bc74e82d9042e3c4429080d30929207e0088783103e2d0a788c5692999207e0088783178a0dbc37c874f09fe00443c196cf06b61cd446e8f11285e2caa119c81f06de00443c19419046650049298b6ca8030edc4e68ce0a4a70dbc37c874f11ae21f41db80110f065c240b1940116b108ce008878304662d6240fc0110f06207cb67836f28321be439a8c4b0e9e237446b88e3103a222c43e879707c20f7c06c92531a6e346c62d8bfb0e265bcc15582a50c5e0c64af59124a4a700443c196cf06b62d0c1b786f90e9e237400887830e6a494c6f48c2f25af3c44155525386de1be43a788e30f2e0f841ef88d710fa2374445881d10ce00443c184ff2e12546c5e280d90e265bcc39995eb08a2086c2b5831b035e012496b4dcf81b22f14788888b2de650bcaf58a1f210e49848284c4bad9e506437c838b07363b9c61f8beb17b230bc5fd867304761c4c23186670e96237c46e88d7265e2154445887d270e5bcc3999709186e308c2b18163273e1b5c6e79252903f0dbc008878328321be440f8cf1137626dc6708cad1896199c1a487130e96237c46e88e310aa219c44587970e6611442b594e9073a0f841ef80d904365812a74c66709fe26dc4dd82c90df22afc08c8ce90802184c6e196430a5a035cac2481f86de00443c194190df208cc3a788dd11c6222c3cb881f1a6e316c4ec89dd06921c4c1f083df0e66114406c821b299b15acb02481f86de1be40088783283208cc3a788df10120e8c33381752d42429c8a88b4304561e0c40f547d869250d61ef8aaf85061ad240fd177033243841a480a507ba0954587423386de00443c1881f06de0e741d180110f06506437c86670e96237446b888b10fa08ccb5090a7161e2abc12083490e261ccc2b185b5033213dc05c423382c65c2411954198b36165c68d5403894e5ca4254471f87221cd41dc82a90e3e1884917874ca7b3192c375539b89ca16d29cbc1ab03524984b66531582ee163436a91a512fe5d245d9530b821e065234ac6950be94b9e1d69396a5870ee45a146cb8c621b2c1b847a78f121e9a95ac537262d489e2cf9356a377175420251a5807600f40ca5191889e5812892c5972dc5429e15b939aa143113c3cf4f15880258e2773c39b073a2a9276fc92127e1) (ReplayFast.packedGroup 6 0x494c277573b8cee1c1c2ed84090bba076490b93792c9204840b88139021911ce0588473094d5cc633b92972e6200bab9bc157027d551e0bb9546ae631024250496d8de625b2b94c23b052d5c8e336847b8e0e11eab8dc16327f55c46a4c93b8acbf13fcb2f52a58e4e4a92b56d6ad0eb15bee34687270be95bde93b93daad9b0074b6656f58ce61aca974c37125d21d4ab2fc5972693597c30f862726921d2ab3dc6852cf55b8e40a82d686431bcc19056d78cb61d2ab66c06b02495ad6114924ea7fb16fc9fe93daad6310ac1fc544ba8962372952c5db2bee4a92b56c6d50b155a961a183bf05521c3439d92f725ce0aaab4fc22f24dd077e0ef9414ad37166cb4ad2b324ee4a3aa14d20f0f2650a41b8568b82ee5d3ab3fc159027d59d634293dcacc313fcb69931711d2209497792218af20de2230c4612441597e39a88c1262e23a446e9480acb31a2c3b252cf8e1a4b3ab27d22923a958ee34291d48d2b1ca434a496d89fa25b2ab8c2a7045e072c1bb957105b958e634696318e52150ab17d317110216023adc70507621d6a8d1d1a311d5584633685daac0323744338528a90352043a5554783325d3cb4281aaaa4347ec916952082ff05fc23e85908bdf1a242f754f7854e5264b4594f6a76b551c10145438e22159427e886f276a150aaeac39728c12c0e581874aab8b06049cf51678b364aca15fc2bf22cd56aeb0583f10b21567606681aeab0b0db43a748238776208a8d4c4010aca46a2a2fd45f0b5155deadf8804aae719bc3bf8758aa2b1a2c931466b8cd65452aaac041007a412a23dc50d08f5550e22c84ca86bb483c365835caa7306041c386530b21547e01f803d0601545634584612939543691687d88ffb1d8c3fe54ff8632049c2ad54fba72a1da2a74c68d29d14a5694a889aa75b16849d654e9acea176aa66c175273d53262d1922aa9371a4427386b4a90b13fc1a4870d0e6e1bccb3681ed266d1b3e39b86cea86b5264b4651f789fa47daa10c36d15f21d3aa00c3ab258149f632f927ca7f3567446551f7a3ee42ee39d920f21754f862d093d48b0716849f08582a7df1ca499b53cb8d0a196c9dc5349a9f6235a98aca01231548969149224a61b0eec3868737069e0a9c1c692e72a3e4bde41292f68d9f4b9c367931725d64bde4759520a5e34aa4b9f88e8a5cf18c4a4d52d78b2e1d2a961c1ad035249ce04d80c6a4c719a41ce93b8a4ab05c4086524d832a4876b4281a6a433088414b51f7919a5bca8d2c7230ef1454603d94c8a27f0eac3af50d7830247da3bbc725078e1dda85dc6cb11810a76391829c88cb19c427397248027119400944a589ce11b42524dcf824e373a859c4e729093c4e1d682b7047658fc45481d52cf93b9e22c84149dbf0f1c8fa4dcf867a49522bfc0ed028615fa582c0ed0afd2906520836a94870e3c54d4a41919626f6389950c93731cec154871328fe0daa3a2c2b502460d6417e46a388b61052286c041007e178a23dd6fb0bb90dbe1e289cc86d71c4ca10425589fe486204fc3c7027a06b2008c011013e1e0c5e2409f813e5b9412a432189fa4fe212ac0110f062db41b7859b00221e0c12a8391013e0c840b6836b0df2143446e888b1482219c2c684fb12724c54773436b96da0e440b6836b0d462374433834f067a1be42cd858f0b1a469436a84fb0a2224e459583ad0232295423d46a386920cf4901935d2dea316c69282b525cd0dae1b588dd111629021b5c39124062db2190c177013d095604f80110f060dbc37c825509e20dac190850d11ba222c5ac81812e2205b41d1921c86d75acc35184eb09e21abc26a87830df223e41b589b9137a32f42cd866708c256ac3a58ce911be100442a849084ab027c008878306de1be412a8b5912fe25ec548818127e24f1c0b683a311ba2e74773888b2de514369e3920315a10c861c5839d157e247476f4255813e4fbc04f80110f060dbc190825506d6480c46e88e311161e5c3a2834f2de614341db88d902ee05b466a474597d6266c4ce82b28a1b5bcc1ef82832cae1924323921319aa06041d388b486d732b44ed89df056509561d682548643027c008878306de0e2c1cd825517d6266c4ce93f084ab027c008878302ee23e42c7816d0b1a5d3c8d28197033216d44de969f0daa144409196850aea5aa423d81ab034e0c84b30409f80221e0c5d480110f062f141b7809f00220dac3c182550df2165c1c8874f0ce213c41b287451b9e14341da90b30df2165c27f8c4b227e2d0a286c6f90722165c3a788dd10ce13fc27880b7160a128a12ac36f0df2027c2cb83910e9e00441b5867109e21e0c6e7918904a904ee09d850d0219095637c83910b2e1d3c33884f11b9e237c4048a43152208bc334825517661c1c3388aaf0bba535c0e193ca84ab1be41c885970e9e19a411788dd1116219c46f880909fe13c412a83b726662e742b296f30a4e0f442ea825284ab19a411786f90b2e13fc1c8874f11ae48b443e867109020dd42e788df101217fc5dd868d0e5217d499b8f130d6a28049268353050642ec26d825494871be42cb90d692731004a8a436b80221e0c5d480110f062f141b5893906de027c008878314861be41c894190e9e235c43e913f2e122db289fc6f907221d3c46b922d11ba222c0b18b2b069e2a44b79913f0fb1290ea0c8b6d0df2))))) (q (q (q (ReplayFast.packedGroup 6 0x11dcbac4235ae9622ca0bdc503171903e6475881d077e0aa43898349062e07b4474920f268a08d40bd83af01f24c344c089fb0da21c1454e89ef0bfe4cdc54f49fb82f60ebc07c89810de623a49079345046a0efc38982a906ca0c14b33875d0f0a27ec51e85bf0c165b4c57d4a3d8de61d8c5648af72da616541e48f4693f705ec07c88eb11160ebc3b0863f0eba1e144c083492de623a49079345046a484c575860b15dd03e607c817b075e1d844c088e9241e4d1411a8adf0c165a424f7caa10c162a7207cc8eb103a0efc154871306920c5c18c88e9241e4d1411a817b063a23c43cb888b102a1bb4382836b15321144108814901f1246633787850ebd08d60bd94c302f619f41d782350dda1d8211ac30506b623a41df87630e260aa41b2823506925ddc475888b103a0efc154871306920c5c108831906d60524228831d11e21e5c474920f102a2c6c07cc38d28820f7c1f086cf05b203e406c87a0846b23ac445881d077e1c4c1548349062e07b448c8a3d046a4c34b798c250c1617fc5278c28846b23ac445881d077e0aa43898349062e084418c836b0292114418e88f10f2e303c4fd838d046a0f7c4f783e0947b05ec1d7898093330e3416b491982f619f41d787610c3f1b54ada417b82f6140e1c88a3c86f308e4100417b91d2483c475888b055205ec1bc861f06924d1428185052de62b94bbe871305521cec98b85bf2ef5140e474871315e635fc37996d30b7e140a30fc8eb111620741df871305520d2418c861f2de608d460c461f86f23084986950e881f0fb4207437982f60aa438983bf11d6207418e88e9241e222c476932f0a5e0d249a28319062e07b4aa382c92ef21bccb69836b0c62187c2e185c50ad60de40b3816502561f243c5803913322462bbcd77915c95df6378977b82323652bbcc1191b2a182c2ff8da32e323672aa3c3bf05521c4c1a4817b11d21d8c1b2830506b6551c3799777ada60f2478155478a5e543e60c88e9241e23ac445881d102a0efc38982a906861bd43ec8319062e1ccc2288211029215b443c88730f7e06ec48a82da82f723ac445817b02fe36d41a496f31b1508d61df871305521bd41c6836b0a661b3a0bfc3af0ec60d9418283c92a8d05ee474920f11d620741df8713055205ec1a49345062e2bfc0f68d8b261a30b408c8dd90c1617fcbbb8de282f70aa438983bf11d6207418e88e9241e1cec28494fd02da484c0bf96b302c605ec31f950f12e225dc5b58b8d048a510411a8b2908f62ec2bbbd7191bbd5dd63458460aee71a3435a5481919a232c3c991fb29015076348941ca64b0524992431d8092011c18e5771a4fe5db63458b72aed7191c25457698e0a1d72b71c6f105520d0c0e587d907265b8c41257678ac616da3fac8630fe9230e39d822f0cbe2252459c3bf05521cec1bc88b30b16209431388c2aebf222c97b4ad995b2182c56b540f83da503abadc67109e2116cb52d6f12a614e569ca876ca44b5d842d19224ad071654508550f85520de41178a8e88f3521cb8a8479099d51f627585b8a3df12ecbad4915836224526bdc4510f3d35061a48318954f4bac47888290f2a14142d0876d0c56162228bd17d230212347d443af875e145c1c58b8d147b1c4c3779434875f0ebc37a85171479293e60e9719184d28f61d88b1a93df036408343af93de0eba48ac7ff0fe607cc2ff81ce875f145c48a8b1b075e2a041c58713077e0aa436784fb25ee222c28b822f2d0649bc97586850d121a2c4788d991a824bbc1b585310ac647bc6bd491587620e2c51e9683245a20bc117926f0d02091433783bf0a2e2454275947c947b0ec428b83b3153127be1c58713077e0aa436792f71116207440a851706860b64399831901da1144299954e922b2ff4bb38a988a2f0e2c1df871305521bccbaf851706925b0436792f7105e232c27f881d07c20f7c1b58319062e083406c8047122a28f47884999806e26642eb8119149d2456379838b077e5b04465836b05521c4c1a492f7103a0c64023882f07c20f7c06c8317041a1b3c27e84fb0a2e5d7caf581892a1e4bac478927f0d1627bc78845178de60e2c1df87130552145c36796a509fe0ec458f45178a2e1bcc1c583bf0e260aa4bb64517aed61bcc1c583bf0e260aa448a86cf2d4a13fc28b8b1f075e2a1248ad76b0de60e2c1df871305520d24b6086cf25ee5a9441788cb09f613f440e83e107be0dac18c8317028a083406c8569008e5dc41d78517154e4bac47882ef122a0a42553d3fb02c605b45538aee8a2f5cb4117926f0d162de228ac6f306d6145428b976905d2417abb8c3bf0e265d94474920f2ee15c6e907971b02d955660b19558aee34fecbb7c1630b195dae1d8976aaedb1b3c27d8188aed71e141c5976a886310c42b0576b860a0d6c37983bf0e260aa436792f711165da6379834906d614548d05767845e1a2c937576585de49fcbb1c68b1809503e218940eaec31a2c2d1876caebf1c4ca1a53898b1a163c36a9388aebb1a2c2d2876ca86b0aa41df9434aeb705dc28085b702be065a3c8c50102c216da281c1191b7d14062db96690b7108d62df86f311da23ac474932f262e483ca2285030a020de430981b3039a08d43c857598d162df2ba4c0fd2ddd10a6393868d085217d2ba3c4f10b715cfe93081a6a4a705c409c81a889df) (ReplayFast.packedGroup 6 0x522e4ac89570b4a2e4c2c99279290b2d3c07c8b38a89b1c349ea92e1173e23a43c98af927a62d8a6e7cb39103e2d3a2a2c6ed0da221bc44585451b9e1ccaa22c68b0b461d92968c46725a1510e1e28778a8531c1c3828bb09b37329407c8c529b3336446d085ff1b31363e6c78d9aa8471c145c654218ec60042a07c6010bfa37da9fdccdf198e339c12a8caa83d745ac0f59120a7e3226ca888c1ea7131a5c265530988ae10da059c67301654bbea2181baa5c70d3c1ef52d18d164e9a942c3c72bb146562cf9284a1471c343b24f1f8cde1d6278dc7192a4d346e10593088f971f2c3fd94dc99ab021c05e4b0181a6581257ac2ab183529061ea918493b719c485142b38bda4652155c2ab05663dcc1d58b5885570044159838b0de60c141ad83491ee62f1c39a8f1b13b629045f58cd505562374901874f195a165ca7e8ce094830d2478d873507161bcc1d38a41055623749e3874f15ea165c2d38b0094830d2461185a71a35276e39a86f30692159427e96f3148223345f58793074e4f1c55243178ac6148418b42b393b60044379830506b60d247b987131e3e45ec78d92d1054a0e6c1cc8cf314e229d4588823b056637ac27f96d3285e29044de881b1102158c2b288131ba24b8c69c88a92342070c28f82daa5c75c240b1939f240a1b7437483b729fd4b464ed8c41133a266c7b98beb060a0d6c1a4801127e2346e61785972341276e182835b06923dcc4ed8d1b17d6266c4ce90d7185e165400891a09a37276c182835b002248cc1a48f731a361d7c320866f0a2a5d146764d1b8022346c5278b01073245ea68dc5952341276e3798f730e264b8c00892d1246632b44ed89df1a4a4fc452785bf1a362b4439c84ff0d730e6435c52e397f64b46008928ca1af435c28a52bd816e19fca498179074e08ec95e88a9044a5ae403294cca443139c34892d0a43711242269642a3ef029490d51bb8b3e491a8b3c0ed0f413dce07a80f9171d38261c88e0886ab0d549a24f6f88c622527a3c5050e3d393e377836b119a3826907879325c618943a64dfda9160f826b5c3ab2a71359e22591ba9a1f19b4bb94c4b8e2e5d7260fc6fd288917be38a85ee95f31be48b344a58ce21292419c64d10652b6637e9696916b1e0456c4515875606041c386d70a2a22d2577c14b0f412bae5cd8bb908362df256fd2c301c206b256ccad90eb25ab4368923095b318e431f87750db6162a54fc5970b36345a54ec1772711293e33e9678948713c4a6b9530947b13c4b8b86b693f7139c26549ef89aa129a4dcc4e50b71140e03f8502922b1a4c39093850bed22f61d8976891671e049d1477f8096011c2a3453d90ce25b2286c6750a19145631f87608a0701dc27c43198f06545a18bc49109aa16ea11ac10f032d05fe0a1836c82f705dc0d340f9846a05fc154871306920ee418c80f9062e03d400895170a061bcc57c851502f636d228ac17f07721bccac2423581ea004407c83170d1e08d428a87750db656d228ac38f07220e3407c831701ea0044a8b85030de630b457f8db5290615944dc85bf0232376211ac4ff01ea004437982348a0703e418b83af8efe19bc3ac86d11c9d0db6076944c862f0db418b80f500221bcc0bd436d862e05fc07a8ba8862f03d41c88bc700220eba07cc6f301ea004418b80f902f70ee438982a902f6483c85d93fb09f65dba07cc31702fe0ee407c86f328422e9a18bc39101ea004418b80f9177e18049e68bb8862f0c5c2bb80f90f0e0ee41a486f301ea1c4c154836d1c125cb45888503063205ecb8d8dd08a070e3462081190c1637ea18bc0f90f0e03d418b836d1bd50c5e07c87870de613fc11ac3b9055216dc2b1836b137223343188f6f1ee6483c91040f981f20ee41a486f301ea0aa41828011046a0c5c9c4955902f508d61c588bd04690ebe1c5838d071e1d7c3ae867d0e0a2a920bfc0f5002213fc1dc86f30e260aa40bf436d87720d2437982a9060a0e441b68c4b285246848de88cd0a2a0d6a18cc6f323ed0c5e07c80f500220c141a4823527460ee41d983b1062e5cb43058af6862f375457d96e3185108d63af875d0cfa1c141ad917b071a290a07cc4ff01ea00441dc83490de61c4c154830501f20e2c0bfd0bb02f72334bb3836a81f34a343af875d0cfa1c141ad91a122f616541c6838f152903d61d7817b12320c5c98683490a061bcc0bd83bf0e2603e493f86270c56187431692a925de0bbc154873b02fe13fcb6996610b421f9c36789b92cda206c44c838f0ad215ac18c80f5042204ac3e78839122a1864a11823528622ed211acd0f2e86307a0bfc17f077e03e41778317261a30a4281817b075e2604a61823489df058c277450382f60ebc48c83170de605fc0bd83bf0e2603e493f868b05de0ebc1548d57261a13fcbb286cf071e2604a618ad888631c9c218431782f60efc07c82ef075e24645c44235869205fc1df80f925524bbc17787130552376c6ea8afb0de24d141c788250d9e2074a1883190a7a36c20bdc503046a05ec37983bf0e2603e493f868b0d02189c95492ef05de0aa41a4831711660efc154873b1bc637f427f85a12cda503c6e448b385520efc07c92ef25521c4c93f862702f608d45dc8ba70b4252143938b9a862f356c6a88d671ad61c9ca4242358a0605ec37980f9077e1c4c93f862d046a)) (q (ReplayFast.packedGroup 6 0x31a2556c0f5192123fe43e93bc85eb48a4a2242eb85ea0bac0d982f70e0a1b5462488ff031652545568c51103e3162628c70d2eb21d9447687370b7e2d045be8ca104565dd2556c18b2d42207c55648ff91fe312617a82eb03660bdc38387050daa187c6288ca3189232ac66f93fb275a158c4588cd299471c1417a81b30c3e31441dd8b6b0e1a50f264fd279067a56c43994c51a8460bd636a95b505d63144599881f05e9314617a81b305d61c349ea8c9f103e314264fc1b30e1a4f5437682f70bfe19842cd8af92836237446b83b723f61d943458b370a8a2e845c8943116e50bd617b81b3188a198438686ed05ea4f545a642f5997e0bd464f4c458e1a37a217ac70d0b32506c1dd8b4885d706cc386876305ee1bb418280f505d60bd4330861f1946327c65f8c450b32506a651c61f11ff06cc17b860b02ea0e8c85396a10332190432482411aae02e4b8a84f70d690bd6a1182eb85d6328c0d9870d05ee1c1437686d50da20ef41a493ff2876182c2b1856511d634c440e85ff11fe53ec69582f51a2123fe36a86d11bbe0bd46da42eb994606cc07a83050e1a0bdc38286ed0daa1b44175931106924ffca1d860b0bfe158c2b288eb19d62d44669881d05eb23fc99b42eb83660bdc38386d70daa062c1a485912b56194c1c382eb05ea462c2ea9114994706cc17b86ed0c3e1c349ea86611946166c6c3c3bd2835328e07a8ca3077a50ec47481750f265a849e38ac69aaf06cc3868d311aae34146c3928327c21d926abc1b305ee1c3436885ff27aa2a7c6ed93db11ba235c8fd87650d021a2c2a18d57286236c2698c1b30e1a0bdc38286d50da2378c6d18d3104aa4eb494a85631b921a24345941f0aad51ee21584caa8a7328c66d88db1571513e3458b46a89b06cc2ff82f68a8b15140d9543da9f62e9a2a2c56509fa15126f4c39126ba235c8fd8de8a7c31a145c45277874608ec45488db007e282c58151ff8d1a2efa6f4c3bb0ed1229e1de88a69a170eeca0b431788da1a44278867124ed06ce17b8d0b0cc206cc37693e1062e23b4474932f0f264d749ed93c70716165c9e888db15c50c5e18b8de916a923862cb91ff0f2a23826f4cde9103e2cfa6f4d3e11bd21c641de88a72ec24aa42d0942997322deca08d431176d4f8630f8ba4a483113c06b93069e2719ccb50924102c6117c8924de9a7c22f1218bd3e105ee342c33081b30dda0e44a088f131b5200446f485970ea6237c46e885510ce13fcba383171a6d3c4e685839105ee198437686d507765a34955935d11ae47ec9169417174a2cfc5db8b8b16c6168c5cc8f1316f5505e3b587690c5a51eaa08d3e128220eec5e254119a160e449f082f70cc206cc37686d1178a5a349558b3f176e4cdc0ff896b12de5ada9f0c1b30da24a829e8c5970b32341a9abd3570b2e4e4a962c4f10b794a863c192cca4ef132c50084a0a14b02dc27896c329c605c4b5c4e0789fe10042ca852c9b9f1b5436885609b4303b40a1944e9b37168c95d4d2f880250f460f41b38c3e06ca461c3bb2d7d06ce0d98ba48e971b549e943098daa06220d9c70517861d2c3b187050f0e0bdc16486ed0cc22e2c2cb93db16c60c2446181b316d1230e46e886711be215427f8d2f062f1004231852d062e149a184cd9b11862ef417b94170611366e3a58b8b17322d8e38b93e091871c1417b874b1b36368427f83bb0b7e2d8c7038d6f0d0e168c23392bb11da23a4461929d161a226c2c48d3502c646225b1c70505ee1d2c5b18da18776369c6a183910b464aec93b935c9b371d2c38286ed1b36369c6d08d43198a1a1c9518d07103e05d463896bd23120ef49318ae29b371d2c17b8b631a171c145e14b638cc2165c9508b7a95ef1a143b54ad78da21fd600887748367237443388df10aa4cbc2cb84ff0cc21cd42009505183e370c29685270366183c3068247029e07343fa856e8e972f143a58ac980222e2a3a5c2f7279a2ef4184c5fd176d0bde17b8707175d0bde3838b8505ee235c8fd90a50e1a0c2438386d50e9649fc3b4868b16ea50c45c985a12b6a2e7a3a5c3bd0776373a17bc6d52b6a2b5c852870d28520c2438386ed0e960eb417b474b9592335caea8af685ef2b5ca1490a515f21c3418487070dda1b545b1859727aa4eec2d0874b0cb60bdc6cd8cf71a163c4e09e843085ef1c1cb4480b72e1e358417b972f25892d8e3838b9e95af5a8c56b4b038cfe3c4a56bc6ed0e0e50a48528af90e1a0c2456493c716c62bda564caf90b2e4f549dd85a10e9650445818ad728a64f4456450a58612429400893cca7c75c249dad26515f142963838bb29e2742947894b638dae1b54ae293e3159125662158560914b1b5c36a83a32a71164e05b8a4286131c1c1848bb30022164c9428b388b271c1c36880f928862d3a23bc3492d760f82184d4290e0e1b545d5944d06122e7c2cb85a316ea164c1db84768b271bb495686670cd22d8cb448a8688ef1c1c36a9429175651341848b9f0b422e4c23b83bd167111de38386d724f2157c1ab82eb276a0eec5a743098daa1c1ca14895912ae1bb49e98b630cce166c95683b70612158c2b28b930b2622c4a4243098daa51349e98b6315f2237444588df114a166c3768667255a0edc38686d70da218043998bad067a522c5ba84eb08ee1a4426584170bde07b418483331671) (q (ReplayFast.packedGroup 6 0x15ac08f868d2a6228660088b8e92ab047c5c7474b8daa1b442b981330ab515ae3a5870505ee06cc2ff811f1bc215ac6cf49538e224e92238c4710ce213c4250494f99e603e464d48e781c24862382c705023e2f1a383c6d50e0e0bdc330859b27b6237c42a8f1509aa1204200811f0022474cb058413082a4d942de456b83660bdc08f801105921bb427f859703da2374433888b0b6e4404ba385b90ac614a41b5814b160a426c0ad9669027a182c64a4431823e004218dc11f16da2d74349811f15ad07fe0ff9718823f187c08f42f1955a2d42175c565061107b62cb93da836b337c07a8c86823f06d418d82f70cc206cc08f81ed05d61bb42ff82f10e1a0e441dd976d27710bc636a813d08622e82175c1ed023e06cc18d82f70cc206d407a870d0dda0e441dd92ab27723204345943118c107b608f831b036a0bdc0d982f109fe165c175943103da182c2ff8bb485d70bdc0d982f109fe165c9ed88dd10ce0bac2d180f50dda1b5459895b1027a0e441dd96bf0a52058c087924c83db06cc17b93db11ba219c33080f505e21bb436a943103da56c429383fb080217fc5b285438ce24b6a0f6cb3b07220eec955411f85d6047c0f685430a8f168c5b84543823e07b40d9831b05ee19840da870d0dda3524345841787220eec9dc41ed85d616840f6430988022be49db93e4823f06cc17582f70612168408f860b1745047e34881b305e20bac27e85a10aca0c6c17b8661036a03d438686ed0dae1b543688b3712a625444a7895507760e44b5f86cf26ba4aac0b180f711ba2e84437888b2de6184430983530bea4cdc20b8427085a07fc0fe8547024e04a43e692d50192020c0d380c5005e047c086430983660c6c0da82f105ee1c1c37683bb172212b433084ff0b2e0c249ed862b0d0a237c46e8b97128e252c42a8867062e2d7c2009643092a149c308861301ae15ac983431b85d61c1418d85a117360c6c2a182eb0b461c145be45438366150c09e86d505ee1c1421885ff1771150e0d981b501ea1c145a0431b8e0a2e9a0dac705036a2e9c0da82eb0b461c145be831b289a06d4382943117710c6e0da82eb0b42150a156cb9103db16945b941b5836a239c40f82eb0b42168c50c81ed166a50c459841ed943206cc17b86130c220bc42cb86ed09fe4f6c46e88672a36238c3cb88d710fa222c40e870d0e6e4ff417585a10daa1b441de834906d60ab418485630ad618ac34091250bee058c0f696a10636049c023812b0ab61f3454192d5073a0a1c1ef4a1983660bdc30985ff05e2165c37684ff27b62374433951b11c61e5c46b887d1116237c42a82eb0b46182c33087070da62cec5bb8bb512be0ef41a4836b0d223c4c1848317151218ac5b2839d080237f424848e783660bdc17585a10b46236e5a38b4b286217fc5a841b5969a0bdc0d9860b103e06cc17b866105e20bac37688db16c2100457c88df265e307c3088613006e2cdc57c88d723f62374445881d11be21542cd870d077a0d241b5927f2de615ac315868b092212542d480d70369236e46d88d723f606cc386870711cd26861de951491cf2cdc1de89a12ee1236e17b86ed278e4d741c596af12aa2e8c8528a8486131c342cb96f724fd0bc618482f105ee06cc1758b830b422e04a1885ff170d0c2618482f18c3e0bac1788b6e885f1a4426542f18b462e0a175c1b30e1a0bdc21782f1188a0bac9ae88d723f61da41de88e685d70bdc0d9842f05e23114386839d05d61da41db8a812da22d22175c42f073a0e2c17b82eb05e2286433088ed265e0bdc37688db1501286617582f105ee10bc33081b30dda4f848ef83910e1a1d94474879311da4cbc33093c70c16330c93b8ae091cf2d2440f8b328a8b095c06a825285e306cc386842f05e24f5417586d527a62cdc17581b30e1a10bc4738769076e1d9434592cf27aa0bdc2a288dd26ba1b549e98707103e26841c88cb093430c5c5d145458daa4f4c0d9888b0a8a31645c848e78daa0bac0d982f7085e23a43c993d30c164d741c588ed265e0bc438693d50dda239c240881f26ba0e2c3308c45278e514a473c9a11346320c85293c715510bc60d982f70c161b5417593d305e206cc07a842f0e1a4f5438386ed077a4ffca1d856511d2286c50c8ccb1b621e4c95e93c715d10bc60d9842f0e1a1bb417b86611b0e239c17881b30dda4ffc38386d50da2158c28e851f0aae280482e4c51a1f616c488148e7836610bc17b86610e1a1c1c37686d50da20ef41a493ff2836158c28e93150aad10be0d982f70bfe327c0d986ed085e0ef4a1d88eb103a508c9ff856306921c343b187070e0a1b543688c510aae156c5008127063607b499b878711ce0bc48304c5183661bb4217942327fe15942a1c705173510be3828b41284606cc17b87050da231441dd943b11d631a42178b9b0a86182c8ff442f83661c3462883bb287623ac44588e9253a219c476885928460bac17b85bf0e0a0b2437686d70daa1b4409e95b10c161ccc3088613067a0d4ca1883372eb201440ff897512e647fc5be85f5082e10bc6508ba709fe5b4c23382af056212e42c484bf01a2059c6484ca188e206149484c91992200d401c852a99234b543cd87c119221e2a64fc705177132461fe81150a5531a6382944d1771316637686d70daa327a628c705103e2d5a624ccbb01ea) (ReplayFast.packedGroup 6 0x17342e5897b168625fc1dc8b5925160e22057c0af1b1a1e1488b80ae9ca7171c2e6905c9be338942468f4c84933a6c1248ea299e30e346794c3987360e445f54ae78c86192c373863b17d62674b1f8aa494d70394134930294bb3dac7344a5380222b9a13eca9316220e3c67941db807e193431d827d03b6039c04148338b8e173401f8225260a0792209c5c90b96153c21b427f848a0a5a0c2c5c90b9a497a057c0af0b8e2eca057c5c91776294c53591dd0b922974ad08d8d0c861b9c31d86d3015e371c830822505fa055c98e92770d6102be05785c923ca294c37385c70da6061417d8eb9073630e20c2c0af23ca294c53585c914ba56846c6864b0dce171c31d85cb0da6104c13f83b505fe064c90394031d860614a0c44138b92297441940af94a617fcad086e70da6070c057901d0b922974321864b0dce171c31d8c39039658fc58740af8baa070c8f28a5314d617fc2e491dd14ba56846c6864b0dce171c31d85cb0da633c41c880af04fe0ed417f8193030a481ca01941908263d4213fd5a10db21b9c1498269110a428c19940af8386172452e864d0dce171c31d86d305f63bfc61c81cb1ca62c3c07d80af04fd29ae6f88d8c94bb29742ff8a6a9be318ec32192790d65294e6c686430c76172452986b324ee18ec6c6864314a61acc2e38df894a747949488a530b92487c6c6863b0c861ac411492c71be23cf2963d0611d8e17547aa92bd88b255826f8cd8d0c76190c35886e70b8e1724369838b073630e41ac951f2639294e6c6863b0c864a4435882290b8e17242e68df114a63d7c2f682031db9294e2e38a5514a603a411486d90dce1b7c2e486d308aa4c0497c956926fd4a462e392791bf14a0e2e38a5514a6190c32586e70c760e44b1f8ce8a4f3172493bc011240d487e53085ff14dd481e6cf85ff1b5147fe9a6935ca3db58f41c351e58b8e17246fd8e050bfe382a8eec5c90b9a497ca4f519baada3a5a851c6d90c9a1b9c31d827b23360a4c19b90a3026e0694051519b8c9a18ec13d82931109462eb758dfa8163192c31d80b0830b17342e58184a22f18ec3698758a22b00446d44d8d9b1a37a2881cec71e3a0b4c73450ad802236aa6c6c5c91b1937e60088d96830b061496f4d8d9b1a182c2fe8e029b1b171c2e4919b1bf1351e6c08d470b3e3632851c6d90dce17242e6820318d53b867708ea31d3e0f5c74d50618b8e1734132905d844a079280ec3a305f53c7e0e58b0a9bff0d3c5de4de98b8e37d42e48de91bfd3c4e76185d51ea1393e0049686815f02bc9494dfd8206568a6f4c5ff1779378e008955c9bc30b44169911a987330fc61b85ff1871376e32086490d65061e12081872d8d228e22e92fe8bdf4b8445185ee9b9719a4ae04dc9a2d647241ea91009b6f01cc9b783c1258e088c40f83629b470a244b24d87a8961d4a6b6c3910ea135a615f921e9abb14149ef4d578da21b546554d339e3e13e2698d1e9203a12c48f04d2da02e12dc8ee4d2ba3da479425890209a371a2c8514d1183960d3c88b4ced80d601bc2ba4ceb88ae11742654ccf88ae015c2a7802b086532f638c83bd268132ae02780530ac1062e6558bc1197a062c2d3974f172e16945bc4cbfa71e02fa65eccab19da5a2c65b85a50976333a655d235078a2d4a651c48d194312d4a524c9f87b60f548d34c9b80a65832648c3bb0fb12a9e38b8aa6990716649594c6b8666068419b4c69814a4c2a582c81525ed2ba622a843695af0a9c37d92e8955b1b043a64aa98e824f642c8450f89fa1c5c36742f78a1e144431f82f694bf1f649088c4a94b713fc9e240b1816212a231bc6372ec1234e333859911a528be57c932b183d27ee11783970776208641089fb0d82525a4fdd27f0d7620824fac65b0e9927ce33186f712ab16643a948878f2a23bc44392eb1a152296161823f071117763ab85dc8f5b14142d08717240d161623385848ef3025401746c7845e0e3c1b846bf8d9a1b1c35f83910e0f0eec274d4992e2259dc3a6447d8352026c0d6447b81ee00fc01e82fe886313a4ab1431b82ea429a17bc47d08f506ce336853c823f11b44fd40f781ee1b4421892cd08620bdc08f80f7063606cc3688b3d01f2510c5a9443188620c6a382c0f91699184e63e80f919a5047e07b83c7023d15ae0d894af28b1125e0248d1a823f0c6c08f80110da21de407b44618722393a17bc1b30c160bda18dc1b305ee03dc368860b25422e22123c6cd0b1103de0d982f70c16047c07b87050ad634cc2ff8dff1b4a0bac6e594310e0e35b207bc4970e0a15ac37682f70366047c4f9831b059225542cc86610e6a184c30885bf09fe100457c82eb27c6237c46e88d7265e2154433887d183e42b4b218dc31c0e149ca8d889b01ee035c044814f114a045451787c128621eb44fa80a90966091c23049f38c2617fc30882c91a5a297c52d8d9f114b100427f85950cc22be49f188df11ba215443390ad2c86370c703852701ee035c0a79382892f0bdc0d985ff023e125c6f086d5114a06246b448a58e0a0bdc0d985ff023e15ac24b8d2d0e0e367a24bc955092e15ac18d8705023e06cc17b88a528620bac6db48a592aa125c382856b0636047c3838d5c892f2294368868d0bf64cdc382856b0636047c0d986d50e0e06244f98cbd01f2125c635456b85ee06cc305811f1782)))) (q (q (ReplayFast.packedGroup 6 0x172c21b84130a5e3d3caa7851f1ea1079621e844d08823bfc7a7406383b6043c37386d300c60bfc6e38eeb1e120f74752406383b63c247528e3b00c63a3c07781db1e1205340f281150f821fc40878dc71d7a17242e68f550d5e497c14c8ed1048a51621b6c08901aa02a20f2c0631d1e076c784821d029a043c01a86d90dca1b9c36f85c70b9217342e586d305a60b4475e8f27007e371c0f3936103d20c0c1378eeb010209147688e2501aa012472e87ab0f3e532c7828f4b2ade4df2031cea503b63c240a6810f00c6036406980cd1dd638947208dc7007606440268dfd2b3e3d4c73c918b06d9018e0ed8f09029a00d42e485cd07b20f747aa8f271dd61abc830819124be3af47128ed105a606c414c824500c6125a0edcf5503b63bac75280d902962b9c0f280350b623d3c7a8821b1b2e147c8b381070f4239e429783d501d6056409f83231e8539de04380a883b739dc0ed87bf0b8e17347918e2500760254a2b81911d7a3c9c16a8ea50296045407580ed2526013c73c4f2383ca076c9879207214639040438f230151428e90390a31cee076c3df804d01363a940a594bf022a0914075933b2525428e851920781a63a92851c2c92aa63af410b81db261e428c05480091ea64b7457381db0f7e00d40a0816102b2045c7a78d971cf23a948c58f112c45428e0f28f23848a428a73bcea51d1e3c8c71281e503b64c3ca6882451cee3bac851c22901d20a843578f549e473a3c0778ae703b61efc752814b022a0b24aa98ebd1e46085c8514f2383ca17242e5843d00be3c1422292771e961f3421a87b9095a130ca398e4095cf01247918ae71da1428e74780ef03b61efc752814b022a0b24aa98ebd05aa3c9c8518a6b1dd5428e01a8ea502960364b0241e5806a428c768804924f20794775820d1d4a052c7a6869f2b121e7c3db829107b6091473b8f271c4a192c31d84a10322521c74795a71c8139de2e385cd048a092ca478ebc83cb3a940f28e41240e389404381db21463b4493c80492b124c3c01a814b1cee3af41059604a40f08a4072920704d20a5a903c5cd0b8e515c75e90a31da2076c3f687bf1e4e0b54ac882452506025474780ef240e0452941c64b0c761284b8a41e583b649e43df804d03ca3af4752814b250600ec049929301d63a64793929185aa045274cc64b0c7609a474c528383b63a949878e2525060914a13928b9be23d42941c0e126050796026822903b64c3c2e385cd007e554c0f294570592091471294bf1cba050c7478dfd1cf149e680e8f4ca147088c44241db8f92076c8518ae683b7076c73c87c90f52462c7a952779cf217242e5843d088a3d2c21b852f0f51487e1de8b3c83b73b440ed8eeb041a012401a8f05240e1e6c06c8ea4a40f052c75241db9eaa08a40ed8ed1009200d478295e304223d3c0a7879b019240747a691ed8d5e0a7a80ec0db1d49076e76880490ff200d436c86430b8e18ec2e68305203a013c19181590efa3d54782821103ee17b47a581f103623af401f9553044e079417393eb0f0e076c98e84571e9a1ad47a79457029e389406b879aa3cb036c0d7501d860a1f2480e518b8a5e17242e585390a823d3c9848f4aa1470c94182901dab2e39e279ec04904221e6a791c049008e3b441928e789e0b10f46cb84451dff104c7a54dc78dce1b4c83082fd1b8d3ae63e0958925a93a6625094869cef394c12280a89c770f747754d8d810e17242e595cd2bca3d3425684b72c663d2a64cc0eb1d1e03bc0798e5f1cf200f4051c04f014532361279458987f05cc9494af5877a2cb255fc0cd01b238ea538c5ff0bfa2ef20aece7101f6395a057c0af076e3632057c0af0b92057464985c7191a17fc64c497f8b9217341108204923b3a6474f4355807a17342e5809b01fa00ba0aec91d02ba0d541d1897e86ab05741d3891c82bb29c45e385c717661bdc057891d02ba0f245ac8f05067e2cac1aa83ad152129c648e83b127d625fe0ae85c70b9a07a44bf8eb514ba2ecc0e58a9094bb2bd461f497f815e5b3a48ec91d1e4625fc05783c892ff24740ae8eff12fe297419f899b1d712976373864d070e3bfc4bf847b2c7925fe02780511ced24760ae85c712fe247400e806b26c22674092959e923b25fc52e93eb123a266c552838f1d722faa48ec399071a247475c8abe94bb29745388c41071a3ae46794a5d8736297278fce6f0bda39ea4bfc97f0dce193478f83871e7a0e445ac4f3d8da618ec79e4f1f8da618ec78f8f3d8ec22f1a74cd55f1d313c7e0ae86e708f60e44b1e8b589cef39dc1868ece929f253c6d54de99bd23d5a6f1cde31d4d05760ae80af28ba55826f4c5ed1da9378e2f68e989b2f112c2288f4e95cf17242e6954a94c33d2c2ea8ebe94bb266c1ce839115cd05769488de314c202bc321863b0d664a6c0ae8a5d0b8e17249038d969bc7298405786430c7605846f481610c8618ec6f14de9a5361aca6f1d29b0b621ad20edc63b0c9a56343218083052a595c0ed82789b53332463a8f731b5129862e685c71e3e089c0f293eb2aa60b9c01f85c91bd2378c80e8f3d07224a0c2fe8a611d722d4280ec5c70b92462a78fd01d0c761b4c3b087871e3d407678f8787015e0ec41ad4f6b9eaa17547634f1f8b8e3d5476385d517653b0e6fa8f1f18753ae632686e723d93636057864d0dce) (q (ReplayFast.packedGroup 6 0x213c3ff94ea802f17340ae85c728ae024c026803b252603ac00b84ad0986092c37386d30db21b9455481850f9e069402a47cf800a171c2e48e6d1e3e1754abd8dd280ab17340ae85c728ae024c026803b252603ac00b84ad0986092c37386d30db21b94554818500b6190c326877d03520e2405787a1026e01547308ed31d7e3d7c35787cf0fe21f0408a825905aa3c2c44b8f2a8f9f0014a6d965c80ab013401d8093252603ac0ae81850b9a171ca2b805500b6017c00283e90f9e395476e86af157e1ef4423841d0a6a16c476b4abf830a17342e394571d66013401d8093252603ac08a825905aa3b2c44b8ece8f9f00141f485c90bda57245a888490f9e3aec1df8b3a8f9f001401c85c70b9206c42ea878b02ce374a125c6e70da61b643728aa902ba061402a8005007219342e385c91db63b1474a8e831eba06c41f485d50bda57246e98849034a1e2c1c4816719c5005e0ae8093009a00ec94986e50dce049c08681930b9a171ca2b80eb0496061402d805f0192001406384ad0986005c76d8ed307d215040e6cabf0255005e37286e7024e0434075815d00b603240e6956b0252028c186801704523c642a08f0a839b017c02e87cf0f921f343f987d5109633646c58f5d1d7e3cac2bc81b102020e3c1c681cc9b1757240024cd9800a3a54aee8e908497032412580c698db3364094424b824e016c02f8005095a130c1258f5b02560fa455fc7cd109610720aec0d91de6036455f8db901b63bbc0ae804d0076024c94980eb00b6001463685251cae400c7458d8b095a130c77a8eed0af21504a2f812a9b1736e455f80c92b0131b606c8abf1b720574093804d0076024c949864b0dca1b9c31d86d318da3ba40d18e8b021a164477a8579032604843b08ee5181e0e6c6c54c6dab4a31b40c98e5698db049c37286e7021e49520aec04d0076024c94986d90dca1b9c369815d1ce2018c7458aa91dea3914a5e87bd0fa63bcc2bc8101026e069463683b91dd13916026803b01264a4c0ae80050a4a3bca720d30f0f7e393c0554e3b88824b52712c44525a9387678683d91e5d37c62e385cd1d92515cac54dbdabe61e6a0f8c00b03e136ee2e385c90c16180452447a1809e1e826dcc0d901a63872083c53b020d365e02580491da50d561aa8f5a9b1b50843c34d5582a23c3a442c209110a562a64cc2372b4d30fe06d8e44915f190c32584cb2d091ed66de8db90c0217fc6dd47b181e64c92002c005257a54a42da448b82e230fa241c14322cd0da62bc85410fad0d567b3853b1d01092e7b68f5b0a823a02051d409014614d429c8e7a81473d642a08e7e80c7013c0818778800b3a947a980a31d1e092c72080051cbe03340c7818d1e4e389403180871b1a0476a5480a88147028c08e8f51049639047a9857906aa1b9432581630b22023c0028e5f0c8618ec2e48f4d0942133cae684b529761ed467a8d550d121f540d581930916120c08083b71e4e0da445743559ea238941258163193239040478f530af23634a9a816a84973d4c1258f4d203a1ec473c918b009a001472f83551d1e57ac75247b184963d3402680051cbe028c7a8803d01f64a4c7a98085012638946f880d701561ec442895d31e96093622b84128497028c08ec5b11ea9028e0028e5f007a17342e58ea50146064c793824b1cf2365c06c80cd1dd639040268093005e0f6408e812125ba3c22125c0051cbe028c01e804f01f64a4c0498e411d4a033471d8e8f1e9e054c0d787db0f6651cc25685b51ea658d425b824a814738ec75280051cbe00f471280d31b2e39e407d80a30b6a001472f8e3b0dca3a9471280d31b2e39e43258e8f0b223d4432680fb1e9e00f402692931ea64d9c12685792c6a2e426cbce3b1d1e16d47528f4f1b2e57aa71dcf4f1d4a054c0028e5f06da063c0c68e411e4e38940668063010e55d26cbc52f0a76092a574c6d90dca013c029855c95cf0134a0947a181f64a4a1b6c04d06a90936297853504973d2c0f2c5c90b962ba20edd30f1cb9018e122824f049a3af47298eea800b00140ed8f09021e086410a8eeb1b8e3af2002c06303b63c240a680051cf203b41258e2506da045493c81e486db076c78485c70b9a0b2416982d11d7a3c9c13781e88497001473c80ed008e018c7a681db1e12053408780350b8e173406b81e5022a0b241698ebd1b8e07a477595890495079602381db1e12053401a8eb8800b018c7a681db1e12053401a804f03ca1e843e0901d000a3904022879b261e0db475e82d304b2045474780eb15ce1de62e685cb00761de21b6c0631e9a407401a81e503b63c240a680051c8201143cd930f0f421f0402785cd0b9600fc1b682c9022a03ac077802f1d1e0254573ce252516586a1b6c1db021e371c77580451e12053401a85c70b9a07a4125c2452afd00160318f4d203a1e843e081e5009e076c784814d006a171c2e68ae71dd6001475e803f1bfa3a3c077811505920b4418181e91e4e3b44122826f1e7a3894987836c800b1e843e08ae71dd6018c7a6901d03ca013c0ed8f09029a00d41698259022a3a3c002800f1bfa1e6c01d87ed1c4a092c0e64ae783b63c240878dc71d7a09640cf8e8e8f43018c93c80631e9a07940ed8f09029a00d496a80491da21e8404088848f4300d40318f4d03ca076c784814d25aa012c7a580050b92) (ReplayFast.packedGroup 6 0xedc49b8949186236dc46c893c986311c449b894515f2235c8fd96c51255252649b935108e2251457c88d723f625224a8c70d27712526177896a927b11c43428949112e2542481c70d0e6511c62388944894b1be42d1935688e32594238892b094a25ac9a886f90e1a271415a836708f60e2c481833d11f619a49e3926325562374345895d111624f4b79943112912716498930d1249240e498930d075a2492252c2bd189a0d9c23d838b067a240c46b91fb094a25aa481c6f9278e240a252c4a5186224f2481caf9285a165c9ac89c52b8a240a626c07500e60d8c4b589250e1a0d3c252893d186223ac44592010ac65552252c03b0082129449b8af911ba222cb798a1c98634a3c50ecdb7129111c64b28c3100ea006418282010e321be401f804112d631341de834908e224dc2cd8667255a52044ae96f30bbe5c6450e82eb2e322522626c6710cda24dc4ab82eb129217fcb8c895c986330c44a883bd0e321be4b2f82a5124930c66188931187f03dc9a34c318df22922573c2a50b212afe9da889a9553165c37c86672726226a501c4010b36280a33bc3bd05124becb6245e3807e010433b85e294931c641c89434948f4bec3b54a03a80a4cac9054483808e120a48ec66d0bbd22be2d09246912f118c2cc93a68f7b011c9c64779877a0d241ef464d8cda178a2c8c5bf2631143632d875089531224b0d445586ce5aba229d0b705aa433a209c34f2095103e20d926a823b021c065811d19a90e06200920a86db1c0c286436781ee0ad4a8f424b81c6092a12cc453081d092e22a84c309f1073ea55825882bb06540cb82750171043639291f880b7005c02d8e6a80bf03d45ef405b80be005c00283fb0c961b942e3863b0b9a1b4c086818d03263ab43b08591039e515c02d8ea9094203442438e3502ba0484125919b1a45092e751839b04932fc42cb8bee80b7005c02f810d039e06347428ead049238d4047824b002e016c0f2852f296a3aba125c05f021a005c756818d1d0a073c1248e35011e016c75383691d5d09262e685c728ae00141fd919b0dce06343268193070e3a8c31d86d30ec217240c2815d0496378c0908b5118620e546f741cf80be04340c680170dce19340c983870c761b4c3b08ead000a3a6c06780dd1c6a3aa40ae824b0242073c28e8eab0b623ac20e7cea30c9a18ec0e782791d2e092454c8ae5072a2ad20e7c6d90dce171c2e4958306060cdc48e8de318dd043602f803b002e001408681911ca23ab429281cf1d36033c71a804d0915073e00b8ea31ca2017c00283fb0dce171c2e686d328ae3a5c1808366821b073c02f8017000a0fec37286e70b8e1734086815d1c6a03440678ea91d361174a2b919b0192017c01d8779002e394400285c71d5a1494501959325f224720e7c1cf002e016c0028eab1ca238d429080ed01a2045c75487bd2aca07943e395b91d4d0d9e16a919b1821073e02f803b0dca1b9c026815d091604320aec03b0b9a172c573405f80be035406580d7002e00141fd864b0c7617240e7815d03ca39ac74d8ea71d5a3abc0c28541091e378c2548d0c839f3aa436c86e51c6a092c2b041b18c9618ec254415d81ae005c754405f9c2e005e02f800501a603340ae80172b0e383c0c28e1b0496389c1f485ed0362384c0e78e1501e60d9c21084d12ad50d9e1258e270a8238ba0e7c0050496389c1f4836d1c2238bc2a095fd0f5106c6069801702ba561c0668e0f030a386c1258e270bda073c0268dfd0361073e00285c70b9200fc0e78a468363005c069815d019a383c0c28e1b2b0e092c71385ed0c9a1b9c2e48e15036238841c38b5106ce069471141cf8baa38620d8c01701a605740668e0f030a386cac3824b1c4e17b400290611c3217542e38c4c802f036c00b80050b9a05742e394571d82175406d85cd02ba171ca2b80171d8230fc0c28ed5009a00ec049929301d600141fd8e991e5e016c32686e708263d141c081b10fd61fc43e081cf1cfa1e849488e62839f016c18894e6836306c402e80c90b8e1b4cad681cf048a0e7c1c980b92cce339a209c15d082608a406d85cd0b8e515c00b8ec1187e061476a81b1009a00ec049929301d6016c02e80c90dca1b9c0d29455034622bc73e810d048a493c0e78f6508ae1fac7b087c70f9f14e40954413802e036c0ae8c3f000a0fec74c8e1c802f17340ae85c924be033400b87cf0826390c002815d0b9a171ca2b8e370baa032471c85ed112e08a48f68e4c912f391c2e385c91c7a1cc46f647cf819a005c2098e43000a05742e685c728ae38dc2ea803b0192172422e87cf1c621de471c85ed14924be48ee8e3d061a322a3e7c45d0f9e001406680170826390c1f4815d0b9a171ca2b8e370baa00ec02f80c90db21724027815b25f2020c71e82211c7217b46af87f31086359c24084f92542213c72580af0b4a10823f9c1b100be01743ff87f3107207d4ad683430c351f3e00b84130c86192c269477980a225fc97c91dc839b016c02f81cc882700140ae80cd002e17342e394571c6e17540f2845500aa392c02980050b8e392490a877900c6104c7198e470af214746c14779834e05c43bc424b8986015200bc017009a00ec04981712525005e04980c9002e031a02ac5c90b9658ca00bc5cd02ba171ca2b84ad0986005c0c280051d123a1c74895c90362))) (q (ReplayFast.packedGroup 6 0xa241dd838f2b7e397ca4e88b709093a0e1de871907220aa44ab949911ae35b2287c701054e143a52cc689119117ee2fd8a589cff0a9c2c84c35877649fc9089440982f305c61a87011b2539ee3448685176939e601980d525a939c632e8893090a2252736c3bd23fa229a1c3c38729da1b9c1628e1c98db18ac313962e8f9703cc0b5400b841a1f2c3db80bd0012002c63647cf81e61f3a730c6cd06e5397e1178685051255dcb6a42cb8b7e0b5416597010bad395e0b1803a9cab118c64185992a5d394e29487330b57043c19e82fc843f087c2d5447d88fa0afa276c4ed2ac5394604b80b883fb07f49f74e4f82e64d9a726c221266d392e39c8f6e9c8f1664a1c4e318cce38c2722d11f0bda4412720c033006e0a241284e3d81ce13e271dc5030b6923261c883bb24fe23a490787930e9e1b044644e39878a4ae271bc39b0ea538d627b82950d6d0b6e01b8035067e0a9438082da9c6703fcb774e31806600e42318599092938be16e935b04ad1fc61cd839117b5122eac882d50fe21f0408a40198032122a3d0c0190f41228e00c88a29937006464d4d69803235a2711c01921492c0e00c8b029c43006486b4e1d8032507270dc0192e75386600c9730857f006415f4e178032485a70ac01926e5384e00c96b69c23006498e4e0f803259f2703c0192c8137f600c95449bc70064b244dcb80324be26dec01926f136e600c937a9b6f00649574da380324a5a45dc0191175362e00c92929a83006491e402f803200ba041c0190105041e0a48106807b350401e91610912456201ec48f007935067d28fa3090e3e82697d149228e12c47f6447f814211fa691c6f72411344600c86e3058a0b0c11d941c9a1b0fdc28983f5099523062df86ff054a2302671c6930405336600c845d25d93356040849f2b96077420a4931809624c252dc73914b532660698e408c67034c3194ad7872a2b5a24bc037092d322e3318f148feb1d8c3fa4c4d8e26350261fc6f926ad2666332899898631bcca06456b841615aa218c46d0861290637e8e06943b198c697498d87262632509c6632dfd04560a1811493ff0e746e5404188ae0102285c20b2c250b0628596b082770b0409d474581ee1d124e4c0f727ed271607b94f8937b03dca8142fb81ee0bea180c0f706010bf607b82fc8e1303dc38449398de224e24cdc6f92cbd26661c6968e932b558491f4991854e26624c6c6ff2ae125ee33694e892e7197ca8e496b8dea26f24b2c6f5285d257639c950492af0ef4b604949aaf200124a2c3ed298124f63c19746822b03b408a49378032099ca2b80952e625c52498c0db1c7502fe0a180ed0a8202fcabe492ba1ca0f4c8bd47078e2e1c1a201c52501da050c20149259f2e43e424490f08ceb19d419c491d82a6054439948fba12a12c484b48f380a6013487d8fdb096243da17fc0f705fd212e00c82bf0abd20862a095ea8f7300cc6de441d819a326205fc7b9109602fc006841c8bc70fa421f840686630cc4a15833488f7535cb2b44558dde1be46c4436d8dde1bec953436786ce43ac1e890da86cf0f74520429b90524bac3ca88e30b0e188c3a84075a4be0cda039c019009e4ca2038c0d109620302020c54f00ae00ac21b403fa38a3ed424491c080771be42cb9393224900c602b8ccf0986040c0d540198032255c01f896a803325ac01880750032080422a4031806225ac01f89570bfe25742f1807100e624c41c8803b056a11ec19e896b11e600fc4ab91ff06ce0eb41b6403f80e223cc0398931072200ec01f804129be4fd432b866d06da0a6c41095c091e701cc4988031007600fc02083b9125623cc4ab92e529bd23ce4b58031076e17fc406895c904300ec46b88e3245a1e5c1b883df05460cf423d4073987e00ee018803b101a006403a95c32e7100ee01d896512ba18044b54031806225ea01dc03b132a00ec039898d0062266c2ff85e3132100ee018803b12f501ce01f8041123900ee03a807306c625ac01d834f007e01043c19334807700fc020891d069e1a3c01d80410f0654c48c68fb11392123c8d0407180e225ca2f1c7210d1e006403a93371dbe080222ac03112f617fcb9c895c86db368c47d429f8dfe509214dc22f11f501c601880710f020044509407186da01cc01f8075117a293c1b1895712d6249468888fa807b12348ab4031807a11540188973076200f60188973124a00f44b2866f00e20a6c1cc88fa85370e2cac6823b071a24c2038c03d12ca00c44b9836d12ae010403889450f0a46b4200928d126d01c60188973075625144e2896a807b251434c8925006225cc1b6895700e200f401f804100ea0a7c14d88fb039611c6144910920621494885429b80e201d434c829f006225cc1d9972a806311c434c8685127a27fc4108949128a178c49288fb241a237c404932f073e23cc038869900ea0a6c01e803b006200fc1449637143a08c41168c3112ae072c9058f9920620ff4afa81110f4d178e07b85e312d6182c4ab4c31807e01049434821904224f401f804111f619fc61885df12ad30c6238860b12d52086238865b0d0a24c41cb822f26a2208250ec03f00824dc4943895693ff1bb437c86f70bc627fa4a4c071007600fc03a867f04760a7c13d493d929211c43428937128a1be457c859b11ae47ec49e93dd250224ac38b8a1c927b) (q (ReplayFast.packedGroup 6 0x116c6e085df04ca3e8c0d48f2f1f4206bc3ef8f7d2b863e36791902f0f3d3df601c80331f293cbe7d19251208e3df479790630d3e4154243804729aa3e3283fc07d0ae9413682687210ec606540af857508b6016483cc0111b1d413639f904ca0e70584838d6ed2bc541361d68e33032910ce8a8943f0ae909ae0ad8f4484034eacb409739086600b410041b98372338a12dc26b04b5411e83990f8a07340e41ee83db208d3d2e8268f4aa0df097413686549deb3bd47a5506d86560812834cedf027d419e1e281aca0b73b7c7a250438c16180468e4fefa75617c20a6cfef029910e622b843884e3097c138410582b6041281fc33f18cd17c639f97392d02410c2f8503d8cfe129a816cedf25ca4ce2801d00307a20f748745003a2a60f4c8654fc1a00657c47e0427384e6585a6d7c63f1b5d0cc61e38330a04f112c22291ca87f302e40ca4333901a056c0278f450e4a47d44208333057e191c374936507f1408e3058bf688a7114c813902b059e40b2134c19504d2065a7e0d06f1f813f6687d8fd9096e43d26f7d40f2e1a37ba80ec6fb13e93f4e0258049008a3f927c0c035007200cc7c04065abf601948364fb982ea05c41da81d7005d3e8e7d18fd29edf012c7b7414d829a408c0a3902a9f4341fc0a281510d3e41e27cacfb91f413cbe84e8f9321e6419c79790f09efb314484f90f91f2a3cbc8344f099f463fbc78481af0fba1efc7be901d207d3df60dd965520e132667f78c990d3e3df264ccfa31932046a7d1c0d91f453f4e7d180dd01aa3e52650c03d218e3e348658ca11fa540761ee82891e113d3e266845720793a1e1da8e87203a0f541e88f4ea03b0ed482d83d3079e44e2743c3b52e0e3a1c89d8a9322893f6e9288fdb218e40747c64e87851229dc5448a8d14f61c3c7434ded8c1a18543018deca0ff05140a8908286631c94198507b878e06b283ac8412d09418e34f9062a0e71a7c864505ba1864304549913a8907120c7ed504da09a45d41ed913c8907494482d84829e97431c7a590d4a07b1a5c26784cd08ea10da81dc0db232140be023903ca05312dc8c74fdba05240ba7aac37f051e3f6a1bfcf5520750b1e1bf83c7058d41be1ee83d520913fbe0a58fee9eab1a7c87a90691eaa40ba7dcc69f1f71407626a80d7203941b62e686eaa0531a7c814505b89aa1a7c80e50558d3e4302826c3d907ba4522821c3f3086505f60be802e890749142419068a083085c888503d8096012483a50338fda07427e3c0510442020a7e2d03d20da0b5483f445388a60b4416990b89f13087410b90329933113c64c821d2bbe085c8364c99806a120c64c82d3210e3f1c7c5961d008a4c7a64cc483006a3e247e29073091a011464c879aa07b0b44169906ea07740a485e821120393fb606d8fec87f310e41fc414d829a052c0a190648c0b185c30786051bd940e681c83d920753ace0268eb2a063005405c5025a19a453c1ec91429f47409406980db1f4540967c680d7218d3dde7bb8fd301963e327e0cfc1207140768639063089e120a801d07907a641ea7e0c3d320793df6820903f1efa40a47e09043091a57a27f7c151028a409206fc04d01be020a7f6c0cd202d3f6ea3b94711fdd3ef60d381050355042e22c810a9eef034c0668f769f77450c86683d322a93ed61448a848217039c0854fad8c7a193c2534f99851229fa784d04d1f5a3fec78490829f0f0a0c9bb83db07ae436a7c2d19907ba43f27c1c289151a29f454286ef1ca93dd6011813e820b1cfca79877102093dbe0228fc89ebf033c06a8f74825b03b4096411b8296496408d4f55888a120a083c047020d3d4e0398357027d3c260438f08821700540854f518b9a18ec373941505fd3d3e1e690ce9c4b012c7124f4d81b203547c74f4b87ae437a7a2c103027d3d0e7c38f830b623e12797c0f32945338639282b506650efe5a683bf166d322667083b919110cb6196966e9e57436486583d721c50b9607b82e50dd53c9e13397149e47086c10e821122453c7e894820d22853c66191967e9e2b0b4416a910e8bc7534c2f14f0f82b6326a786c21d21411576393855c817f12dc05f4f09a5de02a276dc4b71db53c167828f091f7e121c7dd4f09891212348e94f05a39e3ef424791ea9dff34ac25a84af20213bd61ed83dd22e92ab61a48676872f0e5c1178669155a0dc2777c28915013bb673d927e91831c6446088e89dd70f142308b489dd303dc2e487292a013b962e386790ca9228e02688a29db7032c05f4ed788a2087439896229dab1104aed487582a621d2769c0db091a18cc3ed87dd0f8e4c3ca59956a9da303b4ab54707854e0e3437d870695c34c345704ecf81ee4fca765c1cb26e24d0c60f4ebfa23a4604169905a9d7b168444d4ebba1de123c7ca4eb997920aa45ed4eb381c2020a752c6852ec5096612c954308293a8e3428a8a8d0f1bf491197088d071a1c3418b769d37141427f8adc89a718fc31c804d00a6134a74cc6fd0e0230da44ec29f113a482a74bc02b005a0b1a623cbe3054a311a74ac689274d0e9607b82b7074a58b23adc66f0f0a1d6a748d11922de0b4c82a4e8f89d616ea745c2a7071a0dc2744d50711053a1e90093e72881060e162818307053a160e1833d05f50d0e1a187130e651d7e20092f5183d1d763ae875f0dae5122242c685045e) (ReplayFast.packedGroup 6 0x1662d8805902be098407e812501ee05dc03f86970ec609cc0d1880d037e15d4265845b0c7e0b1a02cc7e904c201fc34b805904020aec0d1971301290aee02c820104c2068c0bb817502e21e0403f819d076a16c4139c0f70d2e13342678f4f00a60fdc7039238840309840ba878100fe21040b1869700b2158c34c880d0efa02043f490730dba0a84100819105fa3a1a100c05900fe1a5c3f4869901020a843c085b110820984135907302ee058c39f876304023e8c00882731f823f6a139c69927023ed41448e9b1f0509862d8805900fe09cc34b82e3290e11b4265889100fe0164139869705c6521c23684cb0be6016403f8273032e1a5c171948708da33ac26580c5009a1e0442081a90ee20f141da80f720e6098434b846d09961d8c15c82bb1bc63864216907885c75d040d342738b6201fc420819504061e0402c974f03321a5c39f81a7035201340628771078a0ed407b812105c6362c68686ea84c31cfc17f891526fd080625194e308da116c4ca83ed099506e633d84a680ff01fc0dc818d2d0a069c07d826083731fa403f815f010233b4041845b27561d8c0dc80fd024a03dc100973725ca0b1a100c07f02be06e434c87e902e6063c0408ced0106116c9d5843d037e016415085b104be3b7c83980c71efa3e8c08282071e460804650869f1de908067d09604837301643f4808119da01fc0af808308b61e049d58763040206641da80f705e609ca03fc1b92d0a01fc0dc819f032906e60408ced0fd201fc0ad808308b616c402c81b906063d1482d809525ca5bc2181c15b0f0208040d5819728ca0ed407b8f511f7906e60408ced0fd201fc0ad808308b64eac3b181b920e6499c97280f7058f176c83c41b9810233b43f4807f02b6020c22d878100b206540ba8173033a3d1482d81a106660ed419481b880ff1fa4926927300fd09ce2f0907880ff158c0d6907b0f021d8c008807e8143051c0504095812a02e2138c54102fd09860d3840d035506e60dc82fe84030f1464e81ab0352031c0ad8f7483cf18ec32584a0812f0f44861405983ce02dc02c407f97162e347758b3280b3079c03f873f0d3233b42d88781012e057c0df818d04021a5c265863f0c96016438482610ee210cc71980ff27ae36da02cc1e70b62025c0af81bf0402133483a818d2e9e15d49d5845b0f021d8c2b180590dae1bb49cf801104e235f46628da71b123d1c63842718c022d446ce846118dd080604b815f0aea4eac0f38763040241e2130c1ab035241d4101c0fb2e6d08060c681190213498490e409783ce1a642d8820106fe1a5c3b180110f0233b403f80970e123e543b884330212065a04bc697010233b43f4873f0d32171c33c827106f2025c7a58203099e13347a79471066222ec23a8f0f0906075c017903901d656a2101c1a3032d0806130877304023b7c839420184c21dc43b9878104061c240f3807f0e7e09cc2e496812bc200ac01683f307ea080437582c7032d09ce10185f084c33e54101c08103ce1cfc34c811924ce0984139877306f25a14101427383ce5a1418142618cf25a047f795f704c2177a101c439040601fc33c81970b623d2c3b18011010209e40d09249089e0fba101c43903ce171c39f877300fe16c47a587630022020467681d704e6080c7099375089e0fbc206c15b29e50fbe7e98f231e9651c40a68f552c0a00d481c430381020464933869903ce01fc181819686ff058483981bf20ea13321bcd67304ba1a741988ee484e31cfc3be86d104e20162181c095010205c40d6815b20d215d422d9275066606e4b2841098e7e3b8408481a3099e3d3c31f94c51b6e5ce49eb830286670ccc0d642718d460cc4a53420185fa0be4373827283cf01fc3b181e702be15d49d5819901fa049408c907883cf01fc0ce40a1861a002a03fc07f0b92171c2f8407f80fe063c0c88ced00fe1fa42d886990142128c22d857502b610cc251903d08de104433f972729c61cfc13d85d903ae368c08487712585028634c8433014104a60d787dd0f7e1f6c3e380ed02520454b298341208104160238f6e814304141d6808100fe05c40b980a102b653cc7a2905b06c640b40dc8332814301fc050810501021fa439f825f04e20802050c07f075a16c47d181051f0236bc323808119da16c476f826b20e624540a687630f0205dc3238edf06f206bc3ef817107ee194c31f873f246e0284384806503ce1dc401681ad08fe13246f68f8c8143191c76f9237035e1f7c05087811f720fcc7c6844f204d0de600884828663116cb7c410588b604140ad85748103020483f42019dbe16c43b183310cf241e440681a3099e0802198c76304f6177c1bc973920f1097e3b98697258504162d88fa30fd2116c35195f7279e1034b7c857500fa05840829389004e5a0408c82450ec60cc41d38e9706fe097c063801119323c221bfc6790e7e09ec77285d90ede1baa082c02d2d021d8c9288331040a00441bf407f9e5e02dc797827504c609bc3b183ef00fe1c8483c407f87de1e04384873f0ec63e543b981050caa40bc03f84c68be31d8c83c44c78ec641e4b4085f1098e069a817d6e920f13e563b1880d20f10fbe3f485b10e7e177c22d95f7081a15d41f7815b1dca4e243b992c29e5f1e0482687090cf203dc2d88245032a057c93081250aea06fc0148081087a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x301e6038d71207d2f465e88c2a9e9f12bc25a900c937326e47ec407980f2031a7a5c01118353d1e09e921c9e2b3c5481a82cf20912bd61dd8af49e8708e46de4f2f971a2d0407c8b569e572d4c5c480f916793c26300860b17553bae226856e980f35c460345318a624ad2609c1cb0cca095a607cf0929911c6e386834f054e0eeca9094ce881f1c6c2074bd398262d4407c8bd297a3303c5f180f917a10d0e37a83429cdb0f0446c4dc18a0a39b22a3c5051dd50ab615685a10a8d0cd619d83351b8235024b2c96511d53c3e7878bd1069230aa701c71b0e22380a791c6ef2dad3c3e1a78f0e9b67162491492ba9aeb182c5434c7798ee35d407c8db2986b1a1461a4f0f98560cfc6424f098f2a23bc68d4c43877a310a77fc60b169d31866ac80f918c139861178a8a9c5319bc3c287589be71c5c1dd8df3189537be2d18dee9be738a447449efaa161a84052845f13dd37be23382468c2737343098d7e917f0ad417f48879bde37ca1bac3b906e90966b0582588a670564a7843758dde14ca123c887048e3b9214dc6bf07760a6c45f926506e913262648dd6987b2f5c07a8c3c98e7369c07a8c72989331246b74533855214cc230471f8df21bdc66045338e3e3824299881b18990dd673083749deb1bec3d64e2989fa38a2213c4270d293bae233887e9c531c047144ee58776556c3b5492b9256469a64fcc9f1e5511f6b70847c8143033c050464f8c7e191c35844cf8c8a193c2674c9f993e45e41ee914c9dab083c10c912681970ccc0658fdc9d8f11649e74ebb88b25be274dc63f0c8e1ad264ec6711939327e1ed83d92281114e32086490d690f2e16484531e4e099c0129670812f0f2c86e8097219d31ae64f914f079e45522f8c5f12a6a51ca623cc6b188d2256282846728150236046808b11293a5e07b95009d0f0fa46b34e7f83a60bea581c669160539b6342964f0b1138ce2df873b054e5c049054e29854e0e3485d4e1d8e7639fa70bc3d9079e4fe439949fb8cb61a144fd4e0f95ca0e3c6634e078d120f3633489fa872f483c3c983968797381c1e683cb2181381eb8383d7218937b699684e09bd7039c7284de387322c4211bc0cd046e51ca412c825288136be00283fb1d8e3b748818f6b2b59368e002848f090e38a26c5c70d07760a9cbaf92009b13058496e45e1889617826c3cd87219203547cb4d8781b2034c7d241b59bce06d46f5437f88b60dfa6bec44b0009209641288152ea135c61a4834f1795253e4a78e0a9a9f1bd43798c1891c31c641de82a51335231e47088c70c5623a43b54d33a5d658aa1bec2c506fa3872696c68f053934ae8f185ed226d345609e83c885270a4c14a808288fb11f419a4d118b2e31fa686c6912e3a132a67accf50802354a650cd150802374a64ed4d70d693266338949a885710ac08f4c7fa53e1d3c46b887d23f620d2638c33f1cd931be1dd8b5298d70aa41538bd09607198454344a79606129a134c2692e792c0e237974c937312d42578fd6932b1cac2b086e918d6069a45cc65b11721432492d3131da124563ed87dd0f8e4c3ca59812a918703ccab548bb8dce34423fac3ad16051a1e2ca868689db1a4427647cf82a61f3a242c65d09091c8e39187f48e070e4446141bd813a06f2096c143025911d610594b8823f1a4408f42c188ea0b022eec7030bb91f2e9368d328f73034c3dc477d8df6361a3bdc6531c1d1b0e26686c3099e014c70347738766521a3b8c7510df258023b7d3cf2bee1582375c45b2c410d9e1b38fba8d8713349a5869d8c96190c267437b86f60f2233cc0032ad5196684a85ed20ed002e8668fdd019e002a2f8c08f0f9502fe22280be8bc3111480245db87762d122ecd0032282460c1ea90d88127410c04944f39ae213cc2d185a11a9d13ce6ac85a51b65132607a8c7e86f324941bc8eba865b06ac19681a6898f0a24541448381b6033480a447fa0ae41441679036887b4a2435044338cb2197c54343f3a98e4e849004093ab2a348202cc0590126057c28043ef8b1a163c36d92308653117423f431187de476213dccbb071a3022049c09302b659a4263415d9dfe34b4695409384f61a6404983110d860572188c16100b24a14838415d80b209cc13d81910126016413d81a713725a12049c05904f61cfc19483f32d0a024ca4391f92bae1a5c36c81a30b7205740cb84c106210fce02c827b0d32069c0c884330f2209ca194c0e70b7109ee13d815b090659a4194427b8d3210cc02c8483032a05cc9e6819d0b7213cc27280c7060610e426a817102ea4a142b184c919da02042808791040e050421e83f31166385c20483b51f7209ec01744c9806a00cc7a144c780b216e2241c0590d321fa49e684330b72117427c81952bae068cb34815b250a020410384ad0282578c181800b035e1f6c3d980c12a9911fe07184f8887b0c0c7918fd3001637b4b02442d878a510c3bd86dd286510362578ed486070c0c7bb43f788c600ea1f9cf23020a002cb02844b088a47321f7c4b720250dfe22e84a286f312342438f92866703340698f7a801743347ee833320d6002c85f4333a1b641ac18690be865357e4251431184c61952181c0d91ebd0b8e89385ed22bd09ee33f823904f50b1e31c976a85770514b0242739f0e4092130d16b208a14948ad4201862215fa03fd2d902d5) (ReplayFast.packedGroup 6 0x2bd49548b3a86ab00446d442f1989a1ec41b5405b8ce608ec02d42e78d161a245bb42cb85e2381214dc0111b4d09d665c84d7195109361c6871a83cf16846e041e587220a6a0d8c6ff1c6500662d88018830b1e04b6d40cb814a032a094c3911045041e1c68d8a81630e3c72f40af8ce622ea051c70d04e9026604c849c81271bbc6a7407589323aea032c14b0251018e37f82ca80b71d0c1c340558c5231b200cc45d0f95005e1d68e22802b1bf43af40058db21b9400a801900aa00142e386d300b6018c27880172b32166c2008e2914a1018e02d805300a2001436c8643149636646dd851d28de17ea02dcae900a6014402785c91db23d6c1aa8a248033005436c86e5003201566558cec803300141fd81e700a635f4027805b00a200e457489c306aa005c6d184871be23d847ab81071cf9005e0298ae9138601442e489d5139e340c2b2946e802b00141fd863b0da600543b091171c52005c2d880551b32288403181b10031018e6cc8a21000a147424781931c55015636c86e50c76295c2ab81e50ab60ce49304017802a1b4c714863b0ec2005c6cc800507f6079c00c84871b4614940c98e62802f00141fd81e70da638a431d87611ec63db400c84891c5a1dcc724869d096a25242e385c91abe358c3008d60802b005400b85b11d62005c00a806300ca13ac02a8d7d0b6218ec32186b305ce399403a8e1104123c740a88e5880eb1b6437385c90b9a057c0ad8dc700ea25fc36f4065800a0fec325863b0b92172c44392db1ea2221c2d886d9000a0fec3728d990a4a39a40af96690ac202c43d04063802a005c2d88f70802f0054002803907f6190c31d85c90b96079c0329589002e4c2422b824d087610d42b9805b095a1a740318ea91cd61ed424384df008e1ad4419885f01c222143cf8dcb1ce5018e00283fb03ce1a7402d95890072190c31d87b50d6a20cc0c280e1110a39bc6e58e732c09005e032800507f6079c321864b0b8e172400b8ea91d4e121c2658eaf095e33e467b85ff19f900662e485c70126347c5388d26802f192c32184cb0dca162c2dc8065000a0fec0f380150db2171c31d85c90b9a1ed43c186b5015e005c6d1848701ca515c7b28ec10baa00642b985710ac23f1c0318de91d2615e46e940199aa2352c2cd8d82802f18ec321864b0dca162c032800507f6079c3da86b50b721e0c26580150b8e17246818525002e3d94731815f003215c44198ec1030a17546f48d1c803302bc00285c70b9213cc6a88597194217fc6894017800a0fec0f380650c76190c32586e50b161ed435a82e70b721e0c34c84cb002e562400a80390db2399c42f883f003215cc2b88561106622143cf8151027a4a6c75a8e871e15006634c85c70b9a028c830945700320662051c0af0c961b942c5800507f6171c0518f5d14c2352c68940a38c961b942c5800507d2313c6b38ec509e612bc2ff8f6a80cb00542e485cb1d5a3d8c00b80652612115c12684350a5e3a042568145035e05140028447002e171c2e487e10cf2213430284e080cb3db432580051ec6190c31d8f5b09960fa425780650d321ad47b585ed030a3b62032cf63095e00141fd81e70b8e172403280931b1e10046b186011abd019600283e90b8e2ef47b585ff1ac1005600285b71b5e1e0c03285b509ee13c427584f50d5e0154b1a80151d563a9c757851d0a6a559a00ac64b0dca162c05780050b8e172472180150a4614747788f6907aa0f742798d511e9e165c3448ca0802b005c55180050072559c68180a3091e1e840ab80fb24c200547a982091aaa3b84b0281930096389a721caa31ede2884ab380a300320654b428017000a00e42e485cd1c8658140d5820920da3b22681c5c70b92340a733c48709c501962db8daf0f0602bc34c800500720fec32586e51d5a3d9c00b844902a616d427586af0b163db402a96351de613cc6a88f5b07b6555c1ea821b288e012c79a879d11ae019441c91fb1e264aa430c48878c961b942c587b48877192c37285c90b96484c0c4843a8f6b171c2e488871b3225242cd85971a25155e7b685c71ece1b6437285571eb614d43da4daf8b6e36346cc4a57800a3d9c73385211b31292e2e385c9149629c452b46df800a00e47588edd1b5e005c36f844b0fda3cf2732c0e908ba372a72cc0171ee936662e385c91b1e171c2e48d98820f14740834a21944200120d8c1930361365e2d285a113cd1b7e0a581511cb10b9e0c28d9680cb00141fd86d90dca1b7c2e386d3044e0b9c0324a218a3a149473249c3800a171c4e189f90802288274fc2e92d992a8e7ac800495272a4ca448aa29aab3a7c6aa8eaa9eeb001401c96049c87012c0228e429edf563cacd4e9f82aa054c74f4e6f8092011c7374f1f84ce5492512c5ed144939ce7398e9f028e39aa739c14502a239ca2edc5db16d931ce6398cc69dab3b5478f4f6b8882107c7afd3c309c13d6621f84491eb13d5639583369ea3490c21a4f4f8e1a544c3994c4f888e313c2714f0f8422389213ac71304e932de66d85a3196d028684d9137234245ac050901e893b12748c34c93806a00cc7bf42758e1e324a131c26304ea195247ec8fd177925660178dbd12b135c636886d50ab530ae589834f167d301e6038f0e8a9b15349a54679808e1f6c3ef87c70cf21e7a188cf4f0621301e60385a32d9d)) (q (ReplayFast.packedGroup 6 0x1bcc399851b28fd026e006907d2ece45a40ad8500810b153caf080270f5d003e256916b2ece45a48b6857902c64334006907d1fe606ac047959d096e1f6c8af87d30fee153c21c8ccf02d61794182832b0646003c8938ed503e901fe06980cd1f4e521c7f9400da19a0514023916b22da16dc2dc800d00fe3fcc042915b0072026c822815f031a228c7d3820901a6112cb02409b81da594c069809a810b01fc7f98171010a049c492904482e314bc2a0915f07da5822093c63301373e9c0c881a318d5021603f8ff3013605140af818d11463e9c104803301a618cc3f087af1c4a457a03fc14522d60334ace87db0fba1ecc987807f1f4e021cb0d95e72ba2120425b915b2bee457a03fc1452b3a1f6c3e380cd031a4114af887a904c21504b25915e801b42a407990cd22d645b42bc800d1f4e18cc044807e801b049c00684e52439003686690a922d645b42bc817101ce11740a2800d09d6073405c8027010a57841b4915e839b45ac86690a908ba45b4006857902e242a40f890cc801b15e471e84ad001a20842f8915f09863fca006c0f3028a03347f9824b22be15041b4800d039907c68b684eb0ce64d4c21c915f10421decb7a4171a2da051429788c32c1e1f5c3e88ff3010a20b42d484ad2c9900c60b0845d0062032406980cd115235047d38ff3044e449c0c68191033e068c8869045229e41f48aa82d5040100c622e817120fa06840cf916d1fe623ec3ed87b306be449c05e808701823e9c25b80e722be01cc0188209060a07c247dc1af029631ac0c7904482e305840b88125028a41148b695f1035e09843ed87c71da214bc2a0894522bd22a606d80cd22ca228c7f9477b81b603348b28ff3098a5a12204c4091b06166c6ec44098b324bf2163c2c71ffa465c2589192858f0b1c7fc84af1ff50b1e25a9028858b273c84241d791f63f320bec17d04760e9c16292bf1152075c05b970f024a56cc25184f1287d0b161628179273d05f605b83a7047652441d3877b24f602dc1638199081205f252eca5d17b1303e3c085b690ef19a443b47558b361d525fbc59b27212fbe33395490ea52dde2cd89fc9677039478f456d8a3e15b20f8c7b30fee07c405e4af59fd60c347e7491d9e562ef21a9c91d06a60f82563c0ed0a4a045a1cfc39f053d2946027936a92bb1654231895d04565c2a3dcc4850f712746a9683c50dba0eacb6c4973a4d2322a482c80914a11d6e0d58d15034d164606680db0979145628a89730eb65b74a008c570c16314a28acb5f0e2e25cc57a928111d61d6c2c8823b0a2a530c44587170e6e241427e8a2317ee2b9cb6e8d20920b1c5c39b8cff17de141457396dd1a0116465af89730eb65b742c884fb09fa141459d89d12b7a24147108ac696770adc6b58cfe8b232d7c38b897315ea4a04475875b0b221dfc4e84591854a16424e8d02317e5164639b85912b7a2a1a4b9c75b15ea2d7c4b989bf875624624b9c71713a2388468b85a10ed223ac4458bbd0efe2fd41a796f31a091dfe0ba83a48eb72d143bf897315ea2d7c4df8b3b29861d6c38b8d17159a16843b488eb11d2483c9a28c55067219d45de86391a3e17fcb188d26967725cc561c3390c7e05dc2c749bf92e603dc7148d048eff2d144b98af516be1c5c94088ed11d223c44048893241e1e5c3bf89bf0f72530c561477f92e62bd45af84fd298619d43bf8d75159d1dfe38b928111e21e5c474920f11d621bc476889310120e3c14487b907be274c398877e92e72cec58b47b98d0a197c1c7822f01620a249f4897307be1a841f18215089e05443dc4b3b95ea2d7c1c6850f16b92bd63b183bd0bb60eac9608b2e95d31bbc38693ca937b0ca428189bc84a7238c3cb88df1012094c74283de90670ae44194aa395463e7c1ee8f9095473e747d483d51f1d29c638b91d50b4214148d14a6197e6121461b4a578dea0d3c7a74a5192e6070c2ee4a4b873a4f1c14492b6944b28945388bb50c162eda512cbaf1e122eb221bc80d2bde10da443caf5110d288692e84e52bed05260a480ed0f52147ca5b49cf8a7614e48c949c98c9e33aa4e1c6670cc2347a4dec69d034d25fe6438de701f2337a17dd71720ba4a6c17d49498cda1ac2477c7831d1d00be6db947b005d22ee1dd8c42910f2d0c1dc8b58910b199c3308d1290ef0e7461f48618cd2199c56340af815e533242fc0111711216e5998375171520ce0ea82fa90471c5c5c84705966e1c145d247cb874627220bec17902f91ed644d879511de2bda3d8cfb517451e863008cb48ee70eec1c6850e80ab13fc02a93948ebf2cc459a943116751c6e5e480f917ed1b9e97d82ee8dcb026cb2646df8df21bdc6c94605ae521812264c4c919ad1536066844310e90016002854c84c700141314533800a14ca172c00505c91b66002906e8da700146f546b3800a3a5a1bec00506f9096e002825a8d3b0014a784655800a3942325c0051ad1190e00296448c770014ae34629800a573a302c0052a7d17ee00294628b9b00144de40ff800a03fa2e5c0050ca917262d1922b2452366a2e3c5a3181d0bd62d182f52455162e63b8cca8ab72d1c5bd8b3101f22dba0ecc0f703b219322abc3e90841148e42d84e089bf190432486b0893b380420d8dcc8933218443b44898d163c6a21dd447285a50e46834435a55249fc3458c62870f) (q (ReplayFast.packedGroup 6 0x4a3c474929d2a7a069a2d3c4c114ea168c50884ff0b4e0134029804f0b46075c233852f14d223cc68d84832bd621fa268c3db09a2131451f45a7945a28440358053009a01bc53485750aca40622a8c053009e14242d38a690ac226d407c872b13511346268851b898a27f2268c6f907b613040298051009a013c2628a450d165b840d383b702c605d44d984d11436294451d85631e9e03d419e8995134513462d28128898b0134027817a8987014c02785a70a1253f449a856113aa03d4395899e8983013402984cd00d601bc4f884c113ce12ec2ba85b48983013402984cd13ee013402789e30b2e069c0b1817503ca26ba24bc051009a17b47f484b122690f6e0268053099a01ac034806d00de1e143c085b50ac615d46ab93ed0542122c260868b092e23cc1ed83d507ba131414489170986243a262cbbd1416130e3798f4e87b7014c02683db22b91306029805113da27ac300966313d1125e3c2806900da355c9f682a1009a014c035804f00de168cb7081a709760edc0ba8a3b1472244c4d982ef0c160a241c7822f11da28c44828d2e8917004450b44038d160f321fbcaa91b010c461888d3087eb0664ba4819c87b73fc4258916287af0a64b53800c87870d2419f8b2686d30ec459342d185a20104167884113a224721b3c0e701710d7eba18b2686671dd4368926c859f0b440208781059d0c3e3c093cc85a34a8436895730f0649c402088ef09d61fa404086b7052e19cc99e429b8ec6217a020c29b0082210448e429b85a20a6c4208763061e0edc167801116660bc45c5430f8ec657bcaeb801110b62e02178c2a90722196c37783751c124ec440d88cd0c2a0bc214dc841061e016414d80411e5d0a6e3b1829b0b6d0c3e34b872317190c3633f85cb047a3d0a171c8fd02150b46020876316920044167d271053b01642db40418d2e0a741e28841078605d40d481ab04060654a4383c5101a1a5c420933f273601040ba81a884c33104127cc3919e1092e61c8c4084030e2c0bb8199032e5d3c08441e38fe22fe20e6c4ff08c64eba0c9c1750859063e41388ed282d051e1b6874c825b1a1432f8289045e56fc1c780b1116e27ba08bc28902170a6400640cb910623b441a40ad87761ee2018c66707ed007e07d813f2cde00c2003c0072002032c7ff801f1d3e3f0a00fc04f1f9e032c7ff806b00da007c182857f05920d8a00fc0cb1ffe01ac0368360800f001c7ee401b8bc6045a003c38b0036001cb66819c800f006c0038fe100da007c0f1826707b60032003c01b009e3f3c0a28053202201447f5806b00da00dc1058007200e02b4b668fc30916073412287c1021624c480b40ad80a23fac00d804f1f9e3dec127848b0495001e0288feb0416013c7e7814500a64044003843f015a3dec199824f11a2123c80f40ad815a3f0c00d96cc815b01447f5804f1f9e014c808806b00d201b4037848b048a40c424081468037014c80880511fd6013c7e7806b00d201b403780ad1f8604b419980d91fda003400d8fe109160914085818f2061006e0299011009e3f3c035801b00da099c793810b031f120480381478806407a096c2c9009e3f3c0568fc3022a1f0401a814500a640440288f0f1fd502b6164804f1f9e05140658fff00a640440288feb004201bc1768fe1025a051c7bd824f191a125c3f7843f0f56401cb0180ac828f04b40288feb01963ffc1768fe1041600dc0278fcf028a014c8088021000e063c80b9607028d063e2209604828f0214803412d81963ffc1768fe10592014c80880511fd6013c7e7806b00d201b4037833301b206340068fd1025a40c412294590fd61f1c4618541204104b6034806d28d1032e028804f1f9e2bd4130812d019608047e140cb83263dec019805320223f74065844504c201440278feb1f9e051c0f880f307b23f440c790008327064c1718fdc825b007c03682c9059e3f840f1812d04de099c80083d7001904b603682c9003e0b3c7f081e304c201440278af51fd6083c7e7814700a640447bd8033061a3f0c09682d10f9a4004132800d01aa3892186c2c92d990b8e1ec9000859f09840278fcf05a60b3c7e190010326063c7ee83332bd63f42130c04f1f9e014c808853b203614bc676424bad9a3f0a100cda1025907c6107830d0f79073616a811482e3193c217416b8f7651ca093c4ad2d09028e26888c281370c340a29478810b012c01c843f2c0901fe0a984512c09003e0a98d7a801b003c006916902a64332006c00f001a41f477d90cd02a2052c8a1904501f6026c2a880318a9618a2007c00d20fa3becbb3916902b6433400790a922da16e40cf8ff3019a56743ed87b3034201fc7a280c1095a12dc8af84392bc21ca41fa86b300620d9a03fc00d20fa003c85481a1219a5d9c8b4916d033e3fccace87db0f660334993915f096e0302007d0cd001a41f48b585b922da15e400782371fe606948aa808500fe06bc3ed87d3100604041dd85ac810b45b4007916b0af2058c006907d013614bc0b6813d0b5234f44468c610faa040203fd0cd01a63e9c006907d034a3bec27284c1098a01fc1318c6a801f12b48b5976722d216e48b6857908ba058c006907d02b63bec77c8ef7001e06940719155010a026c2a8854b02da04e409e91a506ce0cf46a0862905c6598c8939045190237740518d85061e) (ReplayFast.packedGroup 6 0x2832245c61f27d9120e652930d17e511c6209860b08e2265c5c244718826265c3058471261a2d3a238c4130c16265c59044138826530c4cb8a4f030a0ea45de8967175a2d4c4b18291164910f65038a09182a36441488cc288270ecc48c406980d2049219ac6d10dae0cd2092c72b0d6503fe07f812488231a64777810a87b702dc1d9819886fb0e8c3d243758d1a13d4358405381ee0adc029831a85231bc438683bb071a0a9c1a7824d020e5a4ca90837502a620bc0e483df01b218441484375854e0eec1c68b0513210d8e36086bb071e54220f3c1e702f90cde1e092f2825f0514991812e861b056c15041178d32045a003c007061905f6003817c805f001c01740af800e02ba02dc00700b50bde0038e64858b001c4ac42bf800e5ad215dc00706f90a4e00382928557001c42542a1800e336212fc007126d091e00382f683e3001c3254017800e005a0f3c0070fe907960038e1a83c3001c70c415d800e5c8a094c007057d020e0038e1280df001c708406d800e37f2035c0071b9501a60038dbc80a7001c6dc4051800e493a027c00701050136342843c80870d9c0ca4007800e013402781a6804319ec096401d8e1a13a2003c25f0086014c027812902ba1564003870d0e2e28aa003c12903ca1e14010800700390086021806900de5d0c1ed8338803b058c12f817702ea28e44c48c351365001e094800703ca1e140218053009e05742ac816304be01ac036801d09ca134c28a83390b2a118c1b180210b4227e2010c25f0042079c0f88dff13250086029804f0ab201345158983069e467486c91930a9a3ff200ec577025207943c2804300a6013c0ae855902c6097c034806f09f25d0c00e83ab07665b841db802103c228ac4c189b1261a27e2010c5a10b46279200ec06d00d601bc021806909f25d0c1b1867b02ba097c3b1805300a20074010804f0ec2260420881250da21b5cb8783370bf2591c1558c9f180e412a0f2c2a1008505762d8815c8253001c0b1825f0086135409481e5057628b44f88a510d16158c5348a110e1a1bcc2a88a3f02ea168c23389b518a2385c12342bb83ca010c15d8597082613c44fc825f008613545288563141e278c505870d0dde1a2c2d1865b18a2385c8ef42bb84be079402182c50a36166c37c84c30576279c51d84f10d161c340ba8a39126a196c20b42c5898a286a0f2c04309ca079420982bb0b3627e490a89fc8577097c4e384c316bd079651689d7242a5a0c51f412982ea001c262825f0e2e058c02196e1076e079427282bb0b4214143b488e9253a162423189d7025226b215dca3f16ee271a0f2cd9705760eec0948a3f03ca27c215dc9b3112a26ba0f0c1e113ce26cc4c48a5f1225078655381e1135e07962a38c4a83c351049f48900800f05d449a817702c65b841db81e105764bac47188290f2a097c0218053009a001c9aa84f103ca28fc4e386671ad907962c281e4800f0aec97588e304be1d8c1628787000d0b1651f8a390722143215dd2eb11e2097c0218053009e0a842d887850ab20aec1628a2705de28aa15dca3b05de28e2150c15d0b6d0786b7083b70542097c028944127d2262448994c3075a28fc1c887031d0644ac51982bb03c2446a150c2a1000f097c026804f000e44048f8909b019a168c0a281af0fb61ecc06041e583ca27c20aec06902ba1d6426980188543097c0218053009e16c42ac82c5054251049f4898329862442162c7170b050a860f28a2c83e3014c02781f084bf0a84245806905420b1402185b100a6013c2ac878104be3b7c4978977126a25bc1ba894c858b013c026906685430a8423889692d560b12238c06b06321402209c5990b2e27020aec06b00de0572155ca05141e180450542a1808601ac00e802100da01bc50b8483117a4e8c527899d024a104452a93611242072c15082ab14de0d8cb34841285432484034806d14ce0a8423842ab80d60144027806d1c5229bc1b186d71eaa0aaa241ca75142e010c029804d009e001c26281a7148a058c2cb93e313be13944fb91e3096e47c21edc4d309f1073633181cc86230a2400642c592c218044b740438086014c02684cd128105766ab85748087010c026805302b90aeead694ad0a150aae15589aa83af56f4593404383ae1d8cb558043002228120f8c2c52111010e2da84830a5e013402984cd03ae07c43c183db092e476c227900f01a2014489982110622010c02c90f711ee0aea241c04d00a613340eb81f107b6125c8ed844f201e0344028913304220c4487b81450cf247921edc1d70f06013402984cd03e20c4402883db096e12d48988211090626e406681452b3a19e430386031779120e029852f0b3e14e426091d687b7075c3c1804d00a613340f8831107b612bc241852f0b3e14e480584c180b2131451c448380a2013402984cd03ae07c41ed84af1fca084422783111372036c0a28679035d0f6e0298051009a3f9c2f690088623014c028804d009e196418884b7095e3f2a188c053009a013c84984b51f9107c63b1801113c5075e1ed84d10b4e1304233805300a2013402785cb0bc629442b183110b2e285c47a8a0f0b461bbc3868d1b03ae23cc47588e909060514af5888b253a1ccc2c485072cc62814303849703e244ca2f1c053009a0c442cb89f88b970f6c26884c10916167c233804d009e)))) (q (q (ReplayFast.packedGroup 6 0x5a40d893710a8a095c10d8111014e02ac08987ab05ba26343fd881710260594997922d0fce175c3ec83fd0f1a1e8c18981f683630e4c15381cb09fe1bfc40388151c3a0b5c3978d36822308bc1c982a70396199427f86ff0f3e1e3c3d587f7030a04440d88257100e201444488151c3a48b416b83770fb2059c18581f70bae06dc1fe878883ef17ac0fb41b1814e02aa0c2c22f07260a9c0e586650dfe26347178167015505a63088d36814f0e4c044846b0825018e0cd8b8f09fe10c437f85bf0e72118c33184010b2a2a440e58a03070228749f880151132227c01980a70ac6114442b886b092229040a784d5036209f40c2816900ce018c43185370e5a3baa0c2c4d513760614117869b115909f6307818482d30e0444f886b1482044437f814f0cc6118c2ca840110ae124427f81cb002a114450e80a714260224019889927e216fca7280670fa6214423884e10d3e05a476541b184fa33cc53982a70362227429b8ed683372db45c784310336246c48f803116220eac245816300221d72245c5bf2e12284c343888110ce29041668a5b0e5a2c3a018c5950802198c23186ff07361d4c01888df11ba4cbc42a8867183e1254b21814f0392022422780d72641066e2188a0303960e045098a1d113e058c052886b1482043c5e383ab033506160c285b282d308bc0b4447190fa5c242318739096605a411788ac88632fec60d85cf1d3210c20a7c4ff0b2a1004520814f0a4d10c660d8f4b0b2a16dc2dc856309aa0732212c22f054e10041c08ecb113a22641e8950c882713fc11782a7131a0ddc4138829265e1e5490585250b0d0b7e16f89bf17110c4608b8a8685bf0b7cb6e8b8485bf182c5c542ab8de61bd43788c1084f31bbc9a793c6821b2d240948b5503da2d5c086876300224f341558b51168a1804ba38b52821b2d240868b4d03da2d5c094827905565b945a242ab96aa001c5a5856501ee166c57c830911ba2d3c433896d023219b41884279969207b45ab8b55000e2d2c2b2812901ee1e1c13c8b450b362be418488dd03662d3a13cc10d2dca2d320f6cb5503da04a2086cb490252001c5a58b55021a2d645b18b5703db22f43c286751dfe2d4a086cb490ec600445aa86f30252001c5a588bd16ae07b453d93c711ba235c445887d1446489c596810d168d07b60949757000e2d2c5aa81ed05d6235c5a2887d2d12489c5a34129969204a40088b5916aa2c541a7800716965bcc466879305be2d4ca638b5704f20aaa16fcb55000e2d2c58a834f2de6232c094801116b21a3c16f93cd16a10b7e5aa8007169604a400882df169a141439c8b59162a17044b58b2d0e4a1dd216fc12916b22d5458a834f000e2d2c38888b516ae1cd45a484fd00221594b7993cd07e6232c5a88b530b824a844b58725165904a65a48129169a2d5458a834f000e2d2cb7988cb23f64a3cb458b468557045c53d41bdade64e7475e412982522d5c0038b4b0b422d5458a834f16925bcc46591fb251e4b3c5a3818916a504a60038413169502d62cb8d5c800f2d540038b57016a2d6418c8b53061e1c2a05ac00716ae04a405a8b47031319bc3c2933c816b04a40038b5703122d54714878527462d3c3688b490d161c342d19295168a17fc0c784f114861adc5a880b51c9a0a5a094c12916a6001c5ab81bd11d6205444584bb169a2d245aa86f30e1a0bd42ca860b168a063cba18b4f14f62c544c093a3073248041a785dd0a3e0b7a0dec12916aa1c34a228188825314bc8838b530c022d52003cb5502521c343b1800716a614bc300860b16a2441c5a78b4927762d343a081bd15d2221c284800716a62d5477495b107e62c52094cb4916b200449e68b5116aa001c3008b52800f001c5a7831902522d245ac93a9031312ec5a64129800e2d3c29788db16a9001e0948b4506322d640c48b4725462d3400395b4837b08041ce81bc8313001c155818916990aae18c8b5928622d4434884eb02522d14333800716aa1c34377859919064ab446e83b7110e222c45886eb18b25842094c00716aa0c645ac86ef29fa2d345a485970b8e2d1c348842b28624cfc9b1843116a21094062868908e222c4ad8857302523f1c4ed412982523a74155833d076e3d3a238cb590d122d5438686ef165a221c4709263162a06f608c8a7a800f2d5418c8b590e1a1bbc36a86e10dd21b6c2848b49169a165c2e38b470d2211c45a7943116a21a242458b45267e11b432193630aa6001c0de8a7b24c60edc19d88868917165c18c8667255a0edc443855f043e587a238c509169a2d5418c8b591692165c2e3852f11b50c4653d829906222d4a209cb6316910f6e2cb94f487671b448f343a98dfa4b2c293418fa9860ea40c7434b8d32289213cc781149d063e0c78a4f0f0228620edc1db10e5063e2388b5508e2122c5d28b8b164e0a9c0c785a307760e341d996cb0dda1b543b184ff0d9e1c6413c80b72d1213cc63383f5116109e615383b32d961bb41c683bb09fe1b3c38a8997082619f413c8cfd0a2a50c46944279877609e441388692882058c5d78235148109e64ae8bae831f0eec593838d07665b2c3768997054e104c342867d15ee3b940c788eb11d223c40b1889310ce205490787971d1608ac31283db046a0b6416e834b069a070c01b827905061a841f1844f01b6581452689d31482) (ReplayFast.packedGroup 6 0x82c113824b1dc601cc796844d0f3a036c750407388b203a4039424b841e0c8c79083d51d41082e0b48f3108a20c142e285c103623b340fa87f90fda16fc75b8475041e0c7c0fc8301100221ec3ff8e5b006a0124030879d0c320a2c3178ee283f3083c0d88ecd060a17142e085bf01f64984a7082c91d6e082ca5841f7841e06c476681f91cb603ec0fb820b29c23ada0fcc1691e6211240d88ecd060a17142e081c910861ffc0fc42218b8a16fc16981d0841f05a47988efd060a17142e081b11d9a083c0fa880110f6072a0fbc3050b8a17040d88ecd03ea1fe440781691e62170c2df81eb8892076e203851d1e65072e2e085bf0e620874228861a8393170c2df8521080d05a60e481cb1d9a0c940b441cb8422072609e8ea1060a17142e081b11d9a07d43fb87db02b601848f296691e5906c60d88ea0838b149479941b78a9e3ca4025806102de111441e41b186563c84192819b87a63bf20c2c0db01b23cb47718221054105be2e185c10a5e153c7948445084105a610e8efc80c317142e080611d42052c0a881451cb63bf473a816f060a0c949308ecd295e05a20b7cea1028a39d40a58e5b02a23bf40a98f310282383400f416b896e05aa0b4c5c50b7e0b2417681d11d6d05562ca89732991053e0b791e4822358140a9814525a5029ea3381d081170eec117838f0cd500c62e7801500620c5c00a8031171e022c00884f10ce25a92045c5cf006200545c780a702220fec500808b0f0a19c489f80a516561e14946838b1522482c450880b1826044e117810c8117022c2cb8bc6811713c4008808b1882302c552887723d612bc8f1408b802213fc2e78e990116149c2b192c4822300540188b8f0022290a053c01500622e3c0088592811721a4433932f11ba482c0458d231621022e031817d0736378a031c24f049500c60188b8f002a00441eb817d021900c601896a7002a2e3c018806301162a940088116811700c4548838d054e00545c7803100c6173c74c81cb1332201c444881524160b74292801103d5018e2e78e99090230ec5858ec314ca298c3328063209e2ef2031c22f071a0a9c27f85bf0e720a141438063113a0a7c1ff83fd102e204c0888809245a1f9c0898c13268a0ddc0c280a702ca1eac3fd81690f19018e14382850cca0f441a687d90222209c1ff96288063173c5c78e99002a018c330859707221d4c46b922d10fa237443380b72d120044045810f032a058c0188933054e302a045c59709fe5d9c2944063831e2f1a018d7530075005603180150062332419b803116ba00546648063086231d415282df1b5616643318463142a1bfc1cd833f0efa27cc46f88dd11ae238c42a881510fa1e5c16b955103ee070c0e484950922113c06b808b1b4a1a7c57783e68117029411d8673266100c603184310dfe13fc04584010b2a00c40a785270ac600442db414f874e08ec0c785950802198c23184ff0dfe16fc39c886910ca219c99788552e1621f446e8c1f1b8618e43399709038602940b18277273e53b415186dd057a1f9c92d85f7029e17f438e8c94829f2be47024031811610c4031818f002a33cc4db8245137600c2045c01500c610c4656814f011617542e8818f1a72053c37f839b0ea6237440a948d066e316a0a7c5970361022e03184310dfe022c43388dd029e063c71b8d38829f19840d8408b8dfe063c69c86610116175c44488dd1c6d022e0c78d390cc213fc37f852d0a4e16fc16a82cd0ea623740cd8a5a802b018c21886ff0aee00542e9815511ae022c684818f1a7250641ca87528117055446b886510a600542ea84310392174c01b82a700c6091437f85cf08c606dc5c784ff0b2a370c520814f0a4e124406b82d508a207143cd930f1cba02a4045882a838b063c5394155971e10c4031801503b6118c43e85d5038a174c01b82a7048a1bfc2e785bf0e7213fc2ca889b2e121f9c0b2816704ae055429f853707d60734293886910ce215446e8dc3036e035c72e8a730f4d055612b843100c600540ed887d2e12059c0b282a70dfe16fc39c84ff0fce226c2ca84630baa07142e98037048a173c0aa81cd0a4e113c434886710aa23746e181b701ae397453987ab106e1e341f584af0bd2108a0aac431054e00542e985d500c6076c43e889b0dfe16fc39c84ff0fce095c2ca84630b9e1cb40aa849110aa237c0db8e0a82ab11442188015039200dc15383650dfe173c13e8113029e055443688671032237416c81b704c109f62b78871100616bc26c8a6d2c45095e0c7806283b7063c37f85bf1a1213fc2ea85d30aee34e4a0c83950ea623744338527054e1ce427f87e703371cb469b401596da066c00a86350c4a10c41538063048a1bfc0ed8b8e83ef03c4077858683b716fc39c84ff080216545098c1f143a4fc43f383a9113e14dc396885710d612440a780d703b63baa00ac01509fe2e3a00ac431054e1bfc2df8739033600543f3419b80c610c444c819b183e2e3a0dbc599072a2fba0cdcd09033606c60c78d3883370a9c1ca935e802b10c41538063245a00540c78d39072a066c1b840158b7e1ce42318663115a2e3c2008595183e28749f88015113e114429b88570922035c34d84b30a45066e1b285da82d307dc3d1406388621bfc2df873903362e3c27f806313ba27645688cad0cca072c1538393045e)) (q (ReplayFast.packedGroup 6 0x396c01b8eb70066387c0258f3101ce127c2e0895b08b2000473a964b19aa3b1c79480510aba14ec77e87311451012e073845902be3354027403980363c940008e751e5a00e4798845b1d42036c02580350066396c70f815f031a3a34aff95ea80973cb475080db00363c940008e7500c2170c79c804b1cb603b40d787db0fc2211c3e3884d081a55ac794852f0111012e7968ea10096387c00d8f2500723cc422d80011cea057c79995ff1da5012e7968ea10096006c7928073031a396c0008e7501da036c03091e50fb61f843e3884d2ad614bc0538f2901134eccafb84ad0902233a039c04b1c7e01cc72d80011cea03b47508e3f1e5a006c79280391e62116c03091e50fb6211c3e3956b0a5e0224794924b2765022622080ea80e73a847968061031a387c799814f2c39012e79680011cea3a3407980731c7e023c02540739d42000473a8e8d1e5a036c00d8f2500c2189c318809b0112387c03987d51e6657ac8f295af0a5e1f6c40180a71e524ecc79c84ad0af216b49378100814f3cb4750806123ca1f6c42385c30b821104093841e8137000473a80f3008e17142e1878b00e71f747508f2d00c2479201cc0391d41019e0008e750a723ce2025c0d100363c940008e75008e01842e285c30f16012c3e484ad096204ac794852f2765012e2e285c3197d00e6796844d000239d406d80391cb63ce429c95b71e6500e679680db089a006c79280011cea01840d787db108e00ac79495f7090253bc25693b30a5e57ac48a80731d1900ae2e185c10a76108200dc02b1e6216fc2e1801b03d500ae00d85c30b7e112c20280711e5a121c799401b88963a8441d87c7000239d40258f3101c6396c0af801b01b2036c0c280a71dc63cb47668e8d05ee026c77e401b81c6396c01c884500963cc40008e75008e0184033820900363b8c10c82131dfa3adc17692668037000473a804700c2211401c80670412012c79880e31cb6057c41d884705423cb400d8e3f01c2326c015401b80963cc40718e5b02be20fc3d5883b108e00e40758f29003603942548e1e81d7170c2e084b1083d038e42287c5000239d40308ac71e65012e75088450f8a000473a804b1cb603b42909686814f034c039c18d1c3d012e41d8ea100963a34750880f0fba000473a818d0c66387a025c7c7000239d43e78f3880573ca4b128f388037211442180011cea011c03085c10b7e115c64d820900ce03747718fc700d608947668efd0fe63ada000c16900563a340d08f211e72000472d820300e614bc0258f28800300ac746819f1c7e0004792801b1e62112475080610392203c3ee959c80570004792801b1e621124750802b1cb614840e494d3297900ae0008f2500363cc422481690b8617042df82030a5e00ac71f81a51e4201cc79485571092203c0ed407382d2080c7508e0d24c203dc2fd82e1033500ae0b482030a5e3ce40008f2500363cc42248ea10072018470685c50b8616fc02280cd24c20b2407b816b1e5215542a985fb05ca0b8475b8efd042a029a00dc15b02d201cc7a28e8d1d42080c72d813f01d600ac0008f2500c2006c7948ccf08ae12b411b8e3f034a3c840c18437110d006e03085bf038a006a039c0011e4a1704297854f1e723ca421f8557106e223c0258e8d00e616a42bc8f3280e73ca42578f2d00e316c479d404b80023c9421f85c10aae20dc750819f1c7e12dc3624001800216d40398ee302d238340ad8ea100e23a340258e5b003e072a038c0011e5a05a42e1810304d6067c79c80570a5e38fc7949615095601c2025cea100e63b8c025808f036d012e0778ea1006a000479680610b8a170c8f287db0f12012c0d840019d4201cc77180d900023cc40ad816900c238342e285bf01c6396c07d82032cde152c00f92611dfa0b241728219035e31e475b40e381c63ca402580731dc603640008f3102b605a40308035035e1f6c423816f027e3d140fa802b1d1a581c0448e1e81c70004798854f1289000622c800101c600d40198e5b1c3e055c073804e81c711440398ee30436000475080d908b2073c79483ed03e604cc02780e31c7e011403f41f380c2582471f80452c09073e02580d900c2170c2e0878f108e108429a8f38800301cc7718ea1041211440008ecd0446072e1ee8efc800303640308001036f38fc0d283d51e41000602485c50b8207cc3fb87fb0f1e1edc00080bc80e73a840db80731dfa05a40fb82031cb6072c798830d04d608241128e8d039e3ada0e5c1b700e63bf40fb8f33039605a41018e5b00c21f8c3e1959d28da38fc0cf8e8c83ef06dc0398efd08b207dc1058f3083ef03a40ad830d1f8e08241128ecd03ee3ada039c22900e5082e0db84590416396c297820f08a201842b68f32841f21e40e5c8390395082e29780e900c2055c15f804f1f8e3bf410482251d9a3adc0fb8f3103f31cc42288499039506de0db85b483eb17142e1813f01d61e2414041b79d4207d477e8f2d08b6056c06d816900c217142e1821d089e07e475b8225009e3acc0728e3f1c3e011401994e5010e06dc3c480eb027d07e610e8169006e06dc13582031d1a396c0e7c1cf044107de01b85c10b7e05bc0db87f3109d07d60b48159253506c62f98f2882d306c4766821103f2396c01a81f71e4a083c0d88ecd009205a4798830500c217142e081f50ffe) (q (ReplayFast.packedGroup 6 0x63c052838b00021e140898a7707760d3c9868eef0dcd044e5708aa0814b0eac086400183d60eac0f5877f0f0a260408980010de21bd461940018f0a044c4c08001014a0d6c0f5870d0e6e2c941a7839922ee2cf45d682a50d72227428c82de800316fc00083991865044e08980270d0a07441a496c5155a56f430588ed11d60e2c449888b130249f40f781f32e86330465296f309ae33343d08cb283df0d241de82892d8a23c43cb83e50d0a23b4449927d01b62ab41c5860b2b7a07bc18d838b13022c820f7c349077a5b14478879707ca185c4c0860b0d0a19043b08ecf0dda0b7c4c5898f1e2204da0e8c0a503a22b120f5c1130219074608996dd0219044e05280271ee60eec117811305de182c4768b3903de2602089c785004e3dcc59e80a582260e3ca008785014a31bc0e886811cf61a2c5bc9431172e07ac592850f171107ae5cb87290e7a3ba41d887450cea5d0c5d68b6717120fc4b7491a883a350043c280a518de044c1c792e7048a3984386927f11da23a49078c9127d2058c59283392e86195c5b3808b1c962de4ba78ba2837307441284113a8020432052c0a513020eac052898103ea0bbc476811303dd029630581eb03ee197c342873703f2081417788ed11d223c44048893241e1e5c93e84d5021a02c41c7822f06ba02b4052845f0372272a102c3bb2e8632920fcc485021907ae0f581f78512009ca00860b03e60d3c1cc86e703eb0eec08641f397ca008453041ef871624120f5c3c124ad076e97d8768839f182c61441cd95f635d457e41cb804e1e1a0e4c6990531071623184ef27c5062611784670e6e1f641ae92eb11d218da01dc4630b2e13fc37c803b0ea6058c46f88dd10aa219c2498c690a5104de1de83491e9d01ce039800c8213065c0848198813f1a2c6f7407b854e1bd498b407987221bbc39d8621245e5702013c76300222e2c3b18011004e06243c18781021a2e2459983b905e22e32020ce0f07220e7455a403f8722043201ec1732e41009e3c1829b004e0f1c3c08783101a01043b18011171a05cc0b183c7246a3b7c3408725026e027c09e90750dca031c03c8adf170601ec3b78b5d06f200f42cc83d5007d04de02c85b509aa04dc0dbc601170d04de6a18b83176e2e64233841b0b3e3a24a9d4079a0ea1b94a6b4027878e48d476f87810f0601040d581a9266641d409b8199032a49842e682e90a263384013802d00f2338a0d8c33d07160f6404b419b869e30b20c4c1750f020f143c18041035606a4b42836f2e69061604b9707079e0f5489c416f848e163a0b5c3ad052d05a62a5812482af03d459c414f857239fa0a5c1430b7105260938f5482870adc3a184f1063605d4a6681990c821924369413385fa0c0411395e2825703a4a92412786ae0d64027411786b64682081c8dd11d64f0207ecde5006237d207dc34f181503ce6f0911305aa45da077c5970b322d72076c175033103ae2cd85991705039e17c8301056a578a072cc73129d03463378919227e2f6c9d180d117e5038e5fa818f006e2a52068c38b0f0a38a445e86d507760344ada8bf081a31e1445e818f152a0624332822f17da119ca8c40c18906348200ac0151a4902f614996f4814f166c5c140a38e2e141447f88d70ea2187431193a681370ed45498002811f0eeca7d400b829a002a044c719134101ce2638b9680e316540e6401f82ae007a033c3911a1501960c58cb680c31b8c15d405d8cb6270a028c2ab182d012e02e8064808f03dc36140358ce21282015cf151d2100262da80050995000e025908f0006416407681431e7e0004872802b001256a40d787db0fba1f1c3df87a92b2e045427e8701054a0d04a958813042e0b5a004d0e50056012c847800320b203b40a18035008e06bcb0287db089e1f1c8da87a90a5e46fc8de85412ca646c44a291ac800716dc001852f237e012c8478541112246c2001c04b211e43940a2802b035e1f7498787db0f8e16dc0af95eb025e55ac85a8003001206348de85b91f66574422e8915235a1204b998ec72d6615d424095f723621a8c9199733005a1f7c02585610e4e006ca658305041207bc102912c809716e4bb391b902b6012cb34402b81b600ac8da404b8b7216dc872802b237a14bc09e804b02b643947a08151029645ec00f90588057036406980cd00a2453c7d9900109ca00aa025c04b21ca46fc0d787db0f66200c2d48579216a067c0609000809746fc02580610b6e153c8d884b72002067c0cb4061a1ca012c82c814b095a46fc030819f2002033425b91b1276656748d687db0f6646f4b29800901790186025819680a3034c0668fb32d0a4002025c5b724c2055c8df8f410be646c425784b7236a40040d288a312560d5c00f403987ba003201bc245022d00aea438f4104ba09b431d96848037006c5c1859b1bbd006e2ca85991b3900060158f31000239d4033801b1cb60524799401b803600ae038803880373cc400d80371c3d006e033803900363c940008e752c9606347948ea11d1a110c051802a806f029401b8eb700963bf4033806103f1012ea7080fd033100de00d8f250072116401b8213042a3b8c77e80e9057d00de03380011cea018422881f91dfa00dc3f086331d4100de01b801b1e4a00e422c80011cea011c03092d51cf2032415f8ee2806f006c7928039006a) (ReplayFast.packedGroup 6 0x16da07ac00100be2f845f48b1b164e001c0aa92a1127a1b440968bda80bf2c9c003815516360c6405e8bd300be03e4086405f8c022f52003cb27000e017c5e6400780022c9c04980f517d2001c5f08b6317a200045f496e52d162f6cb4d8bdc800f001c07ac001030a2c9c61e80f50e1a12ec5e8859727762f2ca188a5917a506160008b27187a03d40498bcf16c62f440c296e5179106160008b27187a03d42cd96952d162f2a0aacbeb17b203e460d40f381e611fa096caf911ba222c433859b05d630c451183fb2c222ce2094c02702ee0fba055c0010155044e1e18c2a80830004020409b8002026a07ec41b1ab101ce14c807281e300c461b40d7842e3f7a04bc097030a06c41e983dd228903460ad869c81830efc64440bd8d26009c96440ad8d1a02f2055c699039502961448719077a1a14b6288ed112649f422788f10f2e23ac40e88092b7a0e74b3d80191c8219dc1f186c1046208b41a3834501b60c743cd930f0fda02ac0dc408d8ac604da00cc2890cbe1a1439b86772d8a1c641de834711da23ac9dc88091126207435e86c11c825b5493e831d01ae39c40468f0d29b10056a9086cf102620bc16c83df01e20364ad4401389fe141460640018026000494280a5015a000400a8639227e247200ac015002600049648c0f05a20ccc00c40b182be59a2056c3af0025029600988b3061e0d2a00cc013000259a43f4850300321b4496640919a7632bc07c8c5e80a30ecc0b083348027004c00ac0010b71004e048818f014a004c028801500622eca00ac10d002a24641c584eb09e21354052801300a20eec0568b27016203045678cfd0cca1a2c0c440c181822b8c0aa8ada818310940458d4281633484543808b1ac502b6052801509d613c434c8051015a2a1c0588b5d011634fa058d30d01a20302056c0511dce02940098001015a4c340588595272102b61dd8b5d015a5a4c0458bfc815b2434485829115310056052801300a2000400a80fd171e02b409681cc81fb0294000805100260054946838b09ca15dc0e780fd177a044c09441cf802602940008051002a0f5c086812d80a2000433d812d150e182c171411387764c347528c0518662a842338665045e527200acee7022600542ca81d123a500560898015039e2ef4653930d17e90746089857708020c4407e8bbd03ae30ca0e7c015018207440e741d7a61a33920e8c3bb0182182c5938799159d073e3058ca882272d745c780ad02260736662860b1981044e2428a870c162b8a071d18d091e3ec2068cbe50116300a058c00101a2038a056c43d1779004e0008a9d1752004c048c001075605d43ae401380022a7405280130d161a1402880ad021a02446148dd5146e28d414840ad80022e0ca3e8d5919624c346004013800222f40f683bb00a2004c048870d24fe23a490780ad031e02c40e78c24816332440e6409180a2000454e83bb031e2c9c5de8dd70f322bf2009c1ed002602b45d2401380022a741dd870d24fe23a4907805100022e0c986818f184a2a6c4c38985071e08bc33293e928fa0dc4a4e8c01055e0ac40488012815b000454e40a5800222f2028c0012745013614c87b1001900060008033804e2862010c2890d0a23b447888930f2e0d4493e40018002029401040018f0a00040c788fd0f0a00045de8021006601341dd838b031e47cc0288afd015a1b2438a871706e22c1c57892eb286223c46cd8ada815b0eec94088e9241e19d47458b2680a300043c28bbd004200cc026818f071601441dd94fd15c62bc4287836880a300040c791f30f0a00045de8021006601340c78acf0cba0eec1c586850ece542c45b84630d422bf426a96b30b6a5ccc9c5404d87761d5c1c58685045e56fc242812d120a528440288b713a6209c0564033877600843ab838b0f0a00045de8685009a014411780b12b7e1214b4f812d294200cc40289d31a420f8c1ef93710c1a183c0a880d3051901460c78001151901363c28001031e23f2010c18f0f0a00045de8685130210cc0288289004201341dd822f2b7e12141c794a12a1622dc1f183df08ce5d5493e404d8f0a00040c78051021a2ef41448981258205d414c83a529da2c9c0f495bd2c4e2ce2010c05100021e145de80210f4a4b040ba8c85074a075a010c05100021e145de8981004212ec66e8dd7077612143cc835f1a3100863c28001177a0144144818f130210cc0108cdd2dca5a2c13a8cb919a21c5c2d2804c80431214010851480a300040c781131556500455d81d100a22bf4b4584bb15b62bc46f98ae280a300040c78785177a044c5559401157607441c689810776014456784330d0a118c8f9949c83a300040c78785177a044c555940115760eec0288acf13022a1c5938ae30672100431c8ac315fa16543da85a315b6096414c88fd22b1044e0c7878513022a1c2df8001177a1cdcb62871911d623a40898b2715c60ce437e864106362aec15493172da613ecada8afc82271e140008bbd2d8a23ac38c818f13022a1c39b8ae709f656d457e84ff15c501460c7878513022a1c0008bbd0e6e5d0cb728b2715fa2b8c27f805115562304b6240518002063c57196e515fa13fc4c0974300a22c9ca008abb07760e34153850f0d9e2bc438a8b0728622b6c0848163013d00060c7878500022a2c0c78113130200046ba41138762))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae27885bd2eb601aa13fc2e10ed908360bb81aa83071c3438b8b988153491c1fb4097841a033c9cc4087810e09fc054402fa9da1d0c0d280c52562060c1c19451070a1b5c36e8649005e14cc04b42f7ae7e065217ac691018a00ba171c57b12c9092617b810c8483072c00641e383c60e3408641e58e5217d20d9c6670075064e2d18d1a82df27fc053414b807e000a099d5f70e56156422d876e8247048c52980a707ae048e053829d004e064c1e385b714f2158c17184610219029e09180a714a604ca053ca8d0dde029c0a588dd1116235c8fd816f150a1c34a22803f036607945418b6315010796278870d027a1cac0f285b50ac61ccc900833d2a4611f42158a9683671c34a2286ef14fa199c23188af150604f40f28a811cae06a20a5c16f150a00fc1a68a80814f05bc54286ef007e29e405384eb029616d4ae085630c3a04da053ca79014e29fc2788a790dde168cb8293fe814f0ef4053803f2d761de406c870d0dde06cc2cb82f52902241c484821b1e220daa0d9cad325462d720b7d68b09765b943778a7d150629fcb4d8a80829723744458a792e0a0daa099c123152204cc546814b007e0904ba3816f2b82235c8fd81b317062b74b45928f15a505be58188611cda05dcada816f013506ce0998a8d02960904ba382490366166c53e42499cda2a120d9c03f288e235c8fd809b01ee09241dd92a903661ca44bd8a8714fa0bac541424995720d5c55b41b395da06cc565424189762a120a5c70d0dde00fc0a58233027a1cac04d82b51502165c1a693bb11ae47ec0f2833b035a239c6e441e5876e4aa453f94311511052e01f8a8316c622bcba38b5c82672a340918a7902661c4c1a486ef2ece1cca099c6ef007e2334465879323f61d3430e8f1b1521048e01387771c7229e42db8563021a118454640a7807e11da02dc3c7053900fe1af805b073a2a14053839d00b6092452980a7073a016c124839b154a00fc0a583d6814f00fc0ba805b073a029c1bb8a79077a1c64091976114fd048e1bb839d00b629e438c80a711d21e4c091813327762a02091c123007e0ddc8538241073a016c53c8719014e1d24333874716061eb419193bb1582079456a432396ba079456e413395b62b4c37792d682470e7402d837714f21c64053839b152e4eec54c40a7807e0e2c960805b007e1d0c1cd839d014e2c9c07b82b7214e194c1a08bbd15c613ac5b1842f0b6a00145cc40a7807e1d0c1c580a709d60c8c07b82b7214e194c21785b5000a06fc091813286470e7402d839b14ed029e377839d00b629e40e58ea3011a16da02dc36907360de4593870d0dde0c8c1c08377007e079c1af838b014e0e449cf920500b60a8c1db899b179a59d460a439182ea00fa191c03f2d460e041b4803f03ce0e6c59383910e1a0c8c5f6439187360e041b492a316310e061af839b163e0de601f83770ffa0da21bbc03f07164b021b4c03f07164b0401f839b04925a8c52e4249866600fa077ca79077a2a42059c2950165029e07780a7049105e60bc969c86bf00fc1c587a4838b199c37c84ff03890d6657c8c8317050d5e37c968b2dca2accb4d8ab083672be417588dd03662a1a09fc3bd0466090a04bc13f2e2e025a1a8c1a52e81028e2d080a2869b165ca164321864216acb79434b8046061c09f4347848a0d021a2d20d164d0d0634c8340861b0c345c1429d804e0ccc95c9285123a009c8d2829c8683072c171414b8746052a19cd2f3066b072c085433382ea009c2164073839601ca192c70d11ba23ac9df95c086474eec5ae431f8e8256d4b72968b02ee1b5436d85110352034471d813e862b070c08788be85ab0a9418a410b85aa042a18ed3d1014e34620cdc083004a163caa0819509365c5474d40018002066a072c00101c9078e00081e28037000400d431380023632031c00100c50c460008408861f0004624430d800225fa165c00105950c2e000849c836b00040da42f98002184a17bc00126350bc600090ac85db00044a742e980022a4a049c001012509ee000827a85cb000457542e180025d6216fc00115b10b76000948285ab00049c042d380024da2166c00126d90afe0008d50839700040e542bd800225c215dc0011bf50ac60008974855700044d342a18002269214fc001190d0a6e0008c7c853300045d3429780022ee2148c00116510a360008b9a8517000465d428980023022140c0011bed09f60008b0c84ef000469a4275800235ba136c00119dd09860008cd284bb00045f442598002379a12bc00119bd093e0008db4849700046ef424780022e32121c001168108de0008c96846300045e1422d80022df2113c001178d08960008dc4844300046e8421d80022efa10cc0011ae5085e0008d5a842700041da421180023082107c0011859082e0008b6a841300045fc420580022a3a0fcc00115fd07de0008af283e7000455e41ef80022c220f6c0011bb107ae0008bb083d300046b241d7800236fa0e8c00119cd073e0008da6839b00046ca41b9800236720d8c0011afd063e0008c188313000457241558002331a096c0011a8903d6000870880bf0a4c121400780022c9c00381550312017c58d80f501f22f3c5eb92a1127a1b44096871a83132c6c593805f01ea03e4003815500b22f5207ac0f517ce2c9c003815500be016602c8185804e) (ReplayFast.packedGroup 6 0x1720acd65b00b9054eb2b805c828356ec02e413fa67a017209cc8c500b904de356805c822f1aa402e41118d4e0172080c6a500b903fe348805c81df1a3c02e40d98ce60172059c67100b902be336805c814b0a5402e40938d5e0172046c4f100b90226275805c80ab13dc02e404989ea017201ec6b500b900be358805c80431adc02e401989ce32648fb9724801f008400c874302ea00bc1e0803f011a044c1ad800f014e08ec057939f074e00f436b86dd0166065c86790ab018e3fd420e814101fd003e00c802f078202341ad8113004200fc1db817506ca018446e88e311161e5c1ef83e1050e0a140248089001e054c0d780930fb6015485887d30b2e0402024c923124e2c9c58986ef00fe0daa007c02f076e008401f83c1011a044c03088e30f2e0f7c142828707c2237440e83330df602240a981af0fba1f7c3df80a500920364494800e81b3207440a8719286e06ec16a40a592f225f4007408980421bec01783b7007e00641e0808d02260184471879707be0a0c46b91fb11ba222c40a833301122f141b58b4281131bec9548088812700fc03088e30f2e0f7c142828705060f8446e888b103a2054334836d006609ec04980a5009201fc044c089167e1c3413c408981120a941a18b7b073e2edc5d784eb1a1d01260248cbd125902964a182db1251024e4918927164e2c6c3868f1104f10236010803f003200bc1db82b72d460c6c1d180a70456050c334808d04a60a0c229408d807e27fca308b8a80c327fc1a2402f81264bcc00c808d2e2e05d434884eb035206aca3e86ab0b6a00bc03083890ca60cbc265408d80320234a3e8093939a05d49cb408d82ea22944e68019011a06a409c81ab272e13ac17a408d811a00649798175035206ac06280c3012605d43a196c70c86080c1fc4093803213ac229408d806623644e68175055a06a40d585d902b20d2cb6f407389be0c6a02ac113022d0086010820525e60f041218231078a089c38c83b7047600640ba80af06364e7c1d3817d045a0a44151820b0f4a1bd414c85a300aa091a010c07300420a3411889cd06de207c1db822704860d241be82990b420234a1d407385220084146823100e60a6418382272d16236412382e1076e159452b407380e60ccc113407384620ac415e8021051a0a4403982432d92194c1e081750032024c94791d5045a0b4c0d484ed084e07f4098804e81270a441a78021051a0236475888b2de6091a039c5a10dea0d3c3888399077a229c63893ff03b623ac2b3828501b221bc0884021803208cc6968243044e00840ba8291054a04fc1ad823102da0a6403985a3045a50c414b92f1048d01ce19f8737114e467c8578f1705c5008600c8d2d044e08cc121823100a60e8c123872702861bcc169808d0b69006600c92f3066a0084119801925e60ccc02e803f01262a4407780a514f1008600c92f3066601cc010803307ad01ce00c8338804300640ba920500e600640108175114a4814041803f00ba196c342871706da54cc04985a11509024e02e81cb006d00864e68019846a0f041db805d00420e8c049803f0f4a5a8c18d822b063e0064052d67b0df22a02049c0212d460cd2010c23507820edc02e809307160e9c05282b1057a090c10280212a6d029657483408127017411a83c1076e1e9405282430396017434285b70462158c0498136814b00fc189848103ce0c7cb3d86fb0dee029453b431f925a24a453c8b37004258ec6cd92a90ebd0c4e01f865b0d0a0c4c5898b37165e1bec44b92a304f61d7a189d67b2a6e1bec4748b1f162e1e4c723423586660f041db805d044e2d0c01f8175063e2cac18986fb203a0e9c46e8815046a0b5218fc333044e0e8c019814a8627089c5a18a9116561bec1d04019807e00620a4c2b502910bc60138df885871a444e442a9804e3d2a13dc03f2555087601f832482f30e8c0bc40718dfa01c20c5c02705e10186161806081d300fc13d40d38e2e380a02ac59500a9011e267804680cb03a4302405d97120cec0c5821d0df200fc154805d0e9a235c8fd80652d1612ec5cb928f16f1019610e803f00ca2e8c2528b7880cb087437c80d300ca2e5a069c21d007e08cca1881f525562ed2032c21d16c62e8a02ec2a90676062c02e968b00ca139418985b880cb0874333861d0c4a00fc54f9407285a0cdc46b8ca707761d9a02ec21d0cce0aa419d818b00ca12ecb728e6d16be501c02e8119194e1dcc5fa4065843a199c154803f01a60c4c03240d3843a2a7c68b8c7f19f5019610e86690c3a1894154803f0676062c18f80d307820d5c463834d11ca01921abc21d007e000c57d8cdb075a30a49868bbc81a7087401f82a900060cec0c58305239243ac2cb8afb03ce02dc1d68cdb1f6e30a40698707025e36c409e9090863f087401f83bb16f2344457d81e719b50aa619d8bc083170d5c3a0968b02ee12ecb7295b5063e1b5427d86db076e062c00885b7137a16e20c5c21d0df2062c2cd8c5519f629240448ca711f22b320c5c21d007e1be4a1688d723f6062c6a6848918f5062e10e8717251e4a649a48c650552062a1abc21d007e2e8c2cb8357192a31fc5b1834d18ca31ec46b943123f6487c9548c8e86af087401f8ba30b2e2f041a68c7f16c60ef438c88d716f22e5c8fd94311dd90cee1998027250a2472191d7410b69)) (q (ReplayFast.packedGroup 6 0xdc091865b0b2e13fc01f85b70ac61dc4087804b00b6135c01d40ef80da0344006803f13ea235c8fd80f315d2366c5d2406d80921be400781c9001e034407786f900920db41d6814b00da016c9518b8e80db1bdc01f918900da058c178809f0e3d03be37c800d17050346006804901a22ea4077803f01e62ba46ac40ef801a01240688ba908aa03cc32d827b01de0416a188ba081e7003c0fa40ef807e1a1432d88232771035e90d887481a3003c02480d116fe01240558bc5029616dc1a583ad0ac62cac1f9870f0e222eeca188b9c81a300fc0fa8ae9068200fc0fa8ae90d0a02fc5bd968900b6166444b88c90e2a0336a088b98817f003c086405b8092016c5b64049801a0ccc024810c80e70904039405b801e02fc5af8b5d001a0434105803f07762d841a68d1111ae2d6c8fd943100b502fe006820b16ba2d8c5b040498092002a05ec38d007e165400781548173063c2ca82088163003c17440a181120cea04cc70d269d02564ab810c80d3194411e823900d1021e0c19658810b00fc0514083804a159437984fd008623ac4748867253a24e42938ebd03da0fec00080af27ea07640ef85de80871c440078249053216843b44025837a0a62006c4bb001a5a2c0418025008659340bd404381060094006968b0b6a05dc04281a6801b010cb458083004a16d4006820d010b1fa4063405ba5522d92006d5b50db61d0402185b50daa034473680832d1605dc2c786470ca618fc37496e5034a0cac0e0805b001a06643f48654801b084c00682f30335016e0ea810904de0bda021c04302b659a2021d68b010616dc012964d041a06842c786530b1a1ba4aa0808300523c64013802500860cac09881c100b64984179814f10660034037405b832a065c137836680870f241018083004a23e40c0846900850166200859b0921012602c80bd0092016c0db80f909b901265d28231009202141678b7a810b196c199846717161be41ed859709fe237446b886710fa4494013829d030a058c14785630a52043c025c0b70329012602c8049059e1a0c1a3805b004e08c40c293d10ae22dec042804b09ae2da2042c31706263efc08e901e80974f441a0803f029622e41d6835b1f09012605e805880731b346238e5506ad008e1b6874e801708d401381850b7202c401382350f22008c0138235053a06540d185b9033a01241d682790dba0bfc0958303078e4e1416481a10e420b440c28439009600e4005404b829a012c86c906521a609c4815404b835e1f743df908b022a414a024c02706ca08d414e8023032a05cc0d181a10b72012402a818504f21c8411982d1078e0edc09480ef0e7e044c003819d042609140a6819502c610e40408207010e012c8c38415063a173c1818327035e1f7498787ed010a11d47cd8e771fc502160429112810f070c13280a1010b09dc412810c8097053418f80870096035c0424087a1b241947c78fd521a640ac8768eda810b324c082804b0bc22c047bc404b819a06bc3ee930f010e3dfc7c58fab017e3eba011c02706ca08d414e85b900aa09e439082d1030a10e436e8233078e04a4077873f2d0a1e440118095034206440a682fd022602e404c800704e62cec1e580f30096078c7fa917322e2033404241e3800e078c01f838d06de0552025cf8900963f1205cc31d04e50256196819726ea098a011c0950172008c196437796be03ac2ca824e86df03ac1b7437596ba03ac0e7436f8b2a0c321abc10d054e3ae212dc25b04250c9e7c7811d1fa90c7618e82131c290c7612d86d903390c0637786de85df4a540c74277863a096413b8595039d0a3e006809a84830e8c0a140ad81b20d5c05641c9821a2e3c4fd8a80809b0eec019400d801a02ac085400d801a072477796e70cb60edc1a080ab05de2ba4474838b0f2647bca7a8597009907260e48240801b0edc1648129068202ac08586ef08220b3c0e4800d1f320a3c3b1804d0b2e13fc79188dd11ae0614433887d0ac614a44998a1f1496048a016c3ad056a00b4014883303aa5aa418083270a2618a200ec2a70df600fc1dd801c81bb1b3415186c91ca5033e0e180af0bbd025e30388f10f2e23ac44588ed10b21c343048353012e10643c5879b0b220f8c06e80cf0979025e478879711da21642f784b9097e40ec04b83e280bb199c4aa4019803201721b4d47d00b901ce039805c814f029c02e43659c72017217ac2f500b9090634c824082df05bc02e41ff83fe0172035c06b00b9066e0cd805c806b00d402e410b8d32042a056c0ad00b9017e02f805c809b1a640264143828601721afc4df00b90d5e1ba805c86971a641eb4345ac7201720b8c17100b90d0e4a4805c80cb019402e433f885e017219dd69900b90b0e161805c86733a3c02e41d983b2017219bc64f00b90cd674d805c865f327402e432988a60172192c64d00b90c7eb7a805c85270a4c02e43199a1a017218bc6991c790c4e34c8328860f150c02e411f823e0172171ce3500b907f60fe805c85b711ec02e42d59bb60172169c42900b90ac6b08805c855b0c5c02e42a5a442017200bc01700b90a56962805c84f34a8402e42439a1e017211dca3d00b908d618c805c846724f402e422badf601720aec15d00b9079eba3805c83b72abc02e41cb88ca01720ddd0b300b905f6a98805c80df01bc02e416d8c86) (q (ReplayFast.packedGroup 6 0x19c45583530c5616842bc8163003250c402cc1db006e2e4c4a589470cd22e04156805900b5006601b83a3021a08bc3348b9512b6257c09e81b5170e031400c805b02660b0409d8059175504ee01b80f7064a0574179813a803300dc1c580b30031071e08681c5806e1c3405389ff11ae47ec0c988e30f2e48b446e888b11be202442a86ef0cd203dc11783cd0776019c315868111560d4c2d0857902c62dc449f82e712763d1c1698b6f03d2016c0e28b7500b328bc0e3840103c601620f4c037016602340ed84a683c7490424a41df806e077c04480ff075a074433483a3071603dc5d2810d03c627fc1178b9111be20240f281db806e076a0f2cb9f170600dc17582ad00b5078e1d1810d03be50c41d681d1036e381c5d041df875a07441d181d9836e04342018b7283af06dc68d943b077632c20eac1b70d0203cc93f41d1806e029a0e6c1b719ba2bf42018d58839300dcaf684411ebd021e28285a1010d071601b80af03fa08ac0ff95f72e3d00be01b808d016600bc11d80b729ad06fe2bb82dd09fe06c207cc0f903e504c657c88dd10ce237c42a859b038903c6078813082af055c0e841bd81d60dbc07241bb801a06ec02d80eb037a165414c41bd801a06ec02d80eb048d06ee01b801681df03cc0054049809203ba068c04901a1020e024808281f7012407d41b9809209220dbc049175103c602480f08183012406040e580920392018c0490061018e0248062836b01243ad41a580920b2a0cdc04906a9062e0248da8830b01241bd41818092221a0bfc0491a8d05ee0248f7282ef0124166417380922e720a6c0491845052e0248b7e827301245e24131809230ba095c049181504a60248ce8824701245d9411f8092306a081c049199104060248d8081fb01245c740d380920f22056d09b02fe417a054c2c90135026602c8b38810f1664a1c926524750206117820480870c8c0d640018002010c01b81bb08b60224040811f24960ab446a94550485010e000845b006e022407f9620801700dc0058226804b060c0214001ad1600dc04480ff004e158c183805b004a060c000804380862e6412c82370b420ef4a7d40438086003c18681bd05f1010e01b8113069203dc14f829b0b2a4eb475e8b39110200d6057853c804b016c01b800b03165c0c8e9840106860aea000c05b006a0a34379968b006e002c27e8087004a010c00088ed11d603dc9978867056207b42008c1f062a14aa043d68b006e002c2ca8082806b060cb458b9904b200b62d080f329f5009e19e8161006e00b40138575001a116c04c8087006a0c1c02d970306ee03ac2ca802504b100d60438161005a15d422d80370102499c07b82b12bc600340df85b1004e0cf42b18035031603440c180a90de61ccc46591fb05c21d92054cb990502096413a82550d16016c53896fd03ca0c2a01ac09902c200b42ba845b006e00343f485b10069021e04c8161005a15d422d80370102499c07b82b12bc600340df87e90b620cf42b180fd0152021c01ac0eb00b60dfc01a80b726060cd2043c027031603440e7812d1206516c04340a9860e1a5402d8375003617fc188409982c200b42ba845b006e020493380f70562578c00681bf0b62009c19e856301320c1c19f869500b6117c0548b83015a062c0dc8e95036102b607e8b8306b2048c46e80d30f5a222c399911481530c1c02d84cd063203dc158800d004e0cf4054830115f2237c46e885510ce02b49f181c502c651d413440ad95f223744458ba912062e641848dd681530c1c02d800d004e062c05482590106093a054c183060e016c34a84ad01ee0ac405485a1044a075c2ff8b98815347848f491d121fe4a541f480db0bce3daa04cc161005a15d422d80370102499c07b82b1001a16c4013833d0ac602b419a803500b602a404c818b01a2474420081ed03d2171c1404099801a02a402d802706022be404c88d723a22afc8fd840119ea2ea49478dac8153016c0138b8301fa040c01f80a90f5a4a8c69d40a99706351c05440ad82c200b42ba845b006e020493380f70562578c00681bf004e04040f280ad170603f408181230f5a445417885ff1b3d048e6bb8b990bfe35e2081c18b025a4b440d840fd85be0c040e640ad82c215d422d80370102499c07b82b1015a1bcc16f8301050102b60b0802d037e020401b95e3020207940068027067a158c04c91e1015a2ea40c18103173203f46ee41039206232c44591fb0206346c10b4099804e13cc0688011007e0264a2340ad82c200b42ba845b006e020493380f70562003419e8563015a016c55f82550316075c0128280815b05842ba87e928d60dfa035c63d0c8a00ba016c03702c202043f49669037e15d4010845b1b1201ac1b080f700b600341588f052cca048c98180f705620c14164835f048a0364056802f0c8a00b409c812900360c4489785d51c8904a689091371a5615aa091ca6b0041047606c809a822b2c9c1c6826c8157123402d406d875a1d1201bc0ab009201b401b80bf044e0a449868230815702ac08c803703d6182c118410b801a085a055c0ab006e042a07cca7901f209f2084c62b0c6a0a9c1c683bb1a660dc2077c2ed036a119c18740d1857e0864110859f175101b6123803781de01245c7800d009203bc5d4803f00da27d446b887d01a200442cb893302c6) (ReplayFast.packedGroup 6 0xdc01c82c902260d6c25680290032194c050819f02ea06048be908121a2113c0a280db1bd9006601c82c902260d6c007802b0032016c0c08516805700dc164835b022600a4007819100565a240b682e91e0100ae01b8029031a064407f803905920d6c02b847904ce06040154057806e03fc0ac8153290d00a6007803701fe00e403f86530652132c050809d035216d40ad8ceb00ae00a402f407f806e0034164811306b606048c08f0702da06f402d4039806e01fc04486e505920d6c089807f00720644007800d012606840c0918522de025e01f80148127003c06981ac807300dc006807f011a016c164811306b600e48d08175037900e601b808d00b6003400a86670df6024c03f82c902260d6c0ba803f0e9a00e44718d871e9a1e5c2cc80c107bd00e601b800d002a1bec03f8163059202340ba803900b6199c2d8817702260d6c3a688dd102a0b6416b810f038606740c2818121a2460c8bf8ebf1e0614c422895b680ff01fc040c00f01a501fe164803701124e5a03ccc4b16e501ce282858080d3165c07e4067806e079a030c6fb05921eb4031800280b316640db40538016055c140404f84020e341074049806e01ca022c57f2135010e00a800500c2235c8fd803d03262c6400a800500c2235c8fd803d0083005400280f300ce4aa458e9431164500f60028b1e802b003c08680050522002c1dd838d054e08c438686f5049a4c341a78014803f002c5cc810704c1005e2ff81ec800b005c14c8037002e002c1648177000a06ec00f803d004e1204046804300820394187804909fe03e4023810d006e002c6cd88f10f2e23a490788ed10b220242d1868b268a059c0b2822f071e1b1c1b1823705560a841ae82af0cca025c59c81a504860a0c52383e30b2201a2020c043007a007c00281bb002e002c022804f09fe04b40aa8041013d01160298017000a007c01e80270af215f40b181bb045a02fc0b3816500b20112034c3dd02a2136c0d782510fba08548194059806e02340928f471f59014e01b8043002e001400f803d004e02cc0468473090206ec00584fb009e058c2be857905c208b43b588ed11d623a442c8867241e02fc040816702ca01140da8f470b6a02ec06381950332128c2b184bd097e0324087838b07f61104271837110ba1b04408852b0b39011601b800b05c21dac476885911d6014c02284bf05ca08c412383450519014e01b886f03ee062413e834512a6106c0f74045806e011400582e10ed623a490788eb060a0e3c1b186c7055e08c412382bd051a025c1a28296809f002c11680478b46119c6d94043802e0014013881f006e0e8c15b80b3011a11cc0dd831b02f208fc0f082fb065100f601b808901fe001400b802700320ab401b80b301ee586401b8b3b0079009e02d8595048d007e00b80ee800b009c00b89cd0372007c002800b238e00262d1822c800b00dc929852f01ee12b407f80891e92471487380430b6a036c17a82b9001200142368331238647041f481c8804f0edc00f852f002e002c01382e1009e034c0238305027a168c23380cb21fe426442c8591025d013e01b83a302ea05e40a180ed2d0a014c19685b4808f005c1164027806e03fc04494310b6a0d442b88573004e05d40d180d30e56011a013c1a7004e030c06283a3009e034c3958149024e087c0fd88bf02420b12013c037032e066409080df05ea074c0a7822304520ae419481c0803f005c00581bf030648941168247006e022400085b4803300dc0e54017806e03dc00f81b7004e207c22a803f002e074433493c711be235c40491fb174a1c340ec81d5011203cc086827b045e2e84a1881db03ca2e4200bc01f08aa2e0c0138019036e04645d28037002e221402d8037007e06ec3a7870d11ba219c15a888b0642237c42a932f01b22e440798b9f00d24ee43159386804f007c5c1800f0e09007e019803700320164053801700b604c401b803f037631fc00b805b0876237c42a8079014600dc02d82c91e6e46cc87080db0236415c06b91b700fe138442887e5035e05440a29177211a009c0b4801e80ff111c22091ab2bee46ba03cc0371c62135404480930b62234c8a5813121c246dc06a821b13c201fa02cc00f0032043408b803707760e5c47488cd1062381c35f8403045e016401f82450cd21bbc386816f00f20d4ca1d88dd11ae0a8c433922d04a622ac14382850af20264044943112be2e1c4ad80dd0ad23c4498390de813300dc1dd839711d250ec122816f11ae48b4455857911ba219c46f88550d7e1c3403c817b0dde23341e6862b080600fc33480f7038a317421a80992e0a037202cc10d007e09141dd8403072e23a40338b9900b207140484059806e060c1dd839711d21da41228067173205bc46b922d115615e446f880910aa00fc46688310dde0d4c1e686810c56100c117866901ee022402c4019806600dc0ef83a3075a029c00c810d022f0eec2018e07072e23a4a1480678b424a6200cc037075a029c0ef83a313fe235c8fd81930032019c2ad4099806e1354046811700b64a9404c4067806e27fc46b91fb245a237444586ef011216d42b1836b021a0e1c03394310b422cd200cc0370e1a077c1d680a713fe235c8fd819311c61e5c91688dd1116237c40488550dde19a41d1838b01ee071c07f8089021a03cc11783cd1c0e)))) (q (q (ReplayFast.packedGroup 6 0x1684047401d8026003400a802e8027003400980190e8a006c1828037075a00140af815b00ee01f411d805b01d600740b580208027002401b803f003615cc2b18b2706da004c15481b7029a03c408f8711069a237446b888b10fa1ccc913814101f5004e01b8009164e007c02d8013014e010c01740138012007c02d801b164e057c2b996890096058c0798b1f0026011c5fe80b517fd007e0048b27007e480c46b91fb003e00a40208b1e803f0064182801b02b6057c07585b9003b00242d8804520bd006e01b8009003a2c9c00d803f003e16ec14a808900b6003490188d723f600a40048037003a2c9c00d803f003e0a5402d920311be215400685bb011213541b68019036e04ac8ca9643029a0fec09a80f11ae20ac2015c0090b461a2c20b8be28053002458f81931631007e004801d164e006c01f801f00b6480c46b91fb001a0aa40798b1f2552064c0438b23163250c458e401f806e02342da401b8036003400a401b801200dc00e8b2700161c342dd82950112016c0068289041e168c34582ee8033006c00c801d801a00142db401b8012006a00cc0090032006e0078006803300640068004803300641d6838b02be05843e580f702b615cc2dc80370ac61354046808900b600340de801d003e199c3aa81b3003623742c581cd004b00dc01a401f804a002a00ec00900b606f40728b830316021c056401b806e0234773805b00360c340db8bf70991006e01b808d00b61354038803b00a500660af816100fa09cc4e282fd01ce1b8c15c819d032e099c014825e801300241648201012e0b2400480b100120b24100801d001e007c02780bd00b5002601b80190592006c0068009011a4f2405b801f066a11bc2518015014a1bec01585b506fe0fd414982650ae6056cb35818300a20edca7b80370036002404693c9066a029400e85b5016e0dfc149815b05920064251846f07ea0994b358051076e158c015800d003e0054b44800f289e295c019402b803a003400d8009003e005403481b68013003400e805b00120164005400980b6003400e800f059200e415380090b32199c0a388d700562e943869520801300340188009053100c60068015003a00c413b4009806e006c06c800d002a04fc0044039806e003400d800f01b200e400a826d04ae04fc01885a3051500e600e805b001a03aa019ccdd0b2e331200fc0b7003d00c601b870d0036036409f800f037209fc47588e9241e043400e800f03721c3439b82a70d9601ec1b9857b001a0a62015c1b90b3200e200fc037011a535c0be401b8592007c04d800d003500a601b8028803700dc164802b003a5c5c96e801f0036191c19b849b00ea05f402d8277069e038a00dc0370056006400f801b06be5b2200dc03705920074b8b92dd0e8600640468055022204dc032805b04ee486436981fd069e038c00d912914420aca015c037003e006416a96c8803f003400f82c9001e084a00fc019258200dc00a801f014e007400a8597241a235c916802b020601343ec402ba41a235c9168c91017d007e00a81d1241a235c91680390065007601b801d003e003c015805700161bec00681b70592018c0f3805b00ba237440a8019006204f409981390246033cba84057806e00340db82c9003200c40f3813d026604a404d80af0bbe0ac417181dd1b9e1d2c64d8d708057007c0b98037003e0b24007806300161bec00681b7003a079c02d91bb005603fc044802100d60cdc12d80608057052c00fc037003a006400f96c9030e0f040ba836906be59340d5401f806e00740068057003e0a6402f86fb0072079c02d80238cce2dcc34589511749007e011801d0056007c11681b90b92091a00fc037003203fc0448339028204fc0b882a5004201ac1af856301ea1a8c06c84791c9e007c160854903e100ae00e805700be31fc01580be80bf00dc164811d027d015e01b801905920e2c96082e901b204fc01f800d059200641c592c1009e03a41c681150b8e0552011c037003a003400c82c90e2e008c1c592c105d2036409f804f0a0a015c0dc922501d1015e00682c900320e2c9608ef5009f00fc0278256804700dc00e800d0592003c02b80390136036409f82990046235c8fd807880af00dc2d0800f003a015c06c813f01464b44170828b02124e9a02bc00f0152007600e80f3003a003c026401d817e00dc006801505920074058802311ae48b43ec80a68067003400a81d10fb202fa00ec00d006606dc0068015017e00745d2403981e606da019c00f006600e4026c011009a040a01cc0f3006700dc007800d002a1bec01980ff01125a240a9805b0506199c9598039255a235c3d691fb019a1c3493f80bf0c5a2b5a019c037001e003400a82c9006602349e48335050600e401f802318fe238c3cb92e316f500e6006801505922b24031944711c61e5c9714033801a005402d8033254602fc0068015005700745bd4029811a04dc08886d28033020401c82c902260d6c00c802b00ae06ac0ba81812302460c8be8ff70052328c0c88aa280af00641649397005600640ba803700720b24089835b2d0a0604197918122fa02ac7d4402b803200e4164802b01c249cc1648019272d00ae0d5803702260d6c0ba81ad0b6a16e41358ccf02b615c416382930336084c45d802982260d6c8c1917d1fee45bc25a80e88033) (q (ReplayFast.packedGroup 4 0x7601b8af911ae47ec46e803f036e03dc0028003075a073405381d7003a352417580251aa500762d2808b19950066004803700222e0c0db8015041e019c024805b04ae00640dd836903f2022c0854019806e09641278083036d0046008801500ce016c00580010306006407794fb0026034200cc00900220054033805b037e002c0c781b1039e01242d08155077650ec474929d004e48ea008c019003a00440008500803b007402d92a30032165c042803f069a235c8fd80011732003c00f800300420eb400981c70121004e01b80128043002458e401f801200140208bfe803b002401b80190b2e00fc033800500222c9c0428d1100862ffcb4480a68033002401b80010032016c0468067000a2c9c08f8c0d00861684053800f016e2f7c2518c451822102c00dc29305b500660048037007e00040758019010a4a8c6068d3b000a004a00cc009006e03aca1c88d710fa118c08f8101000a01cc0bf801381120ce416185748003004c123801b02be058400f87cb0032007402d800d0026002c2b980010042085c12b808b03f10086006801b0ae6004c00080d1003a016c005818301de53ea00fc009003a016c009800d003615cc00581830422063c016820e8033002400e805b001a006c2b980130016060c00c800f00da08440c7820f04ba) (ReplayFast.packedGroup 3 0x1c000800300b602340f385b5000a15c45938043014e02dc00d400381d6004c00186f90dde115494f8d428007004c01f866701d61d4446b8007002231fc00b80050092000c04a83ad16f6071c598401780122c62009c0f30012001ca18803f0cce03ac3a888d723f64aa45918037011200142dc4011807e199c3a888d723f603cc9548105007e008a007c259002e092a003c037001200445c181b70032004c02d8067000a2c9c60e80430aca029c0079689000e30042d2821d10de0d142078c2680270024008801908aa2e0c00080eb001e007401e8012803b002457c88d723f6199c0db8183003a2c9c600802b03ad))) (q (ReplayFast.packedGroup 2 0xc3409e81fd02660ac40074011806e000c00a80050112004400581e7004e171c1164011806e000c005801501e6001404481e704b209d401385c8800b000c00a85b8800700fc00181b7000a0044009803703ce016c33384d50b6e158c01d4013800600142dc4011800603f2002c009000a0aa2001c009006e) (q (ReplayFast.packedGroup 1 0x2c9c0c7820f0172171c1444001806e001400180150112079c0058001170604b401385a323e1000601b80070006005402480f7000a000403781e70022) (ReplayFast.packedGroup 0 0xd001200dc001800b002a079c00280890002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35107 : (runProg 6 (evenMask 217) (s35107,get4 s35107 0) p35107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h52 h64 h78 h79 h87 h96 h106 h110 h111 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u112 (R u79 (R u78 Z788 78) 79) 112)
  have u48 := (R u112 Z2454 112)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35107 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R Z7000 u64 64),(R u1 Z4 1)⟩,⟨(R Z964 u87 87),(R Z4567 u106 106),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1729,Z5365,Z1729,Z1729⟩,⟨(R u52 Z2671 52),(R Z5866 u124 124),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u68 Z173 68),Z3737,Z7239,(R u68 Z173 68)⟩,⟨Z1128,(R (R (R Z5063 u23 23) u87 87) u106 106),Z1128,Z1128⟩,⟨Z1924,Z5483,Z1924,Z1924⟩,⟨Z2806,(R Z6218 u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z422 65),Z4128,(R (R (R Z7485 u64 64) u80 80) u110 110),(R u65 Z422 65)⟩,⟨Z1339,Z5171,Z1339,Z1339⟩,⟨(R u57 Z2091 57),(R Z5666 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2956 57),Z6496,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4275 u106 106),(R Z7701 u110 110),(R u78 Z635 78)⟩,⟨Z1495,(R (R (R Z5268 u23 23) u87 87) u106 106),Z1495,Z1495⟩,⟨Z2316,(R Z5760 u106 106),Z2316,Z2316⟩,⟨(R u112 Z3293 112),Z6740,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3589,(R (R Z7035 u64 64) u111 111),(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),Z4600,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1789,Z5388,Z1789,Z1789⟩,⟨(R u53 Z2723 53),Z5990,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3783,Z7332,(R u65 Z219 65)⟩,⟨(R Z1234 u96 96),Z5084,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z1971 u110 110),Z5523,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2883 u64 64),(R Z6309 u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z472 78),Z4188,(R (R Z7563 u64 64) u110 110),(R u78 Z472 78)⟩,⟨Z1372,(R (R Z5202 u23 23) u87 87),Z1372,Z1372⟩,⟨Z2151,(R Z5695 u124 124),Z2151,Z2151⟩,⟨(R u121 Z3036 121),Z6533,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z743 79),Z4338,(R (R Z7729 u64 64) u110 110),(R u79 Z743 79)⟩,⟨Z1531,(R (R Z5287 u23 23) u87 87),Z1531,Z1531⟩,⟨Z2413,(R (R Z5783 u106 106) u124 124),Z2413,Z2413⟩,⟨Z3355,Z6821,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3637,(R Z7114 u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),Z4645,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1825 4),Z5417,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2741 117),Z6070,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3835,(R Z7423 u80 80),(R (R Z306 u15 15) u23 23)⟩,⟨(R u121 Z1277 121),Z5127,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2007,(R Z5545 u106 106),Z2007,Z2007⟩,⟨(R u57 Z2918 57),Z6378,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z546,(R (R Z4212 u23 23) u87 87),(R Z7640 u111 111),Z546⟩,⟨Z1396,(R (R Z5220 u23 23) u87 87),Z1396,Z1396⟩,⟨Z2207,(R Z5713 u106 106),Z2207,Z2207⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6568 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z859,(R Z4476 u106 106),(R Z7772 u110 110),Z859⟩,⟨(R u79 Z1591 79),(R (R Z5309 u23 23) u87 87),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5807,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3417,Z6889,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3692,(R (R Z7171 u64 64) u111 111),(R u4 Z155 4)⟩,⟨Z1108,Z4708,Z1108,Z1108⟩,⟨(R u53 Z1874 53),Z5456,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2758 53),Z6142,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3878,(R (R Z7449 u80 80) u110 110),(R u68 Z366 68)⟩,⟨Z1317,(R Z5153 u106 106),Z1317,Z1317⟩,⟨(R Z2055 u48 48),Z5565,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2940 121),Z6450,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4236 u23 23) u87 87),(R Z7674 u110 110),(R u68 Z592 68)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5250 u23 23) u87 87),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R Z2241 u111 111),Z5739,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3209 u110 110),Z6654,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z908,(R Z4515 u106 106),(R (R Z7827 u110 110) u111 111),Z908⟩,⟨(R (R u32 Z1629 32) u64 64),Z5331,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R Z2610 u116 116),Z5831,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3472,(R Z6958 u64 64),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3531,Z7016,(R u1 Z12 1)⟩,⟨Z970,(R Z4575 u106 106),Z970,Z970⟩,⟨Z1744,Z5371,Z1744,Z1744⟩,⟨(R u52 Z2675 52),Z5871,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u1 Z180 1),Z3743,(R Z7245 u111 111),(R u1 Z180 1)⟩,⟨(R u32 Z1197 32),(R (R Z5068 u23 23) u87 87),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1937,Z5487,Z1937,Z1937⟩,⟨(R u53 Z2817 53),Z6242,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4147,Z7504,(R u65 Z430 65)⟩,⟨Z1346,Z5185,Z1346,Z1346⟩,⟨(R u121 Z2121 121),(R Z5671 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2998 u106 106) u124 124),Z6502,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z640 79),Z4284,(R Z7708 u110 110),(R u79 Z640 79)⟩,⟨Z1499,(R (R (R Z5273 u23 23) u87 87) u106 106),Z1499,Z1499⟩,⟨Z2321,(R (R Z5765 u106 106) u124 124),Z2321,Z2321⟩,⟨Z3317,Z6750,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,(R Z7070 u80 80),(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),(R Z4609 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1799,Z5393,Z1799,Z1799⟩,⟨(R u53 Z2727 53),Z6006,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3799,(R Z7342 u64 64),(R Z249 u14 14)⟩,⟨(R u57 Z1248 57),Z5094,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z1975 u110 110),(R Z5529 u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2899,(R Z6326 u80 80),Z2899,Z2899⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4193 u23 23) u87 87),(R Z7587 u64 64),(R Z514 u15 15)⟩,⟨Z1381,(R (R Z5206 u23 23) u87 87),Z1381,Z1381⟩,⟨Z2159,(R Z5699 u124 124),Z2159,Z2159⟩,⟨(R u121 Z3040 121),Z6541,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R (R u79 Z754 79) u80 80) u111 111),Z4364,Z7743,(R (R (R u79 Z754 79) u80 80) u111 111)⟩,⟨Z1535,(R (R Z5291 u23 23) u87 87),Z1535,Z1535⟩,⟨(R (R Z2423 u15 15) u48 48),(R (R Z5787 u106 106) u124 124),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3373,Z6830,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3644,Z7119,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1087,Z4676,Z1087,Z1087⟩,⟨(R u4 Z1833 4),Z5429,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),(R Z6086 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z334,Z3854,(R (R Z7430 u80 80) u110 110),Z334⟩,⟨Z1288,Z5132,Z1288,Z1288⟩,⟨Z2022,(R Z5550 u106 106),Z2022,Z2022⟩,⟨(R u57 Z2922 57),Z6402,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4218 u23 23) u87 87),Z7646,(R u4 Z555 4)⟩,⟨(R u32 Z1401 32),(R (R (R Z5225 u23 23) u87 87) u106 106),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2217,Z5717,Z2217,Z2217⟩,⟨Z3178,(R Z6588 u110 110),Z3178,Z3178⟩⟩,⟨⟨Z879,Z4490,(R (R Z7793 u64 64) u110 110),Z879⟩,⟨(R (R Z1601 u87 87) u96 96),Z5315,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5812,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3424,Z6910,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3712,(R Z7196 u80 80),(R u68 Z160 68)⟩,⟨Z1116,(R Z4724 u124 124),Z1116,Z1116⟩,⟨(R u53 Z1888 53),Z5462,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2762 53),(R Z6166 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3882,(R (R Z7458 u80 80) u111 111),(R u68 Z379 68)⟩,⟨Z1326,Z5157,Z1326,Z1326⟩,⟨Z2060,Z5576,Z2060,Z2060⟩,⟨(R u121 Z2944 121),Z6458,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4240 u23 23) u87 87),(R Z7681 u64 64),(R (R Z620 u14 14) u15 15)⟩,⟨Z1455,(R (R (R Z5255 u23 23) u87 87) u124 124),Z1455,Z1455⟩,⟨Z2256,Z5746,Z2256,Z2256⟩,⟨(R Z3234 u64 64),(R Z6678 u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z915,Z4536,(R (R Z7837 u110 110) u111 111),Z915⟩,⟨(R u1 Z1663 1),Z5338,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2621 52),(R Z5836 u124 124),(R u52 Z2621 52),(R u52 Z2621 52)⟩,⟨Z3481,(R Z6968 u111 111),Z3481,Z3481⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3560,(R Z7021 u64 64),(R u1 Z17 1)⟩,⟨(R u52 (R u4 Z980 4) 52),(R Z4584 u106 106),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R Z1762 u106 106),(R Z5376 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u52 Z2680 52),Z5958,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u1 Z193 1),Z3754,(R Z7264 u64 64),(R u1 Z193 1)⟩,⟨(R Z1205 u23 23),(R (R Z5072 u23 23) u87 87),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z1945,Z5501,Z1945,Z1945⟩,⟨(R u117 Z2835 117),Z6266,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z450,Z4156,Z7514,Z450⟩,⟨Z1358,Z5192,Z1358,Z1358⟩,⟨(R u121 Z2128 121),Z5678,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3002 57),(R Z6517 u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4294,Z7713,(R u78 Z686 78)⟩,⟨(R u32 Z1504 32),(R (R Z5277 u23 23) u87 87),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2346 u110 110),(R Z5775 u106 106),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3325,(R Z6784 u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3615,Z7083,Z35⟩,⟨(R u53 Z1033 53),Z4626,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1808,Z5403,Z1808,Z1808⟩,⟨(R u53 Z2732 53),Z6034,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3806,(R Z7352 u64 64),(R u78 Z263 78)⟩,⟨(R u57 Z1254 57),Z5103,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1984,Z5534,Z1984,Z1984⟩,⟨(R Z2906 u116 116),(R (R Z6346 u64 64) u80 80),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z4198 u23 23) u87 87),Z7612,(R u79 Z525 79)⟩,⟨Z1388,(R (R Z5211 u23 23) u87 87),Z1388,Z1388⟩,⟨Z2190,Z5703,Z2190,Z2190⟩,⟨(R u52 Z3072 52),Z6549,(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨(R u1 Z814 1),Z4388,(R Z7753 u64 64),(R u1 Z814 1)⟩,⟨(R u78 Z1545 78),(R (R Z5301 u23 23) u87 87),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u112 Z2497 112),Z5792,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3380,(R Z6838 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3651,(R Z7124 u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1097,Z4688,Z1097,Z1097⟩,⟨(R u52 (R u4 Z1838 4) 52),Z5446,(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u117 Z2750 117),(R Z6110 u80 80),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3861,(R Z7435 u80 80),(R u4 Z341 4)⟩,⟨Z1300,Z5137,Z1300,Z1300⟩,⟨(R Z2028 u111 111),(R Z5556 u124 124),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2930 121),Z6418,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4222 u23 23) u87 87),(R Z7656 u110 110),(R u4 Z563 4)⟩,⟨(R u32 Z1412 32),(R (R Z5230 u23 23) u87 87),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2225,Z5723,Z2225,Z2225⟩,⟨(R Z3182 u64 64),(R Z6614 u110 110),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z888,Z4500,(R (R Z7812 u110 110) u111 111),Z888⟩,⟨(R u32 Z1611 32),Z5319,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u52 Z2572 52),Z5816,(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3430,(R Z6931 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3725,Z7209,(R u68 Z164 68)⟩,⟨Z1120,Z4730,Z1120,Z1120⟩,⟨(R u117 Z1905 117),(R (R Z5470 u106 106) u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2782 117),Z6186,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3886,(R (R Z7464 u80 80) u110 110),(R u1 Z396 1)⟩,⟨Z1330,(R Z5162 u124 124),Z1330,Z1330⟩,⟨(R u112 Z2070 112),(R Z5585 u124 124),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2948 57),Z6474,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R (R Z4245 u23 23) u87 87),Z7689,(R u79 (R u78 Z626 78) 79)⟩,⟨Z1469,(R (R Z5259 u23 23) u87 87),Z1469,Z1469⟩,⟨(R u112 Z2273 112),(R Z5751 u124 124),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3244,(R (R Z6698 u64 64) u110 110),Z3244,Z3244⟩⟩,⟨⟨(R Z938 u23 23),Z4548,(R (R (R Z7850 u64 64) u110 110) u111 111),(R Z938 u23 23)⟩,⟨(R u65 Z1694 65),Z5355,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,Z5856,Z2658,Z2658⟩,⟨Z3493,(R Z6979 u111 111),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R Z7028 u111 111),(R u65 Z22 65)⟩,⟨(R u4 Z987 4),Z4590,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1777,(R Z5380 u106 106),Z1777,Z1777⟩,⟨(R u52 Z2689 52),Z5974,(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨(R u65 Z208 65),Z3775,(R (R Z7287 u110 110) u111 111),(R u65 Z208 65)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5078 u106 106),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z1951,(R Z5507 u124 124),Z1951,Z1951⟩,⟨Z2859,(R Z6298 u80 80),Z2859,Z2859⟩⟩,⟨⟨Z464,Z4181,Z7522,Z464⟩,⟨Z1364,(R (R Z5197 u23 23) u87 87),Z1364,Z1364⟩,⟨Z2141,(R Z5684 u124 124),Z2141,Z2141⟩,⟨(R u57 Z3012 57),(R Z6522 u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z4305,(R Z7722 u64 64),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R u32 Z1511 32),(R (R (R Z5282 u23 23) u87 87) u124 124),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2356,(R Z5779 u106 106),Z2356,Z2356⟩,⟨Z3341,Z6794,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3621,Z7107,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1056 117),Z4636,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1816,Z5411,Z1816,Z1816⟩,⟨(R u117 Z2737 117),Z6050,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z277,Z3827,(R Z7401 u80 80),Z277⟩,⟨(R u121 Z1270 121),Z5107,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1998,(R Z5539 u124 124),Z1998,Z1998⟩,⟨(R Z2911 u116 116),Z6362,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4208 u23 23) u87 87),Z7633,(R u79 Z532 79)⟩,⟨Z1392,(R (R Z5216 u23 23) u87 87),Z1392,Z1392⟩,⟨Z2196,Z5707,Z2196,Z2196⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6557 u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4418,(R Z7762 u64 64),(R u65 Z840 65)⟩,⟨(R u32 Z1554 32),(R (R Z5305 u23 23) u87 87),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u112 (R (R (R Z2504 u80 80) u110 110) u111 111) 112),Z5802,(R u112 (R (R (R Z2504 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2504 u80 80) u110 110) u111 111) 112)⟩,⟨Z3386,Z6857,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3684,(R Z7136 u64 64),(R u4 Z147 4)⟩,⟨Z1102,(R Z4700 u124 124),Z1102,Z1102⟩,⟨(R u68 Z1857 68),Z5452,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2754 53),Z6126,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3874,(R (R Z7441 u80 80) u111 111),(R u4 Z351 4)⟩,⟨Z1311,Z5144,Z1311,Z1311⟩,⟨Z2034,Z5561,Z2034,Z2034⟩,⟨(R u121 Z2936 121),(R Z6434 u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4232 u23 23) u87 87),(R Z7663 u110 110),(R u68 Z580 68)⟩,⟨Z1423,(R (R Z5234 u23 23) u87 87),Z1423,Z1423⟩,⟨(R Z2237 u111 111),(R Z5729 u124 124),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3205 u110 110),Z6634,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z899,Z4509,(R Z7819 u110 110),Z899⟩,⟨(R u32 Z1618 32),Z5326,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2606,Z5826,Z2606,Z2606⟩,⟨Z3446,(R Z6940 u80 80),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3730,Z7227,(R u68 Z169 68)⟩,⟨Z1124,(R (R Z5058 u23 23) u87 87),Z1124,Z1124⟩,⟨(R u117 Z1913 117),Z5476,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2786 117),Z6202,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4121 u23 23) u87 87),(R (R Z7475 u80 80) u110 110),(R u1 Z405 1)⟩,⟨Z1335,Z5167,Z1335,Z1335⟩,⟨Z2079,Z5658,Z2079,Z2079⟩,⟨(R u57 Z2952 57),(R Z6491 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4249 u23 23) u87 87),(R Z7694 u111 111),(R u78 Z631 78)⟩,⟨Z1473,(R (R Z5264 u23 23) u87 87),Z1473,Z1473⟩,⟨Z2299,(R Z5756 u106 106),Z2299,Z2299⟩,⟨(R Z3260 u111 111),Z6720,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z943 u23 23),(R Z4556 u106 106),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1706,Z5361,Z1706,Z1706⟩,⟨(R Z2663 u116 116),(R Z5861 u124 124),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3500,Z6985,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R Z7008 u64 64),(R u1 Z5 1)⟩,⟨(R Z966 u87 87),(R Z4568 u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1734,Z5367,Z1734,Z1734⟩,⟨(R u52 Z2672 52),(R Z5867 u124 124),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u68 Z174 68),Z3738,Z7242,(R u68 Z174 68)⟩,⟨Z1182,(R (R Z5064 u23 23) u87 87),Z1182,Z1182⟩,⟨Z1926,Z5484,Z1926,Z1926⟩,⟨(R u53 Z2807 53),(R Z6222 u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4142,(R (R (R Z7487 u64 64) u80 80) u111 111),(R u65 Z424 65)⟩,⟨Z1340,Z5179,Z1340,Z1340⟩,⟨(R u57 Z2093 57),(R Z5667 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2977 121),Z6497,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z637 79),Z4280,(R Z7702 u111 111),(R u79 Z637 79)⟩,⟨Z1496,(R (R (R Z5269 u23 23) u87 87) u106 106),Z1496,Z1496⟩,⟨Z2318,(R Z5762 u106 106),Z2318,Z2318⟩,⟨(R u112 Z3298 112),Z6742,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,(R Z7038 u80 80),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),Z4603,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1790,Z5389,Z1790,Z1790⟩,⟨(R u53 Z2724 53),Z5994,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z225,Z3787,Z7333,Z225⟩,⟨Z1235,Z5086,Z1235,Z1235⟩,⟨(R Z1972 u110 110),Z5524,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2893,(R Z6310 u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4189 u23 23) u87 87),Z7567,(R u78 Z478 78)⟩,⟨Z1373,(R (R Z5203 u23 23) u87 87),Z1373,Z1373⟩,⟨Z2153,Z5696,Z2153,Z2153⟩,⟨(R u121 Z3037 121),Z6534,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z745 79),Z4340,(R (R Z7731 u64 64) u111 111),(R u79 Z745 79)⟩,⟨(R u78 Z1532 78),(R (R Z5288 u23 23) u87 87),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2415,(R Z5784 u106 106),Z2415,Z2415⟩,⟨Z3357,Z6823,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3639,(R Z7115 u111 111),Z88⟩,⟨(R Z1070 u87 87),Z4647,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u4 Z1827 4),Z5420,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),Z6074,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u79 Z316 79),Z3837,(R Z7424 u80 80),(R u79 Z316 79)⟩,⟨(R u121 Z1279 121),(R Z5128 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2010,(R Z5547 u106 106),Z2010,Z2010⟩,⟨(R u57 Z2919 57),(R Z6386 u110 110),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4213 u23 23) u87 87) u106 106),(R Z7642 u64 64),(R u4 Z548 4)⟩,⟨Z1398,(R (R Z5221 u23 23) u87 87),Z1398,Z1398⟩,⟨Z2210,(R (R Z5714 u106 106) u124 124),Z2210,Z2210⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6570,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z864,Z4480,(R Z7778 u110 110),Z864⟩,⟨Z1592,(R (R (R Z5310 u23 23) u87 87) u124 124),Z1592,Z1592⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5808 u124 124),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3418,(R Z6900 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3696,(R Z7190 u80 80),(R u4 Z156 4)⟩,⟨Z1110,Z4717,Z1110,Z1110⟩,⟨(R u53 Z1879 53),Z5459,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2759 53),Z6146,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3879,(R (R Z7450 u80 80) u111 111),(R u68 Z367 68)⟩,⟨Z1320,(R (R Z5154 u106 106) u124 124),Z1320,Z1320⟩,⟨(R Z2056 u48 48),Z5572,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2941 121),Z6453,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z599,(R (R Z4237 u23 23) u87 87),(R Z7675 u111 111),Z599⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5252 u23 23) u87 87),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2242,(R Z5740 u124 124),Z2242,Z2242⟩,⟨Z3211,(R Z6658 u110 110),Z3211,Z3211⟩⟩,⟨⟨Z911,(R Z4516 u106 106),(R (R Z7829 u64 64) u110 110),Z911⟩,⟨(R (R u32 Z1630 32) u64 64),Z5332,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2611,Z5833,Z2611,Z2611⟩,⟨Z3473,Z6960,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3534,Z7017,(R u1 Z13 1)⟩,⟨(R u4 Z973 4),(R Z4576 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1750,Z5372,Z1750,Z1750⟩,⟨(R u52 Z2677 52),(R Z5872 u124 124),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u1 Z181 1),Z3750,(R Z7247 u64 64),(R u1 Z181 1)⟩,⟨Z1198,(R (R Z5069 u23 23) u87 87),Z1198,Z1198⟩,⟨Z1938,Z5494,Z1938,Z1938⟩,⟨(R u53 Z2820 53),Z6246,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4149 u106 106),(R Z7508 u110 110),(R u65 Z431 65)⟩,⟨Z1348,Z5189,Z1348,Z1348⟩,⟨(R u121 Z2123 121),Z5674,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2999,Z6506,Z2999,Z2999⟩⟩,⟨⟨(R u79 Z641 79),Z4289,(R Z7709 u111 111),(R u79 Z641 79)⟩,⟨Z1500,(R (R (R (R Z5274 u23 23) u87 87) u106 106) u124 124),Z1500,Z1500⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z5766 u106 106),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3319,Z6753,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R Z7071 u80 80),(R u65 Z32 65)⟩,⟨Z1023,(R Z4612 u124 124),Z1023,Z1023⟩,⟨Z1802,(R Z5394 u124 124),Z1802,Z1802⟩,⟨(R u53 Z2728 53),Z6010,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3800,Z7343,(R Z250 u14 14)⟩,⟨(R u57 Z1250 57),(R Z5099 u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z1976 u110 110),Z5530,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2900,(R Z6330 u80 80),Z2900,Z2900⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4194 u23 23) u87 87),(R Z7593 u110 110),(R Z515 u15 15)⟩,⟨Z1384,(R (R Z5207 u23 23) u87 87),Z1384,Z1384⟩,⟨Z2160,Z5700,Z2160,Z2160⟩,⟨(R u121 Z3041 121),Z6542,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R (R u79 Z755 79) u80 80) u111 111),Z4368,(R Z7744 u110 110),(R (R (R u79 Z755 79) u80 80) u111 111)⟩,⟨(R u78 Z1536 78),(R (R Z5298 u23 23) u87 87),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2424 u15 15) u48 48),(R Z5788 u106 106),(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩,⟨Z3375,Z6832,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3645,Z7120,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,Z4680,Z1088,Z1088⟩,⟨(R u52 (R u4 Z1834 4) 52),Z5430,(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u117 Z2747 117),(R Z6090 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3858,(R (R Z7431 u80 80) u111 111),(R u4 Z335 4)⟩,⟨Z1294,Z5133,Z1294,Z1294⟩,⟨(R Z2024 u111 111),Z5551,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2927 57),Z6406,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4219 u23 23) u87 87),(R Z7648 u110 110),(R u4 Z557 4)⟩,⟨(R u32 Z1405 32),(R (R Z5226 u23 23) u87 87),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2219,Z5719,Z2219,Z2219⟩,⟨(R Z3179 u64 64),Z6602,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z882,Z4491,Z7797,Z882⟩,⟨(R u32 Z1607 32),Z5316,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5813,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3425,Z6911,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3713,(R (R Z7201 u64 64) u80 80),(R u68 Z161 68)⟩,⟨Z1117,(R Z4726 u124 124),Z1117,Z1117⟩,⟨(R u53 Z1891 53),Z5463,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2763 53),(R Z6174 u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z387,Z3883,(R (R Z7460 u64 64) u80 80),Z387⟩,⟨Z1327,Z5159,Z1327,Z1327⟩,⟨(R u112 Z2064 112),Z5582,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2945 121),Z6462,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R (R Z4242 u23 23) u87 87) u124 124),(R (R Z7684 u64 64) u110 110),(R (R Z621 u14 14) u15 15)⟩,⟨Z1459,(R (R Z5256 u23 23) u87 87),Z1459,Z1459⟩,⟨Z2258,Z5748,Z2258,Z2258⟩,⟨(R Z3235 u64 64),(R Z6686 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z916,Z4540,(R (R Z7839 u64 64) u110 110),Z916⟩,⟨Z1680,Z5339,Z1680,Z1680⟩,⟨(R u52 Z2622 52),Z5837,(R u52 Z2622 52),(R u52 Z2622 52)⟩,⟨Z3488,(R Z6970 u64 64),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,(R Z7023 u110 110),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R Z4586 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1763 u106 106),(R Z5377 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u52 Z2681 52),Z5962,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u65 Z202 65),Z3756,Z7272,(R u65 Z202 65)⟩,⟨Z1221,Z5074,Z1221,Z1221⟩,⟨Z1948,Z5502,Z1948,Z1948⟩,⟨(R u117 Z2843 117),Z6270,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z456,Z4160,(R Z7518 u110 110),Z456⟩,⟨Z1359,(R (R Z5193 u23 23) u87 87),Z1359,Z1359⟩,⟨(R Z2131 u106 106),Z5681,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3003 57),(R Z6518 u110 110),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4300,(R Z7715 u111 111),(R u78 Z695 78)⟩,⟨Z1505,(R (R Z5279 u23 23) u87 87),Z1505,Z1505⟩,⟨(R Z2347 u111 111),(R (R Z5776 u106 106) u124 124),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3331,(R Z6785 u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3616,Z7084,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1041 53),Z4628,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1813,Z5404,Z1813,Z1813⟩,⟨(R u53 Z2734 53),Z6038,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3809,(R Z7358 u110 110),(R u78 Z268 78)⟩,⟨Z1256,Z5104,Z1256,Z1256⟩,⟨Z1985,Z5536,Z1985,Z1985⟩,⟨(R Z2907 u116 116),Z6350,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4199 u23 23) u87 87),(R Z7615 u111 111),(R u79 Z526 79)⟩,⟨Z1389,(R (R (R Z5212 u23 23) u87 87) u106 106),Z1389,Z1389⟩,⟨Z2193,Z5704,Z2193,Z2193⟩,⟨(R Z3075 u64 64),(R Z6553 u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u1 Z817 1),Z4392,(R Z7755 u110 110),(R u1 Z817 1)⟩,⟨(R u78 Z1546 78),(R (R Z5302 u23 23) u87 87),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u112 (R (R Z2501 u110 110) u111 111) 112),(R Z5793 u124 124),(R u112 (R (R Z2501 u110 110) u111 111) 112),(R u112 (R (R Z2501 u110 110) u111 111) 112)⟩,⟨Z3382,(R Z6847 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3671,(R Z7127 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1098,Z4690,Z1098,Z1098⟩,⟨(R u68 Z1848 68),Z5448,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),Z6114,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3866,(R Z7437 u80 80),(R u4 Z345 4)⟩,⟨Z1302,(R Z5138 u106 106),Z1302,Z1302⟩,⟨(R Z2029 u111 111),Z5557,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2932 121),Z6422,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4223 u23 23) u87 87),(R Z7657 u111 111),(R u4 Z564 4)⟩,⟨(R u32 Z1413 32),(R (R Z5231 u23 23) u87 87),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2230,Z5726,Z2230,Z2230⟩,⟨Z3183,(R Z6618 u111 111),Z3183,Z3183⟩⟩,⟨⟨Z892,(R Z4503 u124 124),(R (R Z7814 u64 64) u110 110),Z892⟩,⟨(R u32 Z1612 32),Z5322,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u52 Z2573 52),Z5823,(R u52 Z2573 52),(R u52 Z2573 52)⟩,⟨Z3441,(R Z6934 u80 80),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3726,(R Z7211 u110 110),(R u68 Z165 68)⟩,⟨Z1121,Z4731,Z1121,Z1121⟩,⟨(R u117 Z1907 117),(R Z5471 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2783 117),Z6190,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3907 u23 23) u87 87),(R (R Z7465 u80 80) u111 111),(R u1 Z398 1)⟩,⟨Z1331,Z5163,Z1331,Z1331⟩,⟨(R u112 Z2071 112),Z5586,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2949 57),(R Z6478 u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R (R Z4246 u23 23) u87 87),Z7690,(R u79 (R u78 Z627 78) 79)⟩,⟨Z1470,(R (R Z5260 u23 23) u87 87),Z1470,Z1470⟩,⟨(R u112 Z2275 112),Z5752,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3246,(R (R Z6705 u64 64) u111 111),Z3246,Z3246⟩⟩,⟨⟨(R Z940 u23 23),Z4550,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u65 Z1698 65),Z5357,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,Z5858,Z2659,Z2659⟩,⟨Z3495,(R Z6981 u64 64),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,(R Z7030 u64 64),(R u65 Z24 65)⟩,⟨(R u52 (R u4 Z989 4) 52),Z4592,(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨Z1782,(R Z5381 u106 106),Z1782,Z1782⟩,⟨(R u52 Z2690 52),Z5978,(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨(R u65 Z212 65),Z3778,(R (R Z7289 u64 64) u110 110),(R u65 Z212 65)⟩,⟨(R Z1231 u87 87),Z5080,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z1954,Z5508,Z1954,Z1954⟩,⟨(R u52 Z2865 52),(R Z6302 u80 80),(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨(R Z466 u14 14),Z4185,(R Z7527 u110 110),(R Z466 u14 14)⟩,⟨Z1366,(R (R (R Z5198 u23 23) u87 87) u106 106),Z1366,Z1366⟩,⟨Z2143,Z5686,Z2143,Z2143⟩,⟨(R u57 Z3013 57),(R Z6529 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4310,(R Z7723 u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u32 Z1513 32),(R (R Z5283 u23 23) u87 87),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2365,(R (R Z5780 u106 106) u124 124),Z2365,Z2365⟩,⟨Z3351,Z6807,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3632,Z7108,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1058 117),(R Z4640 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1817,Z5414,Z1817,Z1817⟩,⟨(R u117 Z2738 117),Z6054,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z281,Z3829,(R (R Z7407 u80 80) u110 110),Z281⟩,⟨(R u121 Z1271 121),(R Z5112 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2000,Z5540,Z2000,Z2000⟩,⟨(R u57 Z2914 57),Z6366,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z535,(R (R Z4209 u23 23) u87 87),Z7634,Z535⟩,⟨Z1393,(R (R Z5217 u23 23) u87 87),Z1393,Z1393⟩,⟨Z2198,(R Z5708 u106 106),Z2198,Z2198⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6565 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4419,(R (R Z7763 u110 110) u111 111),(R u65 Z845 65)⟩,⟨(R u32 Z1557 32),(R (R Z5306 u23 23) u87 87),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 (R (R Z2505 u80 80) u111 111) 112),Z5803,(R u112 (R (R Z2505 u80 80) u111 111) 112),(R u112 (R (R Z2505 u80 80) u111 111) 112)⟩,⟨Z3390,(R Z6862 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3689,(R Z7141 u110 110),(R u4 Z152 4)⟩,⟨Z1104,Z4705,Z1104,Z1104⟩,⟨(R u68 Z1859 68),Z5453,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2755 53),Z6129,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3875,(R (R Z7443 u64 64) u80 80),(R u4 Z352 4)⟩,⟨Z1312,(R Z5145 u124 124),Z1312,Z1312⟩,⟨Z2040,Z5562,Z2040,Z2040⟩,⟨(R u121 Z2937 121),(R Z6438 u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4233 u23 23) u87 87),(R Z7666 u64 64),(R u68 Z581 68)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5247 u23 23) u87 87),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R Z2238 u111 111),Z5730,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3206,(R Z6638 u110 110),Z3206,Z3206⟩⟩,⟨⟨Z901,Z4510,(R Z7820 u111 111),Z901⟩,⟨(R u32 Z1620 32),Z5328,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R Z2607 u116 116),Z5828,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3469,(R (R Z6943 u80 80) u111 111),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3732,Z7229,(R u68 Z170 68)⟩,⟨Z1125,(R (R Z5059 u23 23) u87 87),Z1125,Z1125⟩,⟨(R u117 Z1914 117),Z5477,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2787 117),Z6206,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4122 u23 23) u87 87),(R (R Z7476 u80 80) u111 111),(R u65 Z415 65)⟩,⟨Z1336,Z5168,Z1336,Z1336⟩,⟨Z2083,Z5659,Z2083,Z2083⟩,⟨(R u57 Z2953 57),(R Z6492 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4250 u23 23) u87 87),(R Z7696 u64 64),(R u78 Z632 78)⟩,⟨Z1476,(R (R (R Z5265 u23 23) u87 87) u124 124),Z1476,Z1476⟩,⟨Z2302,(R Z5757 u106 106),Z2302,Z2302⟩,⟨(R Z3261 u111 111),(R Z6730 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z945,(R Z4557 u106 106),Z945,Z945⟩,⟨Z1712,Z5362,Z1712,Z1712⟩,⟨Z2665,Z5862,Z2665,Z2665⟩,⟨Z3501,Z6986,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3527,Z7009,(R u1 Z9 1)⟩,⟨Z967,(R Z4572 u106 106),Z967,Z967⟩,⟨Z1735,Z5369,Z1735,Z1735⟩,⟨(R u52 Z2673 52),Z5868,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z175,Z3739,Z7243,Z175⟩,⟨(R u32 Z1193 32),(R (R Z5065 u23 23) u87 87),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1928,(R Z5485 u124 124),Z1928,Z1928⟩,⟨(R u53 Z2808 53),(R Z6234 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4144,(R Z7500 u64 64),(R u65 Z427 65)⟩,⟨Z1341,Z5182,Z1341,Z1341⟩,⟨(R u57 Z2095 57),(R Z5668 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2979 121),Z6498,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z638 79),Z4281,(R Z7704 u64 64),(R u79 Z638 79)⟩,⟨Z1497,(R (R (R Z5271 u23 23) u87 87) u106 106),Z1497,Z1497⟩,⟨Z2319,(R Z5763 u106 106),Z2319,Z2319⟩,⟨(R u112 Z3304 112),Z6743,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3593,Z7042,(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),Z4604,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1796,Z5391,Z1796,Z1796⟩,⟨(R u53 Z2725 53),Z5998,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z228,Z3789,Z7334,Z228⟩,⟨(R u57 Z1239 57),Z5087,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1973,Z5526,Z1973,Z1973⟩,⟨Z2894,(R Z6318 u80 80),Z2894,Z2894⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4190 u23 23) u87 87),(R Z7575 u111 111),(R Z490 u106 106)⟩,⟨Z1375,(R (R Z5204 u23 23) u87 87),Z1375,Z1375⟩,⟨Z2154,Z5697,Z2154,Z2154⟩,⟨(R u121 Z3038 121),Z6537,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u79 Z748 79),Z4361,(R Z7737 u110 110),(R u79 Z748 79)⟩,⟨Z1533,(R (R (R Z5289 u23 23) u87 87) u124 124),Z1533,Z1533⟩,⟨Z2418,(R Z5785 u106 106),Z2418,Z2418⟩,⟨Z3359,(R Z6825 u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3641,(R Z7117 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,Z4648,Z1076,Z1076⟩,⟨(R u52 (R u4 Z1828 4) 52),(R Z5421 u106 106),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u117 Z2743 117),Z6078,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u79 Z322 79),Z3840,(R Z7425 u80 80),(R u79 Z322 79)⟩,⟨(R u121 Z1280 121),Z5129,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2013,(R (R Z5548 u106 106) u124 124),Z2013,Z2013⟩,⟨(R u57 Z2920 57),(R Z6390 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4214 u23 23) u87 87) u106 106),Z7643,(R u4 Z551 4)⟩,⟨(R u32 Z1399 32),(R (R Z5223 u23 23) u87 87),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2212,(R Z5715 u106 106),Z2212,Z2212⟩,⟨Z3158,Z6578,Z3158,Z3158⟩⟩,⟨⟨Z873,Z4482,(R Z7783 u110 110),Z873⟩,⟨(R u79 Z1595 79),(R (R (R Z5311 u23 23) u87 87) u124 124),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5809,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3420,Z6903,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3707,(R Z7191 u80 80),(R u4 Z157 4)⟩,⟨Z1113,Z4719,Z1113,Z1113⟩,⟨(R u53 Z1883 53),Z5460,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2760 53),Z6150,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3880,(R (R Z7452 u64 64) u80 80),(R u68 Z372 68)⟩,⟨Z1322,(R Z5155 u106 106),Z1322,Z1322⟩,⟨(R u112 Z2058 112),Z5573,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2942 121),Z6454,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z618,(R (R Z4238 u23 23) u87 87),(R Z7677 u64 64),Z618⟩,⟨Z1447,(R (R Z5253 u23 23) u87 87),Z1447,Z1447⟩,⟨Z2245,Z5741,Z2245,Z2245⟩,⟨(R Z3232 u64 64),(R Z6662 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z913,Z4520,(R (R Z7831 u64 64) u111 111),Z913⟩,⟨(R (R u32 Z1631 32) u64 64),Z5334,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2613,Z5834,Z2613,Z2613⟩,⟨Z3475,Z6964,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3550,(R Z7018 u110 110),(R u1 Z14 1)⟩,⟨(R u4 Z976 4),(R (R Z4579 u106 106) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1760 u106 106),(R Z5373 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u52 Z2678 52),Z5914,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u1 Z182 1),Z3752,(R Z7253 u110 110),(R u1 Z182 1)⟩,⟨(R u32 Z1200 32),(R (R (R Z5070 u23 23) u87 87) u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1939,Z5498,Z1939,Z1939⟩,⟨(R u117 Z2833 117),Z6253,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z436,(R Z4151 u106 106),(R Z7511 u64 64),Z436⟩,⟨Z1349,(R Z5190 u124 124),Z1349,Z1349⟩,⟨(R u121 Z2125 121),Z5675,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3000 57),Z6510,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4290,(R Z7711 u64 64),(R u78 Z683 78)⟩,⟨(R u32 Z1501 32),(R (R (R Z5275 u23 23) u87 87) u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z5767 u106 106),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3321,(R Z6781 u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,(R Z7072 u80 80),(R u65 Z33 65)⟩,⟨(R u53 Z1030 53),Z4616,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1803,Z5395,Z1803,Z1803⟩,⟨(R u53 Z2729 53),(R Z6014 u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3801,(R Z7349 u110 110),(R Z254 u14 14)⟩,⟨(R u57 Z1251 57),Z5100,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1977,Z5531,Z1977,Z1977⟩,⟨Z2901,(R (R Z6334 u80 80) u110 110),Z2901,Z2901⟩⟩,⟨⟨Z517,(R (R Z4195 u23 23) u87 87),(R Z7596 u64 64),Z517⟩,⟨Z1386,(R (R Z5208 u23 23) u87 87),Z1386,Z1386⟩,⟨Z2161,Z5701,Z2161,Z2161⟩,⟨(R u52 Z3060 52),Z6545,(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩,⟨⟨(R (R (R u79 Z756 79) u80 80) u111 111),Z4376,(R Z7747 u64 64),(R (R (R u79 Z756 79) u80 80) u111 111)⟩,⟨(R u78 Z1543 78),(R (R Z5299 u23 23) u87 87),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R Z2425 u15 15) u48 48),Z5790,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3376,Z6833,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3647,Z7122,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1090,(R Z4683 u124 124),Z1090,Z1090⟩,⟨(R u4 Z1836 4),Z5443,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2748 117),(R Z6098 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3859,(R (R Z7433 u64 64) u80 80),(R u4 Z339 4)⟩,⟨Z1296,Z5134,Z1296,Z1296⟩,⟨(R Z2025 u111 111),Z5553,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2928 57),Z6409,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4220 u23 23) u87 87),(R Z7649 u111 111),(R u4 Z560 4)⟩,⟨(R u32 Z1406 32),(R (R Z5227 u23 23) u87 87),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2223,Z5721,Z2223,Z2223⟩,⟨(R Z3180 u64 64),Z6606,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z885,Z4494,(R Z7802 u64 64),Z885⟩,⟨(R u32 Z1608 32),(R Z5317 u106 106),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5814 u124 124),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3427,(R Z6914 u111 111),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3715,Z7204,(R u68 Z162 68)⟩,⟨Z1118,(R Z4727 u124 124),Z1118,Z1118⟩,⟨(R u117 Z1900 117),(R Z5465 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2780 117),Z6178,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3884,(R Z7461 u80 80),(R u1 Z389 1)⟩,⟨Z1328,Z5160,Z1328,Z1328⟩,⟨Z2066,Z5583,Z2066,Z2066⟩,⟨Z2946,Z6466,Z2946,Z2946⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R (R Z4243 u23 23) u87 87) u124 124),(R (R Z7686 u64 64) u111 111),(R (R Z622 u14 14) u15 15)⟩,⟨Z1461,(R (R Z5257 u23 23) u87 87),Z1461,Z1461⟩,⟨(R Z2264 u48 48),Z5749,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3237,(R (R Z6690 u110 110) u111 111),Z3237,Z3237⟩⟩,⟨⟨Z917,(R Z4544 u124 124),(R (R Z7841 u64 64) u111 111),Z917⟩,⟨(R u65 Z1689 65),Z5352,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 Z2623 52),(R Z5854 u124 124),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3489,Z6972,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R Z7024 u111 111),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R Z4587 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1764 u106 106),(R Z5378 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u52 Z2683 52),Z5966,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u65 Z206 65),Z3757,(R Z7275 u111 111),(R u65 Z206 65)⟩,⟨Z1224,Z5076,Z1224,Z1224⟩,⟨Z1949,Z5505,Z1949,Z1949⟩,⟨(R u117 Z2844 117),(R Z6282 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z461 u14 14),Z4173,(R Z7519 u111 111),(R Z461 u14 14)⟩,⟨Z1362,(R (R Z5194 u23 23) u87 87),Z1362,Z1362⟩,⟨Z2137,Z5682,Z2137,Z2137⟩,⟨(R u57 Z3010 57),(R Z6519 u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R Z4302 u124 124),(R Z7717 u64 64),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1507,(R (R Z5280 u23 23) u87 87),Z1507,Z1507⟩,⟨Z2353,(R Z5777 u106 106),Z2353,Z2353⟩,⟨Z3337,(R Z6787 u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3619,Z7086,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1043 53),Z4633,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1814,(R Z5405 u124 124),Z1814,Z1814⟩,⟨(R u53 Z2735 53),(R Z6042 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3823,(R Z7361 u64 64),(R u78 Z269 78)⟩,⟨(R u121 Z1265 121),(R Z5105 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1986,Z5537,Z1986,Z1986⟩,⟨(R Z2908 u116 116),Z6358,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z529,(R (R Z4200 u23 23) u87 87),(R Z7620 u111 111),Z529⟩,⟨Z1390,(R (R Z5213 u23 23) u87 87),Z1390,Z1390⟩,⟨Z2194,(R Z5705 u124 124),Z2194,Z2194⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6554 u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u1 Z828 1),Z4416,(R Z7758 u64 64),(R u1 Z828 1)⟩,⟨(R Z1548 u96 96),(R (R Z5303 u23 23) u87 87),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u112 (R (R (R Z2502 u80 80) u110 110) u111 111) 112),Z5794,(R u112 (R (R (R Z2502 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2502 u80 80) u110 110) u111 111) 112)⟩,⟨Z3384,(R Z6852 u110 110),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3675,Z7128,(R u4 Z144 4)⟩,⟨Z1100,Z4692,Z1100,Z1100⟩,⟨(R u68 Z1851 68),Z5450,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2752 117),Z6118,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3868,(R Z7438 u80 80),(R u4 Z346 4)⟩,⟨Z1305,Z5139,Z1305,Z1305⟩,⟨Z2030,Z5558,Z2030,Z2030⟩,⟨(R u121 Z2933 121),Z6426,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4224 u23 23) u87 87),(R Z7659 u64 64),(R u4 Z566 4)⟩,⟨Z1418,(R (R (R Z5232 u23 23) u87 87) u124 124),Z1418,Z1418⟩,⟨Z2235,Z5727,Z2235,Z2235⟩,⟨(R Z3184 u64 64),(R Z6626 u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z895,(R Z4504 u124 124),(R (R Z7816 u64 64) u111 111),Z895⟩,⟨(R u32 Z1614 32),Z5323,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u52 Z2576 52),Z5824,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3443,(R Z6935 u80 80),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3727,Z7220,(R u68 Z166 68)⟩,⟨Z1122,Z4732,Z1122,Z1122⟩,⟨(R u117 Z1909 117),(R Z5472 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2784 117),Z6193,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z401 1),(R Z3934 u106 106),(R Z7468 u80 80),(R u1 Z401 1)⟩,⟨Z1332,Z5164,Z1332,Z1332⟩,⟨(R u112 Z2073 112),Z5655,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2950 57),(R Z6482 u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R (R Z4247 u23 23) u87 87),Z7691,(R u79 (R u78 Z628 78) 79)⟩,⟨Z1471,(R (R Z5262 u23 23) u87 87),Z1471,Z1471⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5753 u106 106),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3258 u111 111),(R Z6716 u80 80),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z941,Z4551,Z941,Z941⟩,⟨(R u65 Z1700 65),Z5359,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2660 u116 116),Z5859,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3496,Z6982,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R (R Z7031 u110 110) u111 111),(R u65 Z25 65)⟩,⟨(R u52 (R u4 Z990 4) 52),Z4598,(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨Z1787,Z5382,Z1787,Z1787⟩,⟨(R u53 Z2721 53),Z5982,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3780,(R Z7299 u80 80),(R u65 Z213 65)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5082,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z1957,Z5521,Z1957,Z1957⟩,⟨(R u52 Z2866 52),(R Z6305 u80 80),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R u78 Z467 78),Z4186,(R Z7535 u110 110),(R u78 Z467 78)⟩,⟨Z1367,(R (R Z5199 u23 23) u87 87),Z1367,Z1367⟩,⟨Z2147,Z5693,Z2147,Z2147⟩,⟨(R u57 Z3014 57),(R Z6530 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z4312,(R Z7724 u111 111),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R u32 Z1515 32),(R (R Z5284 u23 23) u87 87),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R Z2374 u14 14) u48 48),(R Z5781 u106 106),(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨Z3352,Z6818,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3633,Z7109,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1059 117),Z4641,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1818,(R Z5415 u124 124),Z1818,Z1818⟩,⟨(R u117 Z2739 117),Z6058,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3830,(R Z7411 u80 80),(R (R Z302 u15 15) u23 23)⟩,⟨(R u121 Z1274 121),Z5113,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2001,Z5541,Z2001,Z2001⟩,⟨(R u57 Z2916 57),Z6370,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z4210 u23 23) u87 87),Z7637,(R u79 Z538 79)⟩,⟨Z1394,(R (R Z5218 u23 23) u87 87),Z1394,Z1394⟩,⟨Z2202,(R Z5709 u106 106),Z2202,Z2202⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6566 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4420,(R (R Z7765 u64 64) u110 110),(R u65 Z849 65)⟩,⟨(R u32 Z1560 32),(R (R (R Z5307 u23 23) u87 87) u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u112 (R (R Z2506 u80 80) u110 110) 112),(R Z5804 u124 124),(R u112 (R (R Z2506 u80 80) u110 110) 112),(R u112 (R (R Z2506 u80 80) u110 110) 112)⟩,⟨Z3412,(R Z6873 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3690,(R Z7149 u111 111),(R u4 Z153 4)⟩,⟨Z1105,Z4706,Z1105,Z1105⟩,⟨(R u68 Z1862 68),(R Z5454 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2756 53),Z6130,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3876,(R Z7444 u80 80),(R u4 Z353 4)⟩,⟨Z1313,(R Z5148 u106 106),Z1313,Z1313⟩,⟨Z2046,(R Z5563 u124 124),Z2046,Z2046⟩,⟨(R u121 Z2938 121),(R Z6446 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4234 u23 23) u87 87),(R Z7670 u111 111),(R u68 Z586 68)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R (R Z5248 u23 23) u87 87) u106 106),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2239,Z5731,Z2239,Z2239⟩,⟨(R Z3207 u110 110),(R Z6642 u111 111),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z903,Z4511,(R Z7822 u64 64),Z903⟩,⟨(R u32 Z1623 32),Z5329,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2608 u116 116),(R Z5829 u124 124),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3470,(R (R Z6945 u64 64) u80 80),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3733,(R Z7237 u64 64),(R u68 Z171 68)⟩,⟨Z1126,(R (R Z5061 u23 23) u87 87),Z1126,Z1126⟩,⟨(R u117 Z1917 117),Z5479,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2788 117),Z6210,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4123 u23 23) u87 87),(R (R Z7478 u64 64) u80 80),(R u65 Z418 65)⟩,⟨Z1337,(R Z5169 u124 124),Z1337,Z1337⟩,⟨(R u57 Z2086 57),(R Z5660 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2954 57),Z6493,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4251 u23 23) u87 87),Z7699,(R u78 Z633 78)⟩,⟨Z1478,(R (R Z5266 u23 23) u87 87),Z1478,Z1478⟩,⟨Z2304,(R (R Z5758 u106 106) u124 124),Z2304,Z2304⟩,⟨(R Z3263 u111 111),Z6736,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z952,(R Z4560 u106 106),Z952,Z952⟩,⟨Z1720,(R Z5363 u106 106),Z1720,Z1720⟩,⟨(R u52 Z2667 52),Z5864,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3503,(R Z6989 u111 111),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3530,(R Z7015 u64 64),(R u1 Z11 1)⟩,⟨(R Z968 u87 87),(R Z4573 u106 106),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1736,(R Z5370 u124 124),Z1736,Z1736⟩,⟨(R u52 Z2674 52),(R Z5869 u124 124),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u1 Z176 1),Z3741,(R Z7244 u110 110),(R u1 Z176 1)⟩,⟨(R u32 Z1196 32),(R (R Z5067 u23 23) u87 87),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1935,Z5486,Z1935,Z1935⟩,⟨(R u53 Z2809 53),Z6238,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4145,Z7502,(R u65 Z428 65)⟩,⟨Z1342,(R Z5184 u124 124),Z1342,Z1342⟩,⟨(R u57 Z2102 57),(R (R Z5669 u106 106) u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2981 121),Z6500,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z639 79),Z4283,Z7707,(R u79 Z639 79)⟩,⟨Z1498,(R (R (R Z5272 u23 23) u87 87) u106 106),Z1498,Z1498⟩,⟨Z2320,(R Z5764 u106 106),Z2320,Z2320⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z6747 u64 64),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3594,(R Z7068 u80 80),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),Z4608,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1797,Z5392,Z1797,Z1797⟩,⟨(R u53 Z2726 53),Z6002,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z244,Z3797,(R Z7339 u110 110),Z244⟩,⟨(R u57 Z1242 57),Z5090,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1974 u110 110),Z5528,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2895,(R Z6322 u80 80),Z2895,Z2895⟩⟩,⟨⟨Z493,(R (R Z4191 u23 23) u87 87),(R Z7577 u64 64),Z493⟩,⟨Z1376,(R (R (R Z5205 u23 23) u87 87) u124 124),Z1376,Z1376⟩,⟨Z2157,Z5698,Z2157,Z2157⟩,⟨(R u121 Z3039 121),Z6538,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R (R u79 Z753 79) u80 80) u111 111),Z4363,(R Z7740 u64 64),(R (R (R u79 Z753 79) u80 80) u111 111)⟩,⟨(R u78 Z1534 78),(R (R Z5290 u23 23) u87 87),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2422 u48 48),(R (R Z5786 u106 106) u124 124),(R Z2422 u48 48),(R Z2422 u48 48)⟩,⟨Z3372,(R Z6828 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3642,Z7118,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1082,Z4674,Z1082,Z1082⟩,⟨(R u4 Z1831 4),Z5423,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2744 117),Z6082,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z330 u87 87),Z3841,(R Z7428 u80 80),(R Z330 u87 87)⟩,⟨Z1282,Z5130,Z1282,Z1282⟩,⟨Z2016,(R Z5549 u106 106),Z2016,Z2016⟩,⟨(R u57 Z2921 57),(R Z6398 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4217 u23 23) u87 87),Z7645,(R u4 Z554 4)⟩,⟨(R u32 Z1400 32),(R (R Z5224 u23 23) u87 87),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2213,(R Z5716 u106 106),Z2213,Z2213⟩,⟨Z3176,(R Z6585 u110 110),Z3176,Z3176⟩⟩,⟨⟨Z877,Z4484,(R (R Z7791 u110 110) u111 111),Z877⟩,⟨(R u79 Z1598 79),(R (R Z5312 u23 23) u87 87),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5811 u124 124),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3422,Z6906,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3710,(R Z7194 u80 80),(R u4 Z158 4)⟩,⟨Z1114,Z4720,Z1114,Z1114⟩,⟨(R u53 Z1885 53),(R Z5461 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2761 53),(R Z6154 u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3881,(R (R Z7457 u80 80) u110 110),(R u68 Z373 68)⟩,⟨Z1325,(R Z5156 u106 106),Z1325,Z1325⟩,⟨Z2059,Z5575,Z2059,Z2059⟩,⟨(R u121 Z2943 121),Z6457,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z619,(R (R Z4239 u23 23) u87 87),(R Z7678 u110 110),Z619⟩,⟨Z1450,(R (R Z5254 u23 23) u87 87),Z1450,Z1450⟩,⟨Z2250,Z5745,Z2250,Z2250⟩,⟨(R Z3233 u64 64),(R Z6674 u110 110),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z914,Z4524,(R Z7834 u111 111),Z914⟩,⟨(R (R u32 Z1632 32) u64 64),Z5336,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u52 Z2619 52),(R Z5835 u124 124),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3477,Z6965,Z3477,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3553,(R Z7019 u111 111),(R u1 Z15 1)⟩,⟨(R u4 Z978 4),(R (R Z4580 u106 106) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1761,(R Z5374 u106 106),Z1761,Z1761⟩,⟨(R u52 Z2679 52),Z5954,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u1 Z186 1),Z3753,(R Z7256 u64 64),(R u1 Z186 1)⟩,⟨(R u32 Z1202 32),(R (R Z5071 u23 23) u87 87),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1942,Z5499,Z1942,Z1942⟩,⟨(R u117 Z2834 117),Z6262,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z440,(R Z4152 u106 106),Z7513,Z440⟩,⟨Z1352,(R Z5191 u124 124),Z1352,Z1352⟩,⟨(R u121 Z2126 121),Z5676,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3001 57),Z6514,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4291,Z7712,(R u78 Z684 78)⟩,⟨(R u32 Z1502 32),(R (R (R Z5276 u23 23) u87 87) u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z5774 u106 106),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3323,(R Z6782 u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,(R Z7076 u80 80),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),Z4619,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1805,Z5396,Z1805,Z1805⟩,⟨(R u53 Z2731 53),(R Z6018 u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3803,(R Z7350 u111 111),(R u78 Z262 78)⟩,⟨(R u57 Z1253 57),Z5101,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1982,Z5533,Z1982,Z1982⟩,⟨Z2905,(R (R Z6338 u80 80) u111 111),Z2905,Z2905⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4196 u23 23) u87 87),(R Z7611 u64 64),(R Z518 u15 15)⟩,⟨Z1387,(R (R Z5210 u23 23) u87 87),Z1387,Z1387⟩,⟨Z2189,(R Z5702 u124 124),Z2189,Z2189⟩,⟨(R u52 Z3061 52),Z6546,(R u52 Z3061 52),(R u52 Z3061 52)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z4380,(R Z7750 u110 110),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1544,(R (R (R Z5300 u23 23) u87 87) u124 124),Z1544,Z1544⟩,⟨(R (R Z2426 u15 15) u48 48),Z5791,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3378,(R Z6836 u111 111),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3649,Z7123,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1093,Z4685,Z1093,Z1093⟩,⟨(R u52 (R u4 Z1837 4) 52),Z5445,(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u117 Z2749 117),(R Z6100 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3860,(R Z7434 u80 80),(R u4 Z340 4)⟩,⟨Z1299,(R Z5135 u124 124),Z1299,Z1299⟩,⟨(R Z2027 u111 111),Z5555,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2929 57),Z6410,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4221 u23 23) u87 87),(R Z7651 u64 64),(R u4 Z561 4)⟩,⟨(R u32 Z1407 32),(R (R Z5229 u23 23) u87 87),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2224,(R Z5722 u124 124),Z2224,Z2224⟩,⟨(R Z3181 u64 64),Z6610,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z887,Z4496,(R Z7807 u64 64),Z887⟩,⟨(R u32 Z1609 32),Z5318,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2560,(R Z5815 u124 124),Z2560,Z2560⟩,⟨Z3428,(R Z6916 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3719,Z7205,(R u68 Z163 68)⟩,⟨Z1119,(R Z4728 u124 124),Z1119,Z1119⟩,⟨(R u117 Z1903 117),(R Z5468 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2781 117),Z6182,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3885,(R Z7462 u80 80),(R u1 Z392 1)⟩,⟨Z1329,Z5161,Z1329,Z1329⟩,⟨(R u112 Z2067 112),(R Z5584 u124 124),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2947 57),Z6470,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R (R Z4244 u23 23) u87 87) u124 124),Z7688,(R (R Z623 u14 14) u15 15)⟩,⟨Z1464,(R (R (R Z5258 u23 23) u87 87) u106 106),Z1464,Z1464⟩,⟨(R Z2267 u48 48),(R Z5750 u124 124),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3242,(R (R Z6697 u64 64) u110 110),Z3242,Z3242⟩⟩,⟨⟨Z926,Z4545,(R (R Z7847 u64 64) u111 111),Z926⟩,⟨(R u65 Z1692 65),(R Z5353 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2639,Z5855,Z2639,Z2639⟩,⟨Z3491,Z6976,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3568,(R Z7026 u64 64),(R u65 Z21 65)⟩,⟨(R u52 (R u4 Z986 4) 52),(R Z4588 u106 106),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨Z1765,(R (R Z5379 u106 106) u124 124),Z1765,Z1765⟩,⟨(R u52 Z2684 52),(R Z5970 u80 80),(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u65 Z207 65),Z3763,(R Z7280 u111 111),(R u65 Z207 65)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5077,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z1950,(R Z5506 u124 124),Z1950,Z1950⟩,⟨(R u117 Z2846 117),(R Z6294 u80 80),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4180 u124 124),(R Z7521 u64 64),(R Z462 u14 14)⟩,⟨Z1363,(R (R Z5196 u23 23) u87 87),Z1363,Z1363⟩,⟨Z2140,Z5683,Z2140,Z2140⟩,⟨(R u57 Z3011 57),(R Z6521 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R Z4303 u124 124),(R Z7720 u111 111),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1509,(R (R Z5281 u23 23) u87 87),Z1509,Z1509⟩,⟨Z2354,(R Z5778 u106 106),Z2354,Z2354⟩,⟨Z3339,(R (R Z6789 u80 80) u110 110),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3620,(R Z7091 u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1044 u23 23),Z4635,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1815,Z5407,Z1815,Z1815⟩,⟨(R u53 Z2736 53),Z6046,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3826,(R Z7400 u80 80),(R u78 Z274 78)⟩,⟨(R u121 Z1268 121),Z5106,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1995,Z5538,Z1995,Z1995⟩,⟨(R Z2910 u116 116),Z6361,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4206 u23 23) u87 87),(R (R Z7629 u64 64) u110 110),(R u79 Z531 79)⟩,⟨Z1391,(R (R Z5214 u23 23) u87 87),Z1391,Z1391⟩,⟨Z2195,(R Z5706 u124 124),Z2195,Z2195⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6556 u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z833,Z4417,(R Z7759 u110 110),Z833⟩,⟨Z1553,(R (R (R Z5304 u23 23) u87 87) u124 124),Z1553,Z1553⟩,⟨(R u112 (R (R (R Z2503 u80 80) u110 110) u111 111) 112),Z5795,(R u112 (R (R (R Z2503 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2503 u80 80) u110 110) u111 111) 112)⟩,⟨Z3385,(R Z6855 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3677,(R Z7133 u110 110),(R u4 Z145 4)⟩,⟨Z1101,Z4696,Z1101,Z1101⟩,⟨(R u68 Z1853 68),(R Z5451 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,Z6122,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z347 4),Z3873,(R (R Z7440 u80 80) u110 110),(R u4 Z347 4)⟩,⟨Z1310,Z5142,Z1310,Z1310⟩,⟨Z2033,Z5560,Z2033,Z2033⟩,⟨(R u121 Z2934 121),Z6430,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4230 u23 23) u87 87),Z7661,(R u68 Z574 68)⟩,⟨Z1422,(R (R Z5233 u23 23) u87 87),Z1422,Z1422⟩,⟨(R Z2236 u111 111),Z5728,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3199,Z6630,Z3199,Z3199⟩⟩,⟨⟨Z897,Z4508,Z7818,Z897⟩,⟨(R u32 Z1617 32),Z5325,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2585,(R Z5825 u124 124),Z2585,Z2585⟩,⟨Z3445,(R Z6939 u80 80),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3729,(R Z7224 u111 111),(R u68 Z168 68)⟩,⟨Z1123,(R (R Z5057 u23 23) u87 87),Z1123,Z1123⟩,⟨(R u117 Z1911 117),Z5473,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2785 117),Z6194,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3958,(R (R Z7471 u80 80) u111 111),(R u1 Z404 1)⟩,⟨Z1334,Z5166,Z1334,Z1334⟩,⟨(R u112 Z2076 112),Z5657,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2951 57),(R Z6489 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R (R Z4248 u23 23) u87 87),(R Z7693 u110 110),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1472,(R (R Z5263 u23 23) u87 87),Z1472,Z1472⟩,⟨Z2295,(R Z5755 u106 106),Z2295,Z2295⟩,⟨Z3259,Z6719,Z3259,Z3259⟩⟩,⟨⟨(R Z942 u23 23),Z4552,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u65 Z1703 65),(R Z5360 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2661 u116 116),(R Z5860 u124 124),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3498,Z6983,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3585,(R (R Z7033 u64 64) u110 110),(R u65 Z26 65)⟩,⟨(R u68 Z999 68),Z4599,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1788,Z5386,Z1788,Z1788⟩,⟨(R u53 Z2722 53),Z5989,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3782,(R Z7301 u80 80),(R u65 Z214 65)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5083,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z1963,(R Z5522 u106 106),Z1963,Z1963⟩,⟨(R u52 Z2878 52),(R Z6306 u80 80),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z469,Z4187,(R Z7551 u64 64),Z469⟩,⟨Z1370,(R (R Z5200 u23 23) u87 87),Z1370,Z1370⟩,⟨Z2149,Z5694,Z2149,Z2149⟩,⟨(R u57 Z3015 57),(R Z6531 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4324,(R (R Z7727 u110 110) u111 111),(R u79 Z742 79)⟩,⟨Z1518,(R (R Z5286 u23 23) u87 87),Z1518,Z1518⟩,⟨Z2412,(R Z5782 u106 106),Z2412,Z2412⟩,⟨Z3353,Z6820,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3635,Z7112,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),Z4644,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1822 4),(R Z5416 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2740 117),Z6061,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3833,(R (R Z7422 u64 64) u80 80),(R Z303 u15 15)⟩,⟨(R u121 Z1276 121),Z5114,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2003,(R Z5543 u106 106),Z2003,Z2003⟩,⟨(R u57 Z2917 57),Z6374,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z543,(R (R Z4211 u23 23) u87 87),(R Z7639 u110 110),Z543⟩,⟨(R u32 Z1395 32),(R (R (R Z5219 u23 23) u87 87) u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2206,(R Z5711 u106 106),Z2206,Z2206⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6567 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4475 u106 106),(R (R Z7767 u64 64) u111 111),(R u65 Z851 65)⟩,⟨Z1566,(R (R Z5308 u23 23) u87 87),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5805,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3413,(R (R Z6880 u64 64) u110 110),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3691,(R (R Z7169 u64 64) u110 110),(R u4 Z154 4)⟩,⟨Z1107,Z4707,Z1107,Z1107⟩,⟨Z1871,Z5455,Z1871,Z1871⟩,⟨(R u53 Z2757 53),Z6138,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3877,(R Z7447 u80 80),(R u68 Z361 68)⟩,⟨Z1314,(R Z5151 u106 106),Z1314,Z1314⟩,⟨(R Z2052 u48 48),Z5564,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2939 121),Z6449,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4235 u23 23) u87 87),(R Z7672 u64 64),(R u68 Z587 68)⟩,⟨(R Z1444 u124 124),(R (R Z5249 u23 23) u87 87),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R Z2240 u111 111),Z5738,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3208 u110 110),(R Z6650 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z905,Z4512,(R Z7824 u111 111),Z905⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5330 u106 106),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R Z2609 u116 116),Z5830,(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3471,Z6948,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3735,Z7238,(R u68 Z172 68)⟩,⟨Z1127,(R (R Z5062 u23 23) u87 87),Z1127,Z1127⟩,⟨Z1919,Z5482,Z1919,Z1919⟩,⟨(R u117 Z2789 117),Z6214,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4124 u23 23) u87 87),(R (R (R Z7483 u80 80) u110 110) u111 111),(R u65 Z421 65)⟩,⟨Z1338,Z5170,Z1338,Z1338⟩,⟨(R u57 Z2089 57),(R Z5664 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2955 57),Z6494,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4252 u23 23) u87 87),Z7700,(R u78 Z634 78)⟩,⟨Z1485,(R (R Z5267 u23 23) u87 87),Z1485,Z1485⟩,⟨Z2310,(R Z5759 u106 106),Z2310,Z2310⟩,⟨Z3292,Z6737,Z3292,Z3292⟩⟩,⟨⟨Z958,(R Z4566 u106 106),Z958,Z958⟩,⟨Z1726,Z5364,Z1726,Z1726⟩,⟨(R u52 Z2668 52),Z5865,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3505,(R Z6991 u64 64),Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35107 ok35107)
