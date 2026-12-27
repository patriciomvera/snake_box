import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s33708 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473751) (lf 855785095276462116) (lf 90117)) (node (lf 3288670247) (lf 1117024658043895920) (lf 3288670247) (lf 3288670247)) (node (lf 129756332376204) (lf 9372062999808240975958) (lf 129756332376204) (lf 129756332376204)) (node (lf 7584211047) (lf 7231790287708884205582) (lf 7584211047) (lf 7584211047))) (node (node (lf 1646745) (lf 3473789) (lf 122058139205688) (lf 1646745)) (node (lf 11142328842871013457958) (lf 9371954890327439704108) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 119311441649815) (lf 1022425976594284558) (lf 119311441649815) (lf 119311441649815)) (node (lf 958517) (lf 8560226076996030562318) (lf 958517) (lf 958517))) (node (node (lf 12013707411) (lf 1144009971319816199) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 139646432886836) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287299617) (lf 1022424878290599968) (lf 53332287299617) (lf 53332287299617)) (node (lf 17114783935) (lf 999887088273063958) (lf 17114783935) (lf 17114783935))) (node (node (lf 10805747853) (lf 123151745400837) (lf 10805747853) (lf 10805747853)) (node (lf 15369543875) (lf 1035953265466703926) (lf 15369543875) (lf 15369543875)) (node (lf 62129454227529) (lf 15235530812) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260709) (lf 999913476820959258) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335431) (lf 3375457) (lf 999913477492047908) (lf 1335431)) (node (lf 12416589993) (lf 94563234906156) (lf 12416589993) (lf 12416589993)) (node (lf 62128917192777) (lf 9150621011627589025888) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144046262788341934) (lf 6493947546356924235790) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 7453250302387237781643) (lf 136348502523909) (lf 12751437884) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 1080959575597154350) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12691900407449987498008) (lf 124804502355988) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 17114800375) (lf 7231844334202947633172) (lf 17114800375) (lf 17114800375))) (node (node (lf 1220755) (lf 125353386082356) (lf 1220755) (lf 1220755)) (node (lf 136351858360472) (lf 1008923970718318644) (lf 136351858360472) (lf 136351858360472)) (node (lf 1859683) (lf 1022435873675477028) (lf 1859683) (lf 1859683)) (node (lf 3195139) (lf 855785094336938006) (lf 3195139) (lf 3195139))) (node (node (lf 6509830169) (lf 1035945571099918422) (lf 6509830169) (lf 6509830169)) (node (lf 118210990497987) (lf 1144016568389845050) (lf 118210990497987) (lf 118210990497987)) (node (lf 132506789388457) (lf 124807858061382) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260721) (lf 792721499374354464) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1613957) (lf 3228009) (lf 1044939578295517222) (lf 1613957)) (node (lf 12550774955) (lf 1116987273641377836) (lf 12550774955) (lf 12550774955)) (node (lf 1794259) (lf 1022395190134030348) (lf 1794259) (lf 1794259)) (node (lf 132506789224625) (lf 855774098683625486) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 783705509597364358) (lf 1008900883591462956) (lf 936857586895552582) (lf 783705509597364358)) (node (lf 11879702697) (lf 8855274920576303972398) (lf 11879702697) (lf 11879702697)) (node (lf 1794139) (lf 82470016352278) (lf 1794139) (lf 1794139)) (node (lf 16712130745) (lf 999895884231999508) (lf 16712130745) (lf 16712130745))) (node (node (lf 3825410071) (lf 117656804573238) (lf 3825410071) (lf 3825410071)) (node (lf 33539064504365) (lf 1144039658134208564) (lf 33539064504365) (lf 33539064504365)) (node (lf 134705812644037) (lf 96763667513392) (lf 134705812644037) (lf 134705812644037)) (node (lf 3293449) (lf 1044939577221775382) (lf 3293449) (lf 3293449))) (node (node (lf 12013854883) (lf 1117012563415990362) (lf 12013854883) (lf 12013854883)) (node (lf 7047094345) (lf 8855464078357723643962) (lf 7047094345) (lf 7047094345)) (node (lf 811083) (lf 5903597691702104670220) (lf 811083) (lf 811083)) (node (lf 3473723) (lf 972865486348320800) (lf 3473723) (lf 3473723)))) (node (node (node (lf 598033) (lf 3473779) (lf 936853187909517360) (lf 598033)) (node (lf 33538124849165) (lf 1116987273641574444) (lf 33538124849165) (lf 33538124849165)) (node (lf 118761350267028) (lf 124803965747212) (lf 118761350267028) (lf 118761350267028)) (node (lf 2007251) (lf 936826793187835918) (lf 2007251) (lf 2007251))) (node (node (lf 10805715087) (lf 95666437521454) (lf 999917877820325958) (lf 10805715087)) (node (lf 12550824083) (lf 8486511175887282241582) (lf 12550824083) (lf 12550824083)) (node (lf 6510321755) (lf 124804905009178) (lf 6510321755) (lf 6510321755)) (node (lf 2056411) (lf 999913476418306068) (lf 2056411) (lf 2056411))) (node (node (lf 14563942553) (lf 963872583899070522) (lf 14563942553) (lf 14563942553)) (node (lf 1515697) (lf 125351037091894) (lf 1515697) (lf 1515697)) (node (lf 131407143297191) (lf 1022431476971077688) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293461) (lf 720660608948895770) (lf 3293461) (lf 3293461))) (node (node (lf 1368103) (lf 1035953267681312868) (lf 1368103) (lf 1368103)) (node (lf 6107521035) (lf 1144037459110920270) (lf 6107521035) (lf 6107521035)) (node (lf 1663147) (lf 999889286625263628) (lf 1663147) (lf 1663147)) (node (lf 3211591) (lf 8560181050895361425440) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548871) (lf 3227993) (lf 8560118002699601379364) (lf 548871)) (node (lf 3825541157) (lf 783720896652492844) (lf 3825541157) (lf 3825541157)) (node (lf 44535523106831) (lf 8486529214475047567450) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735143) (lf 8559955861018387841038) (lf 8523735143) (lf 8523735143))) (node (node (lf 1006739467) (lf 3383707) (lf 122058542874680) (lf 1006739467)) (node (lf 97318524510375) (lf 9371972904725949218860) (lf 97318524510375) (lf 97318524510375)) (node (lf 9076798002144061571270) (lf 122055320952846) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007269) (lf 5903633724897170210836) (lf 2007269) (lf 2007269))) (node (node (lf 14161207443) (lf 102263507337268) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136309) (lf 1008908577555300404) (lf 66524279136309) (lf 66524279136309)) (node (lf 1585320401054597152) (lf 124805307924512) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 9408965512754617893054) (lf 855774099220496406) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10738679948) (lf 125353386082382) (lf 10738679948) (lf 10738679948)) (node (lf 15369576645) (lf 1080990361923141686) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642313) (lf 124807858864198) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227943) (lf 855774099891585056) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597579) (lf 3514795) (lf 1044925280483508260) (lf 1597579)) (node (lf 1400875) (lf 1026915279751774252) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078722576) (lf 9372063005305799114848) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13577312605488510992464) (lf 693632414114856974) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1206988890263601156) (lf 94567060111404) (lf 122059078811708) (lf 1206988890263601156)) (node (lf 1450033) (lf 95662746550318) (lf 1450033) (lf 1450033)) (node (lf 15101272279) (lf 1022431474555158548) (lf 15101272279) (lf 15101272279)) (node (lf 17114783959) (lf 999887088138846228) (lf 17114783959) (lf 17114783959))) (node (node (lf 5838675991) (lf 136347495333893) (lf 5838675991) (lf 5838675991)) (node (lf 1414163272302936090) (lf 1026940568519524404) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 811043) (lf 1022413883576811558) (lf 811043) (lf 811043)) (node (lf 3318163) (lf 104463671459862) (lf 3318163) (lf 3318163))) (node (node (lf 15100813465) (lf 1117010363385823239) (lf 15100813465) (lf 15100813465)) (node (lf 8486466154191170060422) (lf 8265123232001670463546) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579048063144) (lf 124808529150032) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473717) (lf 792721501521838112) (lf 3473717) (lf 3473717)))) (node (node (node (lf 319495) (lf 3359083) (lf 828759092486406192) (lf 319495)) (node (lf 11745452171) (lf 8043618180232095678508) (lf 11745452171) (lf 11745452171)) (node (lf 14430134467) (lf 1022405085738827788) (lf 14430134467) (lf 14430134467)) (node (lf 958563) (lf 855775198195269646) (lf 958563) (lf 958563))) (node (node (lf 1187857) (lf 1026915282100977708) (lf 114361960726608) (lf 1187857)) (node (lf 11879686289) (lf 1008901980485697582) (lf 11879686289) (lf 11879686289)) (node (lf 50033349713947) (lf 1022424877619511318) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712114409) (lf 828743701471100948) (lf 16712114409) (lf 16712114409))) (node (node (lf 5972893717) (lf 123151745204231) (lf 5972893717) (lf 5972893717)) (node (lf 1423171021246464044) (lf 1117024657037197364) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9003074085041039229092) (lf 1022425978875985968) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244301) (lf 891795195766030358) (lf 3244301) (lf 3244301))) (node (node (lf 29140078338083) (lf 1026943869403299936) (lf 29140078338083) (lf 29140078338083)) (node (lf 14564270279) (lf 9150620990736868098106) (lf 14564270279) (lf 14564270279)) (node (lf 1958125) (lf 999877191997177868) (lf 1958125) (lf 1958125)) (node (lf 3244349) (lf 891817190561988640) (lf 3244349) (lf 3244349)))) (node (node (node (lf 79791760605869320014184452) (lf 3408249) (lf 1044939578966605872) (lf 79791760605869320014184452)) (node (lf 97318390243469) (lf 8855401020266358947884) (lf 97318390243469) (lf 97318390243469)) (node (lf 134154915709076) (lf 1022398488803180558) (lf 134154915709076) (lf 134154915709076)) (node (lf 2023603) (lf 936853185627815950) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 95666571952174) (lf 8560262142076933308496) (lf 11879456909)) (node (lf 33538930286613) (lf 8486529190285791756334) (lf 33538930286613) (lf 33538930286613)) (node (lf 140202833862871) (lf 1022435873004388378) (lf 140202833862871) (lf 140202833862871)) (node (lf 208914994790492) (lf 855768601662275606) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 6107127827) (lf 1035930175722176517) (lf 6107127827) (lf 6107127827)) (node (lf 4765294659) (lf 1026938369496236086) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 1044959920468590648) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359007) (lf 792718200839471130) (lf 3359007) (lf 3359007))) (node (node (lf 88858040197222780681601030) (lf 1117018060839911524) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698504387) (lf 1080990361923141710) (lf 14698504387) (lf 14698504387)) (node (lf 925805) (lf 999895883695128588) (lf 925805) (lf 925805)) (node (lf 3342663) (lf 999917875270189088) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548899) (lf 3359067) (lf 90166127984676) (lf 548899)) (node (lf 7046897705) (lf 8043564137036567134252) (lf 7046897705) (lf 7046897705)) (node (lf 12322920481182758518798) (lf 9150666044325327929434) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8523735087) (lf 675618013457858574) (lf 8523735087) (lf 8523735087))) (node (node (lf 9597722763) (lf 3506559) (lf 999913478834225208) (lf 9597722763)) (node (lf 105015240155279) (lf 9372026947921477763116) (lf 105015240155279) (lf 105015240155279)) (node (lf 9076798002144061472918) (lf 1022399588717477908) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147479) (lf 7674521155976508391444) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 9060335668) (lf 1220629) (lf 1220629)) (node (lf 66524279119897) (lf 1116994970222805044) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101321425) (lf 1022408385884373028) (lf 15101321425) (lf 15101321425)) (node (lf 2089201) (lf 855775198732140566) (lf 2089201) (lf 2089201))) (node (node (lf 2214813711) (lf 131950455947342) (lf 2214813711) (lf 2214813711)) (node (lf 56630151028807) (lf 1144046255204073526) (lf 56630151028807) (lf 56630151028807)) (node (lf 108807751488355205487591464) (lf 16846143678) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3522861) (lf 8560027928508030550048) (lf 3522861) (lf 3522861)))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 8560081975002093977638) (lf 7158066364012550996100)) (node (lf 3020251147) (lf 1144008871808237612) (lf 3020251147) (lf 3020251147)) (node (lf 15101206673) (lf 9150666049822886068324) (lf 15101206673) (lf 15101206673)) (node (lf 13577312604388730732592) (lf 720654009731645454) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1187981) (lf 837764097751072812) (lf 122059749982268) (lf 1187981)) (node (lf 62125695688721) (lf 1116988373153005614) (lf 62125695688721) (lf 62125695688721)) (node (lf 136903762043081) (lf 1044959918052671508) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528440295481) (lf 7231862348601457147924) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 118207768879251) (lf 139646432870405) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015911276699) (lf 1026943867054456884) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859747) (lf 124807321796646) (lf 1859747) (lf 1859747)) (node (lf 3482023) (lf 972859988790181910) (lf 3482023) (lf 3482023))) (node (node (lf 1335331) (lf 1008926172358901850) (lf 1335331) (lf 1335331)) (node (lf 4899528773) (lf 9150566947541339553850) (lf 4899528773) (lf 4899528773)) (node (lf 9150666052578913616040) (lf 124809066020952) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3522871) (lf 855785095008026656) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1368199) (lf 3285391) (lf 104465416290352) (lf 1368199)) (node (lf 1417261) (lf 8855274919476792344620) (lf 1417261) (lf 1417261)) (node (lf 14564352197) (lf 1022418279878557708) (lf 14564352197) (lf 14564352197)) (node (lf 974931) (lf 792711603769704462) (lf 974931) (lf 974931))) (node (node (lf 5435957263) (lf 1080958476085460999) (lf 122060287754328) (lf 5435957263)) (node (lf 8855234388183685070992) (lf 8855401021365870575662) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12765561280206010400794) (lf 124804636835862) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 136905641238713) (lf 936830091722719252) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10268893333) (lf 126452897726518) (lf 10268893333) (lf 10268893333)) (node (lf 140200551866543) (lf 981886979388424246) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273252903) (lf 122057602654256) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162383) (lf 999913476552523798) (lf 3162383) (lf 3162383))) (node (node (lf 88255274378863047984037892) (lf 1080987063388209159) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012101) (lf 9372062984415078187066) (lf 15638012101) (lf 15638012101)) (node (lf 1941675) (lf 6051252709085342334988) (lf 1941675) (lf 1941675)) (node (lf 3547567) (lf 122058542678048) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646727) (lf 3506553) (lf 936845485690978352) (lf 1646727)) (node (lf 1062946280693907620) (lf 8412697176895033917484) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12618104419557713788998) (lf 1022408384407977998) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1859763) (lf 1044939576684904462) (lf 1859763) (lf 1859763))) (node (node (lf 14027202705) (lf 1026916381478387758) (lf 1044953867785830488) (lf 14027202705)) (node (lf 93091568025198314593337364) (lf 9372026949020989390894) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1144037465621479638) (lf 1022407286104293408) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1711431637323710524) (lf 999883789738131478) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14698111123) (lf 1080966174076698682) (lf 14698111123) (lf 14698111123)) (node (lf 8338874188302428700867) (lf 1026940568519524406) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755045) (lf 108858295500860) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522847) (lf 855785094605373466) (lf 3522847) (lf 3522847))) (node (node (lf 127005338427555) (lf 1080990361923141639) (lf 127005338427555) (lf 127005338427555)) (node (lf 13624713357) (lf 8855419057754612645974) (lf 13624713357) (lf 13624713357)) (node (lf 892973) (lf 972854491232043020) (lf 892973) (lf 892973)) (node (lf 3457359) (lf 1044957170078908448) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 972881984123240484) (lf 1335429)) (node (lf 15637749927) (lf 9150368781461153497132) (lf 15637749927) (lf 15637749927)) (node (lf 62127843434569) (lf 8855464099248444571744) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194287) (lf 7969669057857863204878) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476787339) (lf 9060335621) (lf 1044936275599786040) (lf 11476787339)) (node (lf 131404458746023) (lf 95662746533934) (lf 131404458746023) (lf 131404458746023)) (node (lf 66526426882121) (lf 1022408384810631188) (lf 66526426882121) (lf 66526426882121)) (node (lf 8523800631) (lf 6493974571253223391252) (lf 8523800631) (lf 8523800631))) (node (node (lf 1243022085866012676) (lf 119855827861556) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 11511308765289750265880) (lf 125351037091892) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123709622460577) (lf 124805576097828) (lf 123709622460577) (lf 123709622460577)) (node (lf 1974497) (lf 855780696290361366) (lf 1974497) (lf 1974497))) (node (node (lf 157232310468622) (lf 981902375571374166) (lf 157232310468622) (lf 157232310468622)) (node (lf 98530627489893313900199942) (lf 1026922976333381690) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803303) (lf 1022435875822960708) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457327) (lf 7969741125347505913888) (lf 3457327) (lf 3457327)))) (node (node (node (lf 565253) (lf 3457383) (lf 1044926379994873894) (lf 565253)) (node (lf 3959775267) (lf 981879282806997036) (lf 3959775267) (lf 3959775267)) (node (lf 6107619411) (lf 9372026979807314968678) (lf 6107619411) (lf 6107619411)) (node (lf 16175177937) (lf 7969714093854136991758) (lf 16175177937) (lf 16175177937))) (node (node (lf 3154255887) (lf 981879285692973100) (lf 1044953867785797692) (lf 3154255887)) (node (lf 11216124826914795094032) (lf 8043618181331607306286) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15101272217) (lf 1022407285433204758) (lf 15101272217) (lf 15101272217)) (node (lf 13872496543863466164280) (lf 8560027921910960783380) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 117657878806662) (lf 102263641554998) (lf 117657878806662) (lf 117657878806662)) (node (lf 1126004372998078618) (lf 1144037459110920244) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 107598678076773038304280612) (lf 124805710577702) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178761) (lf 936853186164686870) (lf 3178761) (lf 3178761))) (node (node (lf 11208532131) (lf 1035947770123173978) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 8855446063959214129210) (lf 5436416069) (lf 5436416069)) (node (lf 892971) (lf 15235530844) (lf 892971) (lf 892971)) (node (lf 3309881) (lf 8560118000500578123808) (lf 3309881) (lf 3309881)))) (node (node (node (lf 598023) (lf 3457393) (lf 972874282441343024) (lf 598023)) (node (lf 33538124898341) (lf 1008900880974069804) (lf 33538124898341) (lf 33538124898341)) (node (lf 14564237461) (lf 1022424876948422668) (lf 14564237461) (lf 14564237461)) (node (lf 679987) (lf 855785093800067086) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 1116987274648551468) (lf 8560181070686570725444) (lf 3288604689)) (node (lf 3959873587) (lf 8855419035764380090414) (lf 3959873587) (lf 3959873587)) (node (lf 1126021967331868826) (lf 1022405086678351898) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16711884985) (lf 1044916484390223892) (lf 16711884985) (lf 16711884985))) (node (node (lf 10805780629) (lf 139646903238710) (lf 10805780629) (lf 10805780629)) (node (lf 12819243169) (lf 1080966172666970166) (lf 12819243169) (lf 12819243169)) (node (lf 131407277777095) (lf 101161714024504) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178773) (lf 1044957169407819798) (lf 3178773) (lf 3178773))) (node (node (lf 8412490009117514285188) (lf 1144037459110920197) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8560262142083443769540) (lf 1117012562409111630) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958059) (lf 8560009903114404757516) (lf 1958059) (lf 1958059)) (node (lf 3260741) (lf 8560172043696106668064) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1253521) (lf 3375485) (lf 122057602596912) (lf 1253521)) (node (lf 1062946280693858444) (lf 8412724198492798189612) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122610110881991) (lf 124804099702798) (lf 122610110881991) (lf 122610110881991)) (node (lf 991349) (lf 8560181040999756775438) (lf 991349) (lf 991349))) (node (node (lf 1812111379) (lf 1080959577141149742) (lf 1812111379) (lf 1812111379)) (node (lf 31339772698647) (lf 123151745204276) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843297) (lf 1022418281220735008) (lf 1843297) (lf 1843297)) (node (lf 25636626550) (lf 7305631311597431685142) (lf 25636626550) (lf 25636626550))) (node (node (lf 981886983751221386) (lf 1144016568994218042) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1459221259480481796) (lf 1026943867054456886) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129454243913) (lf 118753900298300) (lf 62129454243913) (lf 62129454243913)) (node (lf 3326241) (lf 936853186433122330) (lf 3326241) (lf 3326241))) (node (node (lf 1035923583082487942) (lf 1144040758250029158) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15906414733) (lf 9371954913417183887446) (lf 15906414733) (lf 15906414733)) (node (lf 1941733) (lf 122058542514188) (lf 1941733) (lf 1941733)) (node (lf 3293521) (lf 7969786163542802956324) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 90119) (lf 3490135) (lf 7674674287159932289060) (lf 90119)) (node (lf 3825541159) (lf 1144046255808168048) (lf 3825541159) (lf 3825541159)) (node (lf 129755929673868) (lf 8855446081551400173658) (lf 129755929673868) (lf 129755929673868)) (node (lf 8523751535) (lf 7674512145478718750734) (lf 8523751535) (lf 8523751535))) (node (node (lf 1646761) (lf 3506557) (lf 1044936275599523896) (lf 1646761)) (node (lf 11142328842871013457934) (lf 8486529189186280128556) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 135804250415255) (lf 1022431474152505358) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852564533) (lf 999917874062229518) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161191059) (lf 1144009971924451374) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 102259816349748) (lf 1515577) (lf 1515577)) (node (lf 1585320401323098192) (lf 1022425977802244128) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 17114718431) (lf 8560009908611962896406) (lf 17114718431) (lf 17114718431))) (node (node (lf 87971266199692) (lf 123154228576334) (lf 87971266199692) (lf 87971266199692)) (node (lf 15369543875) (lf 1080989262411497526) (lf 15369543875) (lf 15369543875)) (node (lf 62129454227497) (lf 16846143548) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309861) (lf 122056126201882) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597575) (lf 3408225) (lf 8560226089090658467876) (lf 1597575)) (node (lf 15637815465) (lf 963864884029063212) (lf 15637815465) (lf 15637815465)) (node (lf 12396644407632502259728) (lf 9371981940512506298464) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1974385) (lf 855768601125404686) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 94561490010117) (lf 14899724348) (lf 1155085)) (node (lf 8781505959783715651726) (lf 1116988373152989230) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12691900403601495359512) (lf 124807321649172) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712130791) (lf 7305631310497920057364) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253525) (lf 126452897726516) (lf 1253525) (lf 1253525)) (node (lf 1531963) (lf 1080981565829988404) (lf 1531963) (lf 1531963)) (node (lf 827491) (lf 124805576359972) (lf 827491) (lf 827491)) (node (lf 3227907) (lf 7969822184643240591382) (lf 3227907) (lf 3227907))) (node (node (lf 6509830161) (lf 1080981567239487574) (lf 6509830161) (lf 6509830161)) (node (lf 127008023044291) (lf 8486466146488078221370) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835899593) (lf 124809469542470) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309873) (lf 855780696961450016) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1105927) (lf 3260777) (lf 7969930279830390702118) (lf 1105927)) (node (lf 11611234443) (lf 1144008871808253996) (lf 11611234443) (lf 11611234443)) (node (lf 1728707) (lf 1022398488668962828) (lf 1728707) (lf 1728707)) (node (lf 16174948529) (lf 7674584203072756809742) (lf 16174948529) (lf 16174948529))) (node (node (lf 79174434898054) (lf 1026915279751708677) (lf 108864402587718) (lf 79174434898054)) (node (lf 11879702673) (lf 9150422825756193669166) (lf 11879702673) (lf 11879702673)) (node (lf 51133398278219) (lf 124804636573718) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775456473) (lf 855785094202720276) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5972893719) (lf 119855693643830) (lf 5972893719) (lf 5972893719)) (node (lf 4094124085) (lf 1080990361923141684) (lf 4094124085) (lf 4094124085)) (node (lf 134705812644005) (lf 124806381404208) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326217) (lf 999906879482658838) (lf 3326217) (lf 3326217))) (node (node (lf 12013887651) (lf 1144034161046044762) (lf 12013887651) (lf 12013887651)) (node (lf 7047159881) (lf 9150611983537613340730) (lf 7047159881) (lf 7047159881)) (node (lf 811051) (lf 6493893502061884063756) (lf 811051) (lf 811051)) (node (lf 3506491) (lf 87967104729120) (lf 3506491) (lf 3506491)))) (node (node (node (lf 335897) (lf 3506547) (lf 972881984928546864) (lf 335897)) (node (lf 90673421238059478307651620) (lf 1144008871808450604) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 134154915823764) (lf 124809469067276) (lf 134154915823764) (lf 134154915823764)) (node (lf 2007219) (lf 78071500079118) (lf 2007219) (lf 2007219))) (node (node (lf 11879456911) (lf 95666571739182) (lf 8560262136579375169606) (lf 11879456911)) (node (lf 102266595197074) (lf 8855446057362144362542) (lf 102266595197074) (lf 102266595197074)) (node (lf 191321466445914) (lf 1022424877887946778) (lf 191321466445914) (lf 191321466445914)) (node (lf 2056379) (lf 8560226080294565445652) (lf 2056379) (lf 2056379))) (node (node (lf 14564139161) (lf 981886982408585274) (lf 14564139161) (lf 14564139161)) (node (lf 1515681) (lf 131948912164918) (lf 1515681) (lf 1515681)) (node (lf 9076870068535266394310) (lf 1022435875017654328) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326229) (lf 999887088541499418) (lf 3326229) (lf 3326229))) (node (node (lf 30239724216359) (lf 1080989263820882020) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663171) (lf 1035953265466703950) (lf 1663171) (lf 1663171)) (node (lf 9224444023323630321834) (lf 999890386136907788) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3227975) (lf 936836689597956128) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3277145) (lf 104464610983972) (lf 155659)) (node (lf 7046766629) (lf 783720896786710572) (lf 7046766629) (lf 7046766629)) (node (lf 43435743043599) (lf 8855464095949909688410) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449927759) (lf 5903633721598635327502) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812045835) (lf 3408255) (lf 1044939579503476792) (lf 1812045835)) (node (lf 97318524510351) (lf 8855473077860397006892) (lf 97318524510351) (lf 97318524510351)) (node (lf 8191327264458147414166) (lf 124809469083662) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 6789077440436839301140) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 102258474123271) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136297) (lf 1026922976333217844) (lf 66524279136297) (lf 66524279136297)) (node (lf 123710025179345) (lf 124809469231136) (lf 123710025179345) (lf 123710025179345)) (node (lf 17114800369) (lf 7674584207470803320854) (lf 17114800369) (lf 17114800369))) (node (node (lf 10335977612) (lf 126452763508814) (lf 10335977612) (lf 10335977612)) (node (lf 1876165) (lf 1117019159478976566) (lf 1876165) (lf 1876165)) (node (lf 66528037642281) (lf 124808529952848) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309863) (lf 7305649331493499338784) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3375461) (lf 6789194543922755797030) (lf 1335443)) (node (lf 3154485291) (lf 1035922479140732972) (lf 3154485291) (lf 3154485291)) (node (lf 15101206729) (lf 8855473108646722584676) (lf 15101206729) (lf 15101206729)) (node (lf 13577312605488510992432) (lf 999883789201260558) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1206988890464952324) (lf 94567060127788) (lf 1044943972181000252) (lf 1206988890464952324)) (node (lf 26941189365801) (lf 981880382318624814) (lf 26941189365801) (lf 26941189365801)) (node (lf 14564384969) (lf 1022435872601735188) (lf 14564384969) (lf 14564384969)) (node (lf 16577781975) (lf 8560009907512451268628) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691175955) (lf 136348368306228) (lf 3691175955) (lf 3691175955)) (node (lf 11584825526706189451290) (lf 1080983764853276724) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1876195) (lf 1022418281623388198) (lf 1876195) (lf 1876195)) (node (lf 3326211) (lf 882787994900594710) (lf 3326211) (lf 3326211))) (node (node (lf 1319057) (lf 1117010364392734806) (lf 1319057) (lf 1319057)) (node (lf 1035945575462789254) (lf 8412697184591615311930) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8855486620552901755048) (lf 124809469624400) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522869) (lf 999895885037305888) (lf 3522869) (lf 3522869)))) (node (node (node (lf 581639) (lf 3391851) (lf 7674674293757002055728) (lf 581639)) (node (lf 12550758563) (lf 8264979109117012951084) (lf 12550758563) (lf 12550758563)) (node (lf 14430134419) (lf 1022407284762116108) (lf 14430134419) (lf 14430134419)) (node (lf 958547) (lf 7674593210272011567118) (lf 958547) (lf 958547))) (node (node (lf 1140973581) (lf 1035922481221517356) (lf 122059750883408) (lf 1140973581)) (node (lf 16174686381) (lf 1035923578652573742) (lf 16174686381) (lf 16174686381)) (node (lf 1558296054712647754) (lf 1022425977131155478) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 16712114393) (lf 999900282278576148) (lf 16712114393) (lf 16712114393))) (node (node (lf 3825475609) (lf 123154362794038) (lf 3825475609) (lf 3825475609)) (node (lf 12819325103) (lf 1144046255204073524) (lf 12819325103) (lf 12819325103)) (node (lf 9003056068993060733092) (lf 1022431476434206768) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260685) (lf 999907978994302998) (lf 3260685) (lf 3260685))) (node (node (lf 29140078370853) (lf 1035951068523839584) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638012103) (lf 9371981919621785370682) (lf 15638012103) (lf 15638012103)) (node (lf 1941731) (lf 666609714691473420) (lf 1941731) (lf 1941731)) (node (lf 3277117) (lf 936853186835775520) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1187975) (lf 3424633) (lf 999906881227489328) (lf 1187975)) (node (lf 130304007577765) (lf 9150548925446248644652) (lf 130304007577765) (lf 130304007577765)) (node (lf 1761367) (lf 1022399588314824718) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 972881982646845454) (lf 2056419) (lf 2056419))) (node (node (lf 14026940557) (lf 963865986829303854) (lf 122059750080592) (lf 14026940557)) (node (lf 31339638464533) (lf 9371972905825460846638) (lf 31339638464533) (lf 31339638464533)) (node (lf 140202699612375) (lf 124804905271322) (lf 140202699612375) (lf 140202699612375)) (node (lf 208914994790460) (lf 7231817313704694988822) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 6107127819) (lf 1035930177802911802) (lf 6107127819) (lf 6107127819)) (node (lf 13356277955) (lf 1080981565829988406) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 12751495228) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408159) (lf 855780696558796826) (lf 3408159) (lf 3408159))) (node (node (lf 88859811084653856798556166) (lf 1117018060974129252) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698504331) (lf 1117019159478976590) (lf 14698504331) (lf 14698504331)) (node (lf 7584194605) (lf 999900281741705228) (lf 7584194605) (lf 7584194605)) (node (lf 3359055) (lf 8560262115688654241824) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 122056797028388) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 8264925065921484406828) (lf 11342766245) (lf 11342766245)) (node (lf 12322920480632667160590) (lf 9372026973210245202010) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7449731119) (lf 855766402102116366) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403029131) (lf 3539327) (lf 8560226100085774745656) (lf 10403029131)) (node (lf 105015105904807) (lf 9372062976718496792620) (lf 105015105904807) (lf 105015105904807)) (node (lf 9076798001593970114710) (lf 1022401787740766228) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147447) (lf 999881590580625428) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182836929063844724740) (lf 117656804573236) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11511025036863824265240) (lf 1144016568389681204) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123710025113761) (lf 1022413883442593828) (lf 123710025113761) (lf 123710025113761)) (node (lf 2089185) (lf 7674593214670058078230) (lf 2089185) (lf 2089185))) (node (node (lf 2214780943) (lf 136348368306254) (lf 2214780943) (lf 2214780943)) (node (lf 56630687899719) (lf 1144050653250650166) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506789404901) (lf 127558584090728) (lf 132506789404901) (lf 132506789404901)) (node (lf 3359023) (lf 6494001599448057430048) (lf 3359023) (lf 3359023)))) (node (node (node (lf 106501) (lf 3359079) (lf 8560118003799113007142) (lf 106501)) (node (lf 3154468899) (lf 837764092583657516) (lf 3154468899) (lf 3154468899)) (node (lf 16174948497) (lf 9372026978707803340900) (lf 16174948497) (lf 16174948497)) (node (lf 16175194345) (lf 855771899660337166) (lf 16175194345) (lf 16175194345))) (node (node (lf 11611021453) (lf 94566926106668) (lf 1044949469739221052) (lf 11611021453)) (node (lf 62125695672361) (lf 1144009971319881774) (lf 62125695672361) (lf 62125695672361)) (node (lf 136903762043033) (lf 1022401787874983958) (lf 136903762043033) (lf 136903762043033)) (node (lf 66528306077753) (lf 7674584206371291693076) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 83573018345606) (lf 139646903238708) (lf 83573018345606) (lf 83573018345606)) (node (lf 105015911211163) (lf 1035951066443415604) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876069) (lf 1022425978204897318) (lf 1876069) (lf 1876069)) (node (lf 3514795) (lf 82469546590230) (lf 3514795) (lf 3514795))) (node (node (lf 2617548835) (lf 1026940570734198874) (lf 2617548835) (lf 2617548835)) (node (lf 5436416071) (lf 9371927876426256826426) (lf 5436416071) (lf 5436416071)) (node (lf 909421) (lf 124809469689944) (lf 909421) (lf 909421)) (node (lf 3211577) (lf 7674674284960909033504) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1630343) (lf 3375473) (lf 882802288551755824) (lf 1630343)) (node (lf 26941055131685) (lf 9150422824656682041388) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564352149) (lf 76972458213388) (lf 14564352149) (lf 14564352149)) (node (lf 974899) (lf 855780695753490446) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 1080958477629521964) (lf 1044953873557291096) (lf 2214731789)) (node (lf 1466419) (lf 9150548926545760272430) (lf 1466419) (lf 1466419)) (node (lf 1558295504352788506) (lf 124809469149206) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 136905641107641) (lf 972858889278554132) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10805780631) (lf 131950321729590) (lf 10805780631) (lf 10805780631)) (node (lf 139650796044462) (lf 1008908577555300406) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563847118798918) (lf 124809469362224) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211535) (lf 972859989058846742) (lf 3211535) (lf 3211535))) (node (node (lf 88255274414891845003001860) (lf 1080987064931844192) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564335817) (lf 1008926169741606990) (lf 14564335817) (lf 14564335817)) (node (lf 1958115) (lf 6493974566855176880140) (lf 1958115) (lf 1958115)) (node (lf 3178821) (lf 1044939577892864032) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1187973) (lf 3539321) (lf 999913478297354288) (lf 1187973)) (node (lf 8707655931444491223180) (lf 8855419034664868462636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12618104419557713788950) (lf 1022413881966198798) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1728691) (lf 999906878945787918) (lf 1728691) (lf 1728691))) (node (node (lf 7674638256168252850316) (lf 1026916381612605486) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93091568007182266614972436) (lf 9372062977818008420398) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 139653010940122) (lf 1022408385615937568) (lf 139653010940122) (lf 139653010940122)) (node (lf 2089087) (lf 6493974572352735019030) (lf 2089087) (lf 2089087))) (node (node (lf 12550627467) (lf 1080966174210916410) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 1080983764853276726) (lf 1613893) (lf 1613893)) (node (lf 57731273498697) (lf 124807857881148) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211553) (lf 999900282681229338) (lf 3211553) (lf 3211553))) (node (node (lf 783718705347707014) (lf 1080990363466727526) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15906513093) (lf 9150566962934502342742) (lf 15906513093) (lf 15906513093)) (node (lf 16175177957) (lf 122055186415628) (lf 16175177957) (lf 16175177957)) (node (lf 3490127) (lf 8560036937906308562980) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 122058542710820) (lf 1597573)) (node (lf 11879653541) (lf 9371729710346070769708) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192783) (lf 9150612004428334268512) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718439) (lf 675618015605342222) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624270987) (lf 117656804573189) (lf 1044957171689521208) (lf 13624270987)) (node (lf 131403384938639) (lf 981880382318608430) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526426882073) (lf 1022413882368851988) (lf 66526426882073) (lf 66526426882073)) (node (lf 7986798679) (lf 6789122476433113088020) (lf 7986798679) (lf 7986798679))) (node (node (lf 1243022086067363844) (lf 123154228576308) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 11511308765289616048152) (lf 131948912164916) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101272225) (lf 124807321780260) (lf 15101272225) (lf 15101272225)) (node (lf 139654621692128) (lf 7674638250666331865110) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 157232310435854) (lf 1008923973201428566) (lf 157232310435854) (lf 157232310435854)) (node (lf 98531217785703672605851654) (lf 1035930175722340410) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404841) (lf 124809469526084) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522863) (lf 999890387479085088) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1155205) (lf 3506535) (lf 936853187238428710) (lf 1155205)) (node (lf 3959775243) (lf 1008900880973873196) (lf 3959775243) (lf 3959775243)) (node (lf 6107586627) (lf 9372063008604333998182) (lf 6107586627) (lf 6107586627)) (node (lf 16175177905) (lf 720654011879129102) (lf 16175177905) (lf 16175177905))) (node (node (lf 5301739535) (lf 1008900880973791237) (lf 14898921532) (lf 5301739535)) (node (lf 11216124826914660876304) (lf 8264979110216524578862) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16711885001) (lf 1022408384944848918) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466033208) (lf 855775198597922836) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1253401) (lf 8926117942) (lf 1253401) (lf 1253401)) (node (lf 1126004372998013082) (lf 1035953265466703924) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 107598678076771388835266596) (lf 124809469280294) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211529) (lf 972881983183716374) (lf 3211529) (lf 3211529))) (node (node (lf 11476967587) (lf 1080983766396960858) (lf 11476967587) (lf 11476967587)) (node (lf 5973286981) (lf 9150593969139103825978) (lf 5973286981) (lf 5973286981)) (node (lf 909411) (lf 16846143580) (lf 909411) (lf 909411)) (node (lf 3359035) (lf 104464342548512) (lf 3359035) (lf 3359035)))) (node (node (node (lf 598021) (lf 3482023) (lf 96763197751344) (lf 598021)) (node (lf 33538393350181) (lf 1026915279751987244) (lf 33538393350181) (lf 33538393350181)) (node (lf 16443449493) (lf 1022425976460066828) (lf 16443449493) (lf 16443449493)) (node (lf 13651122103079349665842) (lf 999900281875922958) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5436088337) (lf 1144008872278605868) (lf 8560226106682844512324) (lf 5436088337)) (node (lf 3691405347) (lf 9150566940944269787182) (lf 3691405347) (lf 3691405347)) (node (lf 1126021967331803290) (lf 1022407285701640218) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 136904835801273) (lf 122058542579732) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12416393365) (lf 139647037456438) (lf 12416393365) (lf 12416393365)) (node (lf 1564849) (lf 1116994970222805046) (lf 1564849) (lf 1564849)) (node (lf 135805324288199) (lf 124806918275128) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195157) (lf 6493974574551758274586) (lf 3195157) (lf 3195157))) (node (node (lf 1026913085091496068) (lf 1144037459580928096) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1663051) (lf 1144034160575987790) (lf 1663051) (lf 1663051)) (node (lf 1859787) (lf 738667308729532428) (lf 1859787) (lf 1859787)) (node (lf 3293509) (lf 7674737335355692335136) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1384593) (lf 3391869) (lf 104465953161272) (lf 1384593)) (node (lf 1433647) (lf 8486511174787770613804) (lf 1433647) (lf 1433647)) (node (lf 135804653084887) (lf 124807321600014) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121131109) (lf 7969930266636251168782) (lf 8121131109) (lf 8121131109))) (node (node (lf 1812127763) (lf 1116988374160179246) (lf 1812127763) (lf 1812127763)) (node (lf 11437512781245968695334) (lf 125351036895284) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 53332555800657) (lf 87967574491168) (lf 53332555800657) (lf 53332555800657)) (node (lf 25636626542) (lf 7674566193072293806102) (lf 25636626542) (lf 25636626542))) (node (node (lf 10805797013) (lf 117656804573262) (lf 10805797013) (lf 10805797013)) (node (lf 1459221259681832964) (lf 1080987063388209206) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 62129454243881) (lf 6644531260) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178789) (lf 972881983452151834) (lf 3178789) (lf 3178789))) (node (node (lf 1035923583015338118) (lf 1117024657037197317) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129756332376260) (lf 8855473100950141190230) (lf 129756332376260) (lf 129756332376260)) (node (lf 15906676909) (lf 999917873928011788) (lf 15906676909) (lf 15906676909)) (node (lf 3342673) (lf 999895885305741348) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 155655) (lf 3178841) (lf 828752497564123172) (lf 155655)) (node (lf 7046766631) (lf 1144050653720461432) (lf 7046766631) (lf 7046766631)) (node (lf 129756332327052) (lf 9150593986731289870426) (lf 129756332327052) (lf 129756332327052)) (node (lf 7584211023) (lf 666610816350584846) (lf 7584211023) (lf 7584211023))) (node (node (lf 7379454317793767374980) (lf 3539325) (lf 936853188446388280) (lf 7379454317793767374980)) (node (lf 11142328842871013425166) (lf 8855464070661142249516) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 122609976533143) (lf 1022435872199081998) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114405) (lf 122055320895502) (lf 16712114405) (lf 16712114405))) (node (node (lf 10403111059) (lf 9060139060) (lf 10403111059) (lf 10403111059)) (node (lf 31339772813353) (lf 963872580610506804) (lf 31339772813353) (lf 31339772813353)) (node (lf 1585320401323098144) (lf 1022431475360464928) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 17114718399) (lf 6789140491931134230550) (lf 17114718399) (lf 17114718399))) (node (node (lf 87971266199692) (lf 123154362794062) (lf 87971266199692) (lf 87971266199692)) (node (lf 1646789) (lf 1117018059967332406) (lf 1646789) (lf 1646789)) (node (lf 66527500738633) (lf 127550328954940) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162407) (lf 6789140497428692369440) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204363) (lf 3440993) (lf 999917875538624548) (lf 1204363)) (node (lf 15637881001) (lf 981879282806980652) (lf 15637881001) (lf 15637881001)) (node (lf 12396716465226540187664) (lf 9150666047623862812768) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 62129722499121) (lf 7231817309306648477710) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9887652990688889487364) (lf 94566925893676) (lf 127556100358204) (lf 9887652990688889487364)) (node (lf 8781505959783715618958) (lf 1144009971319865390) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103972048137830297584074776) (lf 1022424877485293588) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712130775) (lf 7674566191972782178324) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 131950321729588) (lf 1237015) (lf 1237015)) (node (lf 1414163272303001642) (lf 1117010363385823284) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 843875) (lf 124809469263908) (lf 843875) (lf 843875)) (node (lf 3260675) (lf 999900282412793878) (lf 3260675) (lf 3260675))) (node (node (lf 1297089471455625232) (lf 1080981567373705302) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 963880284776317062) (lf 8855401027962940342330) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835899561) (lf 1044959921408114758) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326257) (lf 7674638256163890004000) (lf 3326257) (lf 3326257)))) (node (node (node (lf 122887) (lf 3309929) (lf 999913477626265638) (lf 122887)) (node (lf 11745452195) (lf 837764093925867564) (lf 11745452195) (lf 11745452195)) (node (lf 1728659) (lf 1022399588180606988) (lf 1728659) (lf 1728659)) (node (lf 8892402629997261095088) (lf 738668410388643854) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 95667176464518) (lf 1026915281966759980) (lf 122059079794758) (lf 95667176464518)) (node (lf 16174686383) (lf 9371783754641110941742) (lf 16174686383) (lf 16174686383)) (node (lf 51133398278171) (lf 137998776107030) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775456441) (lf 7674674278363839266836) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214797333) (lf 119855827861558) (lf 2214797333) (lf 2214797333)) (node (lf 4094124077) (lf 1117019159478976564) (lf 4094124077) (lf 4094124077)) (node (lf 128108474179749) (lf 138000520937520) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178765) (lf 7674737329858134196246) (lf 3178765) (lf 3178765))) (node (node (lf 8338730055520019054755) (lf 1144034161180262490) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512069) (lf 9371972912422530613306) (lf 13490512069) (lf 13490512069)) (node (lf 614443) (lf 639588116927201292) (lf 614443) (lf 614443)) (node (lf 3522875) (lf 122056528592928) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598041) (lf 3252619) (lf 104465416552496) (lf 598041)) (node (lf 90673421184014633310388236) (lf 8265105209906579554348) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1098997070428668052) (lf 138003608600588) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2023651) (lf 122055320633358) (lf 2023651) (lf 2023651))) (node (node (lf 14026940559) (lf 95666571755566) (lf 122059078991942) (lf 14026940559)) (node (lf 33538930286643) (lf 9150593962542034059310) (lf 33538930286643) (lf 33538930286643)) (node (lf 123710025195735) (lf 1022425977399590938) (lf 123710025195735) (lf 123710025195735)) (node (lf 7852630109) (lf 6493947550754970746902) (lf 7852630109) (lf 7852630109))) (node (node (lf 7969822190145161576596) (lf 1008908580172857402) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1450145) (lf 136347495546934) (lf 1450145) (lf 1450145)) (node (lf 9076870068535266394278) (lf 124806918537272) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162391) (lf 855775199000576026) (lf 3162391) (lf 3162391))) (node (node (lf 30239724199971) (lf 1080989262411497479) (lf 30239724199971) (lf 30239724199971)) (node (lf 1794251) (lf 1117018059967332430) (lf 1794251) (lf 1794251)) (node (lf 1941613) (lf 792710504258076684) (lf 1941613) (lf 1941613)) (node (lf 3260743) (lf 999913477223612448) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286731) (lf 3293529) (lf 936838887815741476) (lf 286731)) (node (lf 3825606697) (lf 6862972516317008347180) (lf 3825606697) (lf 3825606697)) (node (lf 12322920481182758551622) (lf 9150612001129799385178) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449927727) (lf 6124994650483552600078) (lf 7449927727) (lf 7449927727))) (node (node (lf 5033271307) (lf 3441023) (lf 999907981276004408) (lf 5033271307)) (node (lf 105015240155303) (lf 9371981911925203976236) (lf 105015240155303) (lf 105015240155303)) (node (lf 9076798002144061571222) (lf 138003608616974) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523817079) (lf 675621311992741908) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161240211) (lf 102263641554996) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136281) (lf 1035930175722176564) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101321433) (lf 138003608764448) (lf 15101321433) (lf 15101321433)) (node (lf 17114800353) (lf 999889287296352278) (lf 17114800353) (lf 17114800353))) (node (node (lf 10738630796) (lf 126452897726542) (lf 10738630796) (lf 10738630796)) (node (lf 1630279) (lf 1144040757645852726) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 124809066823768) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326247) (lf 7674584212968361459744) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3391845) (lf 792724797909237798) (lf 1597587)) (node (lf 3020251171) (lf 1080958476085526572) (lf 3020251171) (lf 3020251171)) (node (lf 16174948553) (lf 9150621013826612281444) (lf 16174948553) (lf 16174948553)) (node (lf 13577312605488510795824) (lf 6125039686479826386958) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1155211) (lf 837764092583575557) (lf 972891874627551292) (lf 1155211)) (node (lf 62125695688749) (lf 1008901980485500974) (lf 62125695688749) (lf 62125695688749)) (node (lf 16711885015) (lf 124804502618132) (lf 16711885015) (lf 16711885015)) (node (lf 1144050661371723990) (lf 738671706776043540) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 5838921751) (lf 136347495333895) (lf 5838921751) (lf 5838921751)) (node (lf 1414162721943142426) (lf 1117012562409111604) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1892579) (lf 91266109374502) (lf 1892579) (lf 1892579)) (node (lf 3416479) (lf 891795194289553430) (lf 3416479) (lf 3416479))) (node (node (lf 15100813457) (lf 1144031962022789206) (lf 15100813457) (lf 15100813457)) (node (lf 1035945575395639430) (lf 8486484160886587736122) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9150634525732254580904) (lf 138003609157712) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3408183) (lf 8560081971703559094304) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1171591) (lf 3457387) (lf 999900284157624368) (lf 1171591)) (node (lf 12550758539) (lf 8412553061706957799468) (lf 12550758539) (lf 12550758539)) (node (lf 14698569923) (lf 1022408384273760268) (lf 14698569923) (lf 14698569923)) (node (lf 958515) (lf 747675609643401230) (lf 958515) (lf 958515))) (node (node (lf 2214731791) (lf 1035922481355735084) (lf 1044949475510779984) (lf 2214731791)) (node (lf 16174686377) (lf 1116988373153202222) (lf 16174686377) (lf 16174686377)) (node (lf 1558296054712647706) (lf 1022431474689376278) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 16712114361) (lf 8560117993903508357140) (lf 16712114361) (lf 16712114361))) (node (node (lf 5972959257) (lf 125353251864630) (lf 5972959257) (lf 5972959257)) (node (lf 17114325179) (lf 1144050653250650164) (lf 17114325179) (lf 17114325179)) (node (lf 9003074083391570215076) (lf 1022435874480783408) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293453) (lf 7969930271034297679894) (lf 3293453) (lf 3293453))) (node (node (lf 55528894341157) (lf 1035951068658057312) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399365) (lf 9150666026733141884986) (lf 14027399365) (lf 14027399365)) (node (lf 2056429) (lf 675616913946230796) (lf 2056429) (lf 2056429)) (node (lf 3309885) (lf 972881983854805024) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1253511) (lf 3449251) (lf 999907980739133488) (lf 1253511)) (node (lf 130304007577741) (lf 9371909854331165917228) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106488855) (lf 1022405085873045518) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056371) (lf 104463134851086) (lf 2056371) (lf 2056371))) (node (node (lf 11879587985) (lf 981880385338818606) (lf 1044949469739319376) (lf 11879587985)) (node (lf 33538661720085) (lf 9371981913024715604014) (lf 33538661720085) (lf 33538661720085)) (node (lf 1144037465621479638) (lf 138003608715290) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 208914994659388) (lf 7305604289999667413014) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 6107389979) (lf 1035930175722176519) (lf 6107389979) (lf 6107389979)) (node (lf 13624729795) (lf 1117010363385823286) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 15235268668) (lf 1908841) (lf 1908841)) (node (lf 3440927) (lf 7674638252865355120666) (lf 3440927) (lf 3440927))) (node (node (lf 88859811120682653817520134) (lf 1144039658604183652) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027415749) (lf 1117024657037197390) (lf 14027415749) (lf 14027415749)) (node (lf 893029) (lf 104463000371212) (lf 893029) (lf 893029)) (node (lf 3408207) (lf 122056528855072) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 1044925280483246116) (lf 1138821)) (node (lf 11879653543) (lf 8412499018511429255212) (lf 11879653543) (lf 11879653543)) (node (lf 1712209) (lf 9372063002007264231514) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 7305586271203111387150) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476770955) (lf 94567060045829) (lf 999917876880801848) (lf 11476770955)) (node (lf 105015105904783) (lf 95661135921198) (lf 105015105904783) (lf 105015105904783)) (node (lf 1777753) (lf 1022405086275698708) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 999883789603913748) (lf 8523800679) (lf 8523800679))) (node (node (lf 1243006692703223812) (lf 119855693643828) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11511308765289750364184) (lf 119852807864372) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 15101321377) (lf 1022418281489170468) (lf 15101321377) (lf 15101321377)) (node (lf 2040049) (lf 999890386807996438) (lf 2040049) (lf 2040049))) (node (node (lf 1812127759) (lf 136348502523982) (lf 1812127759) (lf 1812127759)) (node (lf 47834057990211) (lf 981886979388588090) (lf 47834057990211) (lf 47834057990211)) (node (lf 136904835916005) (lf 1022425980218163268) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408175) (lf 7305658338692754096160) (lf 3408175) (lf 3408175)))) (node (node (node (lf 172037) (lf 3408231) (lf 104464745201702) (lf 172037)) (node (lf 3959808043) (lf 94563234922540) (lf 3959808043) (lf 3959808043)) (node (lf 1080987069898621072) (lf 9372063007504822370404) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16175194321) (lf 7305631307199385174030) (lf 16175194321) (lf 16175194321))) (node (node (lf 1417357) (lf 94567060324396) (lf 118753430536252) (lf 1417357)) (node (lf 62125695672337) (lf 837765193437495342) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101272265) (lf 720658410395402262) (lf 15101272265) (lf 15101272265)) (node (lf 66527500640313) (lf 738671708923527188) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 963853893275631750) (lf 139646432870407) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 102816351084699) (lf 1080987063388209204) (lf 102816351084699) (lf 102816351084699)) (node (lf 57731139018789) (lf 1022431475763118118) (lf 57731139018789) (lf 57731139018789)) (node (lf 3547567) (lf 122055857504278) (lf 3547567) (lf 3547567))) (node (node (lf 2885984291) (lf 1026940570868416602) (lf 2885984291) (lf 2885984291)) (node (lf 5973286983) (lf 8412724206189379584058) (lf 5973286983) (lf 5973286983)) (node (lf 893027) (lf 138003609223256) (lf 893027) (lf 893027)) (node (lf 3227961) (lf 7969822190140798730272) (lf 3227961) (lf 3227961)))) (node (node (node (lf 139271) (lf 3408241) (lf 891809487940714544) (lf 139271)) (node (lf 33538393350187) (lf 9371783753541599313964) (lf 33538393350187) (lf 33538393350187)) (node (lf 14161584277) (lf 124803965485068) (lf 14161584277) (lf 14161584277)) (node (lf 811091) (lf 7674638246268285353998) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 1116987273641295877) (lf 14899724380) (lf 3288473613)) (node (lf 3691421747) (lf 8265123225404600696878) (lf 3691421747) (lf 3691421747)) (node (lf 122610245001371) (lf 138003608682518) (lf 122610245001371) (lf 122610245001371)) (node (lf 16712016089) (lf 81370034962452) (lf 16712016089) (lf 16712016089))) (node (node (lf 12416393367) (lf 131950455947318) (lf 12416393367) (lf 12416393367)) (node (lf 12819308705) (lf 1026922976333217846) (lf 12819308705) (lf 12819308705)) (node (lf 108203214782563847118798886) (lf 138003608895536) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244303) (lf 999917874599100438) (lf 3244303) (lf 3244303))) (node (node (lf 125905692565667) (lf 1117015861816655968) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638077641) (lf 1026940568519524430) (lf 15638077641) (lf 15638077641)) (node (lf 2056431) (lf 855771899526119436) (lf 2056431) (lf 2056431)) (node (lf 3195205) (lf 7674728328156437577760) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1253509) (lf 3187075) (lf 972874282710007856) (lf 1253509)) (node (lf 1062946280693907596) (lf 9150566939844758159404) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12618104419007622332438) (lf 1022418280012775438) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9224480056518695862450) (lf 8560172033800502018062) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1204243) (lf 1035923580867362862) (lf 1204243) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 102258474139700) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 139653010940118) (lf 792721501991600160) (lf 139653010940118) (lf 139653010940118)) (node (lf 210015244697710) (lf 6789122477532624715798) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 14698111115) (lf 1116994971229945914) (lf 14698111115) (lf 14698111115)) (node (lf 1459205866317692932) (lf 1117012562409111606) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 57731273498665) (lf 114355853721660) (lf 57731273498665) (lf 57731273498665)) (node (lf 3244321) (lf 104463939895322) (lf 3244321) (lf 3244321))) (node (node (lf 8486285992611741450374) (lf 1117019160485757030) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027366541) (lf 8855446079352376918102) (lf 14027366541) (lf 14027366541)) (node (lf 1974509) (lf 1044912086343712780) (lf 1974509) (lf 1974509)) (node (lf 3539279) (lf 6789194542823244169252) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1138823) (lf 3277149) (lf 1044939578161299492) (lf 1138823)) (node (lf 12416524453) (lf 94561624293420) (lf 12416524453) (lf 12416524453)) (node (lf 53331750412305) (lf 9371972933313251541088) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911023) (lf 999881590177972238) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 119855827861509) (lf 114361960628284) (lf 11476885643)) (node (lf 7010555477762724118670) (lf 1008901980485484590) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 66526963769417) (lf 1022418280415428628) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986798647) (lf 720657308266528788) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268876947) (lf 123154362794036) (lf 10268876947) (lf 10268876947)) (node (lf 16711622825) (lf 136347495546932) (lf 16711622825) (lf 16711622825)) (node (lf 15101206689) (lf 1022425978070679588) (lf 15101206689) (lf 15101206689)) (node (lf 3162371) (lf 999895884366217238) (lf 3162371) (lf 3162371))) (node (node (lf 157231907782670) (lf 1008923973335646294) (lf 157231907782670) (lf 157231907782670)) (node (lf 98531217821732469624815622) (lf 1080966172667134010) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803301) (lf 1022431477910601798) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211569) (lf 8560036935707285307424) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1220741) (lf 3178857) (lf 104464745463846) (lf 1220741)) (node (lf 11745468587) (lf 1026915279751790636) (lf 11745468587) (lf 11745468587)) (node (lf 6107586579) (lf 9372063014101892137072) (lf 6107586579) (lf 6107586579)) (node (lf 16175145169) (lf 999887087736193038) (lf 16175145169) (lf 16175145169))) (node (node (lf 5301985295) (lf 1008900883457245228) (lf 127550328897596) (lf 5301985295)) (node (lf 11879702701) (lf 8412553062806469427246) (lf 11879702701) (lf 11879702701)) (node (lf 16711884953) (lf 1022413882503069718) (lf 16711884953) (lf 16711884953)) (node (lf 16712130793) (lf 792714902304587796) (lf 16712130793) (lf 16712130793))) (node (node (lf 1677910037) (lf 9060335670) (lf 1677910037) (lf 1677910037)) (node (lf 1126002723126591642) (lf 1080989262411497524) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 130307766132933) (lf 1044959919260631078) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227913) (lf 104463671722006) (lf 3227913) (lf 3227913))) (node (node (lf 12013838499) (lf 1117012563281772634) (lf 12013838499) (lf 12013838499)) (node (lf 7047028805) (lf 9371954898024021098554) (lf 7047028805) (lf 7047028805)) (node (lf 909387) (lf 127558583386204) (lf 909387) (lf 909387)) (node (lf 3391803) (lf 891800691847692320) (lf 3391803) (lf 3391803)))) (node (node (node (lf 204817) (lf 3391859) (lf 122057602334768) (lf 204817)) (node (lf 26941055082509) (lf 1035922479140945964) (lf 26941055082509) (lf 26941055082509)) (node (lf 16443285653) (lf 1022431474018287628) (lf 16443285653) (lf 16443285653)) (node (lf 2023669) (lf 8560117990604973473806) (lf 2023669) (lf 2023669))) (node (node (lf 5436219409) (lf 1144008872412823596) (lf 122058944774212) (lf 5436219409)) (node (lf 3691405331) (lf 9371927869829187059758) (lf 3691405331) (lf 3691405331)) (node (lf 1126020317460381850) (lf 1022413882771505178) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9187586568371679461560) (lf 1044939577087557652) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14563877013) (lf 102263641718842) (lf 14563877013) (lf 14563877013)) (node (lf 1564833) (lf 1144016568389681206) (lf 1564833) (lf 1564833)) (node (lf 135805324288167) (lf 124807321944120) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227925) (lf 855771900465643546) (lf 3227925) (lf 3227925))) (node (node (lf 1026915284114751620) (lf 1144037459110920199) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107553867) (lf 1080987063388209230) (lf 6107553867) (lf 6107553867)) (node (lf 1859755) (lf 7674584201973245181964) (lf 1859755) (lf 1859755)) (node (lf 3342661) (lf 891800693324169248) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646737) (lf 3416479) (lf 936849882932019256) (lf 1646737)) (node (lf 26941189349391) (lf 8855446056262632734764) (lf 26941189349391) (lf 26941189349391)) (node (lf 122610110881943) (lf 138001461133326) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121131061) (lf 936826793993306126) (lf 8121131061) (lf 8121131061))) (node (node (lf 10134659219) (lf 1144009971319816197) (lf 10134659219) (lf 10134659219)) (node (lf 11437512781245968695318) (lf 131948911968308) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 53332555800609) (lf 124805307662368) (lf 53332555800609) (lf 53332555800609)) (node (lf 210015244697710) (lf 7969714098252183502870) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 10805797005) (lf 119855693643854) (lf 10805797005) (lf 10805797005)) (node (lf 13490495683) (lf 1117015860944044086) (lf 13490495683) (lf 13490495683)) (node (lf 66527500755017) (lf 15234465852) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195173) (lf 122058542628890) (lf 3195173) (lf 3195173))) (node (node (lf 1384489) (lf 1117024657909678192) (lf 1384489) (lf 1384489)) (node (lf 114362766885004) (lf 9150666042126304673878) (lf 114362766885004) (lf 114362766885004)) (node (lf 1941677) (lf 5903624714399380570126) (lf 1941677) (lf 1941677)) (node (lf 3408215) (lf 8560081973902582349860) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 286727) (lf 3211609) (lf 999900283352317988) (lf 286727)) (node (lf 3288670245) (lf 1144050653854679160) (lf 3288670245) (lf 3288670245)) (node (lf 44535523139599) (lf 9371954915616207143002) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584210991) (lf 999880490666328078) (lf 7584210991) (lf 7584210991))) (node (node (lf 1138699) (lf 3359103) (lf 104465953423416) (lf 1138699)) (node (lf 11142328842320922066958) (lf 9150611975841031946284) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 135804653068439) (lf 124804099964942) (lf 135804653068439) (lf 135804653068439)) (node (lf 2040053) (lf 1044957168870948878) (lf 2040053) (lf 2040053))) (node (node (lf 12013723795) (lf 102258474123269) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813337) (lf 981886979388424244) (lf 31339772813337) (lf 31339772813337)) (node (lf 1585320401323032608) (lf 1022435873407041568) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 17114587327) (lf 738672806287671318) (lf 17114587327) (lf 17114587327))) (node (node (lf 10738679956) (lf 125353251864654) (lf 10738679956) (lf 10738679956)) (node (lf 15369576645) (lf 1144039658134208566) (lf 15369576645) (lf 15369576645)) (node (lf 66527500738601) (lf 127558583386172) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211559) (lf 738678303845810208) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335435) (lf 3490145) (lf 122056797290532) (lf 1335435)) (node (lf 8560118009301034123428) (lf 1008900880973856812) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 101553901350691461298454544) (lf 9372026976508780085344) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129454063665) (lf 7305604285601620901902) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1206973497100812292) (lf 94561490010119) (lf 936857579513495612) (lf 1206973497100812292)) (node (lf 8781505959233624260750) (lf 837765192095285294) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12691900407449987383320) (lf 1022425976996937748) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 17114783975) (lf 7969714097152671875092) (lf 17114783975) (lf 17114783975))) (node (node (lf 3691192343) (lf 131950455947316) (lf 3691192343) (lf 3691192343)) (node (lf 1414163272303001626) (lf 1008926169741606964) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 811075) (lf 1044959919126413348) (lf 811075) (lf 811075)) (node (lf 3293443) (lf 8560117995003019984918) (lf 3293443) (lf 3293443))) (node (node (lf 1319065) (lf 1117010363385823237) (lf 1319065) (lf 1319065)) (node (lf 1035937878814244998) (lf 9150548933142830039098) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9150666052579048063176) (lf 1022435876628267088) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3424565) (lf 7969786161343779700768) (lf 3424565) (lf 3424565)))) (node (node (node (lf 188423) (lf 3342697) (lf 122056931508262) (lf 188423)) (node (lf 12550791339) (lf 7896044227642150830124) (lf 12550791339) (lf 12550791339)) (node (lf 14698602707) (lf 1022401787203895308) (lf 14698602707) (lf 14698602707)) (node (lf 974965) (lf 999889286759481358) (lf 974965) (lf 974965))) (node (node (lf 95667109314694) (lf 1026915279751708679) (lf 972891881472720976) (lf 95667109314694)) (node (lf 11879686313) (lf 981880382318821422) (lf 11879686313) (lf 11879686313)) (node (lf 51133398212635) (lf 124807321665558) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775325369) (lf 7969822183543728963604) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3825410069) (lf 123154228576310) (lf 3825410069) (lf 3825410069)) (node (lf 4094074925) (lf 1144040757645852724) (lf 4094074925) (lf 4094074925)) (node (lf 9003074085041039229124) (lf 124807321878576) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195149) (lf 7969885235038023893014) (lf 3195149) (lf 3195149))) (node (node (lf 1351717) (lf 1026943869269082208) (lf 1351717) (lf 1351717)) (node (lf 14027399367) (lf 8855473085556978401338) (lf 14027399367) (lf 14027399367)) (node (lf 13355938164704931299370) (lf 855762003921321996) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3195197) (lf 1044923081459990560) (lf 3195197) (lf 3195197)))) (node (node (node (lf 598057) (lf 3375481) (lf 122058542809136) (lf 598057)) (node (lf 90673421238057828838834188) (lf 8412679162496524402732) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 134154513055892) (lf 1044959917515800588) (lf 134154513055892) (lf 134154513055892)) (node (lf 2023635) (lf 1044913185855340558) (lf 2023635) (lf 2023635))) (node (node (lf 10805715085) (lf 95666437734446) (lf 999917878491414608) (lf 10805715085)) (node (lf 33538930286629) (lf 9371954891426951331886) (lf 33538930286629) (lf 33538930286629)) (node (lf 140202833862875) (lf 1022431474957811738) (lf 140202833862875) (lf 140202833862875)) (node (lf 7315628093) (lf 693636810013884438) (lf 7315628093) (lf 7315628093))) (node (node (lf 1269787) (lf 1026922978682372154) (lf 1269787) (lf 1269787)) (node (lf 104465954111648) (lf 1008923970718318646) (lf 104465954111648) (lf 104465954111648)) (node (lf 8781695141208057757862) (lf 138003608961080) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3277079) (lf 999890387076431898) (lf 3277079) (lf 3277079))) (node (node (lf 56628540203047) (lf 1080989263955099748) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663115) (lf 1144039658134208590) (lf 1663115) (lf 1663115)) (node (lf 7584194661) (lf 7969786150348663422988) (lf 7584194661) (lf 7584194661)) (node (lf 3293511) (lf 8560226086891635212320) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548875) (lf 3342681) (lf 972867685371576356) (lf 548875)) (node (lf 7046832169) (lf 7895990184446622285868) (lf 7046832169) (lf 7046832169)) (node (lf 12322920481182758551566) (lf 9150621008329054142554) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523735119) (lf 6493929531958414721038) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812062219) (lf 3473791) (lf 8560181064089500958776) (lf 1812062219)) (node (lf 97318524477583) (lf 9150666019036560490540) (lf 97318524477583) (lf 97318524477583)) (node (lf 9076770979996205891734) (lf 1044959917650018318) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147495) (lf 855766402504769556) (lf 8121147495) (lf 8121147495))) (node (node (lf 7748434236364146507923) (lf 8926117940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279119913) (lf 1080966172666970164) (lf 66524279119913) (lf 66524279119913)) (node (lf 123710025179297) (lf 1044959918857977888) (lf 123710025179297) (lf 123710025179297)) (node (lf 2089209) (lf 747680005542428694) (lf 2089209) (lf 2089209))) (node (node (lf 2214813719) (lf 131950321729614) (lf 2214813719) (lf 2214813719)) (node (lf 47834058006599) (lf 1117024657037197366) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751456828358694338600) (lf 14899724387) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457325) (lf 999889287967440928) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597603) (lf 3424613) (lf 999895885439959078) (lf 1597603)) (node (lf 3959791659) (lf 1116987273641361452) (lf 3959791659) (lf 3959791659)) (node (lf 16175079633) (lf 9371981942711529554020) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488242360368) (lf 6493974567954688507918) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11610988683) (lf 837764092583575559) (lf 114355383959612) (lf 11610988683)) (node (lf 62125695688745) (lf 1026916379263418414) (lf 62125695688745) (lf 62125695688745)) (node (lf 14564384921) (lf 124809469132820) (lf 14564384921) (lf 14564384921)) (node (lf 2039929) (lf 855774099086278676) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546404981246148614) (lf 136348502523956) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015911276715) (lf 1144034160575987764) (lf 105015911276715) (lf 105015911276715)) (node (lf 1859779) (lf 124805710315558) (lf 1859779) (lf 1859779)) (node (lf 3449251) (lf 936831191234347030) (lf 3449251) (lf 3449251))) (node (node (lf 1843361) (lf 1144031962157006934) (lf 1843361) (lf 1843361)) (node (lf 1646665) (lf 8855419042361449857082) (lf 1646665) (lf 1646665)) (node (lf 9150666052579047833768) (lf 1044959922079203408) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3424567) (lf 828750296393383968) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1237127) (lf 3539307) (lf 8560118009296671146032) (lf 1237127)) (node (lf 6862972516324592599178) (lf 8486340038001930223660) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698569875) (lf 1022413881831981068) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 999890386271125518) (lf 974947) (lf 974947))) (node (node (lf 3288473615) (lf 1080958477495304236) (lf 118760007237720) (lf 3288473615)) (node (lf 16174686353) (lf 1144009971320078382) (lf 16174686353) (lf 16174686353)) (node (lf 1558296054712582170) (lf 1022435872735952918) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 136905641238745) (lf 104463537242132) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5973155865) (lf 125353386082358) (lf 5973155865) (lf 5973155865)) (node (lf 17114325167) (lf 102259816349750) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 124806381666352) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 936831192039817238) (lf 3326221) (lf 3326221))) (node (node (lf 88253503491431971867082756) (lf 1080987064797626464) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564270277) (lf 9372026955618059157562) (lf 14564270277) (lf 14564270277)) (node (lf 1941707) (lf 999881590043754508) (lf 1941707) (lf 1941707)) (node (lf 3350935) (lf 104464342810656) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384583) (lf 3473785) (lf 7969930285327948841008) (lf 1384583)) (node (lf 792728653582860428) (lf 8265123224305089069100) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 47834326425623) (lf 1022407284896333838) (lf 47834326425623) (lf 47834326425623)) (node (lf 1859795) (lf 122058542530574) (lf 1859795) (lf 1859795))) (node (node (lf 14027071633) (lf 1008901983103090734) (lf 122060286951512) (lf 14027071633)) (node (lf 93091568025198314593337380) (lf 9150666020136072118318) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123160269373654) (lf 1044959918455324698) (lf 123160269373654) (lf 123160269373654)) (node (lf 208914457788476) (lf 693636812161368086) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 12550627475) (lf 1035930177937129530) (lf 12550627475) (lf 12550627475)) (node (lf 14161600707) (lf 1008926169741606966) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 107758783856700) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490079) (lf 999895884634652698) (lf 3490079) (lf 3490079))) (node (node (lf 127005338443943) (lf 1144039658738401380) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027415693) (lf 1144046255204073550) (lf 14027415693) (lf 14027415693)) (node (lf 7315693613) (lf 936825693676208140) (lf 7315693613) (lf 7315693613)) (node (lf 3440975) (lf 1044923081460252704) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 936853187104210980) (lf 1204357)) (node (lf 12416524455) (lf 8855220876281263800364) (lf 12416524455) (lf 12416524455)) (node (lf 53331750412361) (lf 8486529217773582450784) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114734831) (lf 7674521152677973508110) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403045515) (lf 9060122629) (lf 122058139467832) (lf 10403045515)) (node (lf 105015105872015) (lf 837765192095268910) (lf 105015105872015) (lf 105015105872015)) (node (lf 66526963769431) (lf 1022407285298987028) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800663) (lf 6051252713483388846100) (lf 8523800663) (lf 8523800663))) (node (node (lf 10182836929063844724740) (lf 119852807651335) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94300641405253634983526424) (lf 123151745400884) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 15101272273) (lf 90166597746724) (lf 15101272273) (lf 15101272273)) (node (lf 2040033) (lf 792716001816215574) (lf 2040033) (lf 2040033))) (node (node (lf 157232310468630) (lf 139647037456462) (lf 157232310468630) (lf 157232310468630)) (node (lf 56630687948871) (lf 1008908577555464250) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608659657) (lf 1022431477776384068) (lf 128108608659657) (lf 128108608659657)) (node (lf 3440943) (lf 7674593220167616217120) (lf 3440943) (lf 3440943)))) (node (node (node (lf 303109) (lf 3424615) (lf 122056931246118) (lf 303109)) (node (lf 3154468875) (lf 963864884029079596) (lf 3154468875) (lf 3154468875)) (node (lf 1728595) (lf 9150666050922397696102) (lf 1728595) (lf 1728595)) (node (lf 16175194289) (lf 7674566188674247294990) (lf 16175194289) (lf 16175194289))) (node (node (lf 1171471) (lf 963864887317676076) (lf 122060286918716) (lf 1171471)) (node (lf 11215841098488869093392) (lf 7896044228741662457902) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711950553) (lf 1022405086409916438) (lf 16711950553) (lf 16711950553)) (node (lf 13872496543863466164312) (lf 999889287162134548) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 117657945956486) (lf 139647037456436) (lf 117657945956486) (lf 117657945956486)) (node (lf 1126004372998078634) (lf 1117015860944044084) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 107598678076773038304280644) (lf 1022435873809694758) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3383707) (lf 1044917583901851670) (lf 3383707) (lf 3383707))) (node (node (lf 3422871587) (lf 1035947769988956250) (lf 3422871587) (lf 3422871587)) (node (lf 7047028807) (lf 8486511182484352008250) (lf 7047028807) (lf 7047028807)) (node (lf 893003) (lf 1044959922616074328) (lf 893003) (lf 893003)) (node (lf 3277113) (lf 999900283083882528) (lf 3277113) (lf 3277113)))) (node (node (node (lf 335879) (lf 3441009) (lf 936845484885508144) (lf 335879)) (node (lf 26941055131661) (lf 981879282807193644) (lf 26941055131661) (lf 26941055131661)) (node (lf 16443449541) (lf 124807321583628) (lf 16443449541) (lf 16443449541)) (node (lf 811059) (lf 999895883829346318) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 1116987273641295879) (lf 127558248546408) (lf 5435957261)) (node (lf 3959857203) (lf 8486484154289517969454) (lf 3959857203) (lf 3959857203)) (node (lf 1126021967331868874) (lf 1044959918186889238) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16712016057) (lf 122055723286548) (lf 16712016057) (lf 16712016057))) (node (node (lf 14563877015) (lf 136348502523958) (lf 14563877015) (lf 14563877015)) (node (lf 1564857) (lf 1035930175722176566) (lf 1564857) (lf 1564857)) (node (lf 108203214782563297027211302) (lf 1044959919931719728) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293455) (lf 122055857766422) (lf 3293455) (lf 3293455))) (node (node (lf 774711505958748292) (lf 1117015861950873696) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15638143177) (lf 1035947767908483150) (lf 15638143177) (lf 15638143177)) (node (lf 1958091) (lf 999887087601975308) (lf 1958091) (lf 1958091)) (node (lf 3227973) (lf 999906880153747488) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1646725) (lf 3219847) (lf 999917876343930928) (lf 1646725)) (node (lf 1062944631225090188) (lf 9371927868729675431980) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610110882003) (lf 78071969841166) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007157) (lf 999907978457432078) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 1080959577006932014) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796967) (lf 5234933812) (lf 31339772796967) (lf 31339772796967)) (node (lf 139652943790294) (lf 1022413883174158368) (lf 139652943790294) (lf 139652943790294)) (node (lf 210015244697710) (lf 855771900197208086) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 14698373275) (lf 1144016568389681159) (lf 14698373275) (lf 14698373275)) (node (lf 11953940559313576148996) (lf 1144034160575987766) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642343) (lf 124808529051708) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277089) (lf 122056125939738) (lf 3277089) (lf 3277089))) (node (node (lf 1035920284480454790) (lf 1144040758115811430) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15906513037) (lf 9150593984532266614870) (lf 15906513037) (lf 15906513037)) (node (lf 16175177901) (lf 972881982512627724) (lf 16175177901) (lf 16175177901)) (node (lf 3244369) (lf 792723698397610020) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 7674728330355460833316) (lf 1204359)) (node (lf 15637749925) (lf 837764092583641132) (lf 15637749925) (lf 15637749925)) (node (lf 62127843434513) (lf 8855473106447699329120) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114718383) (lf 8559964868217642598414) (lf 17114718383) (lf 17114718383))) (node (node (lf 13624369291) (lf 131950455947269) (lf 118760007204924) (lf 13624369291)) (node (lf 8781505959783715651750) (lf 1026916379263402030) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12691792317210438467608) (lf 81370504724500) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7986667575) (lf 855771900062990356) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268876947) (lf 125353251864628) (lf 10268876947) (lf 10268876947)) (node (lf 16711622809) (lf 139646433083444) (lf 16711622809) (lf 16711622809)) (node (lf 1013431976446263456) (lf 1022431475628900388) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3187075) (lf 828744798835245078) (lf 3187075) (lf 3187075))) (node (node (lf 1318945) (lf 1026938371845161046) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768226848774) (lf 1116994970222968890) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132506789388489) (lf 1022435875957178438) (lf 132506789388489) (lf 132506789388489)) (node (lf 3244337) (lf 6789194540624220913696) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1351813) (lf 3211625) (lf 122058542727206) (lf 1351813)) (node (lf 11611234467) (lf 1080958476085542956) (lf 11611234467) (lf 11611234467)) (node (lf 1761491) (lf 16845135932) (lf 1761491) (lf 1761491)) (node (lf 16175145137) (lf 8560009904213916385294) (lf 16175145137) (lf 16175145137))) (node (node (lf 81605370723237347941498886) (lf 1008900880973791239) (lf 936856487383924804) (lf 81605370723237347941498886)) (node (lf 132503030849709) (lf 8486340039101441851438) (lf 132503030849709) (lf 132503030849709)) (node (lf 9150593986187843141784) (lf 1022418280549646358) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712130777) (lf 7674638249566820237332) (lf 16712130777) (lf 16712130777))) (node (node (lf 2214797335) (lf 117656670355510) (lf 2214797335) (lf 2214797335)) (node (lf 9224227823600260169882) (lf 1117018059967332404) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 130307766132901) (lf 1022418282294476848) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260681) (lf 122058542596118) (lf 3260681) (lf 3260681))) (node (node (lf 11476983971) (lf 1117012562409111559) (lf 11476983971) (lf 11476983971)) (node (lf 5973352521) (lf 8486529196882861523002) (lf 5973352521) (lf 5973352521)) (node (lf 909355) (lf 127558584352872) (lf 909355) (lf 909355)) (node (lf 3440955) (lf 936836688792485920) (lf 3440955) (lf 3440955)))) (node (node (node (lf 335889) (lf 3424627) (lf 1044931877553012784) (lf 335889)) (node (lf 33538393350157) (lf 1080958476085739564) (lf 33538393350157) (lf 33538393350157)) (node (lf 134154915823812) (lf 1022435872064864268) (lf 134154915823812) (lf 134154915823812)) (node (lf 2007267) (lf 104463134588942) (lf 2007267) (lf 2007267))) (node (node (lf 9731956877) (lf 95661001654277) (lf 8560226107782356140102) (lf 9731956877)) (node (lf 12550824099) (lf 8412724199592309817390) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956382669815962) (lf 84669039607834) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2089211) (lf 999907978860085268) (lf 2089211) (lf 2089211))) (node (node (lf 12416458905) (lf 963872580610506757) (lf 12416458905) (lf 12416458905)) (node (lf 12416589985) (lf 123151745400886) (lf 12416589985) (lf 12416589985)) (node (lf 128108608413863) (lf 1022425979412856888) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277077) (lf 7305631313796454940698) (lf 3277077) (lf 3277077))) (node (node (lf 1026915284316102788) (lf 1144037459715145824) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 6107521091) (lf 1117015860944044110) (lf 6107521091) (lf 6107521091)) (node (lf 2056395) (lf 7969732107153134878732) (lf 2056395) (lf 2056395)) (node (lf 3162439) (lf 999907979665391648) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1384601) (lf 3441021) (lf 101161244262456) (lf 1384601)) (node (lf 26941189316623) (lf 9150593961442522431532) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804250415303) (lf 1022424877082640398) (lf 135804250415303) (lf 135804250415303)) (node (lf 958565) (lf 999913476015652878) (lf 958565) (lf 958565))) (node (node (lf 10403094675) (lf 1144009971790233646) (lf 10403094675) (lf 10403094675)) (node (lf 11437512781245968597014) (lf 136347495350324) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 53332555735073) (lf 124807321747488) (lf 53332555735073) (lf 53332555735073)) (node (lf 17114783967) (lf 720658409925640214) (lf 17114783967) (lf 17114783967))) (node (node (lf 10403094669) (lf 119855827861582) (lf 10403094669) (lf 10403094669)) (node (lf 1614019) (lf 1144037459110920246) (lf 1614019) (lf 1614019)) (node (lf 66528037642341) (lf 14898978876) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227941) (lf 1044939577490210842) (lf 3227941) (lf 3227941))) (node (node (lf 2751782949) (lf 1117024657037197319) (lf 2751782949) (lf 2751782949)) (node (lf 1062963874826322060) (lf 9372026971011221946454) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1957999) (lf 855765302590472206) (lf 1957999) (lf 1957999)) (node (lf 3424599) (lf 828752495416639524) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p33708 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e6e37385c704561e6a8cfc6e306791c7e371871ea33b44bc37488790e6e20444439136a25f0f7430786470c961bd441bc52109950a6643e881284a70a641299187037224ac10981d70baa0904497912f106d44fe1f5913e906f1b8c497892b067a027c0b78836a27f0fa4018512f85c2376e1f3883787c600c2397c34b066d148689f881284a707841298241048e28bc551860304b2223c3988799232d096630186fa84a7094c51782578bfa46ba129c6032386078458e8259238e2cb41168257236a094a12bc523167e1a24897425391161cb442588870e6e214c58e91c7165a08b4371829903c209642f183e307ce0f742f586030b8e148459f86890a9215342b683f10c56095412b82531bb51486301888b0e5a212c2f585c704562a8c446872f106e1b8c0f0892f125614845a281f100620b8438fc16f067914862b7855484b3180c290852b0a5a2cfc5a286950ade467a118d19d111908b61ee85eb0c0608b48e185f9167e148c371888b0e5a212c2e3822b0f360cea116c5f9167e19fc29183dd0bd6180c496892902ce473439b882b10a621e48e091c311161cb4409884b09a6171c21d843d046208b412a8259002618b429d871d08321c7c3e98374a39b204444384d32397194437a51c782ee471a8e4c52f0a6200c28e0c5f923822cfa8e3c3e50dc643da8e2c6970de9470e8da86f4a38319fc37551bf90f621f442a51bb8422082c80051a5a1f6214a8d1c5fd22e1444e30186f48f370d2c5514729838207ea2ffc2470545175629585fb22e10a662e49113042608542ec82990be2468a250c0b504e5102e8cc8886853317242e991130432084c3cd840b169a46d410a81fd0bfe17642eb85d503c21bdc443888b111a1cdc396872f10f2212c42e87af0dd61ba41388a2f068a2c448d28b3f0a460a6416986730cb62bfc17d830102820c6c3dc8729101a1284596817709b9128626184e10872171c59b8b250942095412c84a91ff10a662e485d30baa1764889821904261e6c2ff840b169a46d437b88870e6e21e4375821504e228bc1a28b11234a2cfc2918337067a0a640bb8aa3165a441c3dec3dd16391e6e33b867f0a922cfa205d113042608542ff85d90b92078449786170c3e186c58e8b4915462d142f48aff03f607042058b11069a46ea205c69d046a0b642058325068a468a205c5250f7a1f0439687310f2a20d442682870aae102c2e347358e6a1e6a3cbc797233b21b441b519784560ab4140511383c246740dc9197154607c430c861f22262d328cfd19f0aa946f62ec85c904e1444e5a48b450d2a14942ff86f5111a1cbc41b85550ade2cfc3449112a37717642ea8336a32f24bc13d9197169a186c0fc5103a206171a8dcc3970aad200641c885b100146de20a862ca32f2c7413d892f03f246748da81b90bfe078430a8b49236e02f48cb51b78bb2172415482ad234546d634c8afea3671bf48c98280a363171c40b885b109946be05a8276a35b0b64192427d8b721714316827d081d46ae11a91a985b20cb28d3c1570265444e2e985c9222546963448548a34709c451751138a92444c2a651a18bb2172488c519f906e1cbc44686f4a33b24bc8c7519b902246664448878a32f1bf48c98284a32b216c3cc51938f32216c44751918e62223c37d518f83e618740fb518d8f6e462e428873ea3130dac1d35187807e084c0dc81daa30b014410a828d03e5460e3ad918190ee1dca081c103020219d28bfc6690ce6122223bc47708f619d28bed17d1f3e08447d6517d841a083c7dc517b807a056c04251798a5a15842f15177837207627eac0531fa93f661a291228b5316a47ec83b91fcd45d668183b31a093f561b683a48b530f041de8fd4875716a41d59173878a0f1c1fd51718dc609042f1516580a245928b7c051042e02128b6c20d06253a760bf8e9ca2d713542f15169847a17f48adc3e50bc50006103800d0002096c0e7915b056d459e43b879ca2cb07dc01783a8a2c70f1c21a516180a60f2c042515f8a5a1b7c3538674a2bb0f5436b863d0b5d456e3ce877d90ee1df200cc051003145661098051037207da8abc28d22ad00660fb80190109455e028821503f11f7e43a87dea2ab10ac0425153865a06748a8c7bd10fa1daa8a7c7bb0f861cdc399887910321334267864b0b6e1bc28a6c0bd03310c7618e831f0109452e34c86fca2930f54042514790be21b43df514591121eea8a1c2d90d320cb48a0d1270ded44fe396888aa2171b8c885513d833e0c0c1b3511d8a461a0c2f7911ca27714ac2a351398882446e370911aa26f183c1ee86f50ca2132a89ac16d065944ce87d8820a26304b40cb512f87161532896c27506b20622895c6810be20d1c3755123a2461cdc43c91170f7a1cb4894c88b0df21bec32385b30dd5445e193864d222d449e445912590fa1ef2891c7bb110e0c9c32986f8a2430b5c192511f8a4644760e6853aa2370f9426e5119816a09d288bc3290b721baa88ac6e3066d444e1e885aea22305dc87b510f9022204c39b872d10f2222c886c6e90b661bd2885c241067544260b68235099a196419651078c2208ac882c6f70b8e222c881c87d1095440616c832aa1ff0b7c0fb50fd82da0ca287dc889110d43e63998890a1ef137487ac673067943ce26e844d089e00c22d4c36d0759169e2d380830b51) (ReplayFast.packedGroup 6 0x219439e8068884f109c8e5d1cb00d147f603491fd039d488e417886d10fd48860aa8084851b0a340fa476590ea1d9242ec87d10ba196a90fc4e123394876204846d12f5486e1a18345115148664b7834312451cfe39f8068a2cf201c3adc8770eb51d1e3a391670575485e1a18a4aa42b28c41a18a54a42701a40529211a40a1cea404c80910ca483e3ba81a4a41b1ed43cf5181a3021d1a3d7c86d0f5d482e341920990da217e42f865aa40f2194404475190ea1d42400c69b08e220042a9520590ee1d1a901c16101da0212900c0ef010926d64da89b3010947fe4e389c9010947f63be873a8f53094c3d4473f8e7e0454428875ea3f7129c8c5c0692316202a8e5d1cb0e79478e1df814d0a02129c21491d39012472e43287f68eff21943bf51c781ca02128e1c1630109470616782cd01091f161178345065111ce0a0814f08e511a619487c509a51186230866108d146e642584dd0bc6113c2268243232308fc018436f86de0dac22f512d85c20b7c6ed511185b205b489a84cd0f8b1f143e8881a8fff21b43ff51018882135a443c8290fe520e6078808490231f443e247eb857a0a8a129c85b107108b63f58253169a180c37d8253169a08b458885e5110e222443c85fd23820d1451746f7910e1eec37b833b8ca60c92129c33b165a094c58885e50b9e17342fe8441145e13741a2822f02ce470443c88890f76440457f47bda28a21e219dc25316220cec8888879111220443de8490a223179437486ef0cfe0d1459f85fb145d135621c84ca892305b426742538ba212445968253067713848e942538ba212445968b1d07ba094c38385e50676133c408888910f21ba433f85f9167d0cee2e885cd02ce0cea248c253125e24ac26a8490a1ef21f441150f382ee47d23f5c5f51691135626a833c8e6321e444487ea8e5b14948dc422d963a183c11688130e5a222c8e1422d845a1cc2592c6950c121bd2425c5db0cde13723cdc3970aa51cbe8ef91ca845b059c1168aa3048e1b8c497892b02de05dc0b98b2d0f7a133c26984e1086e10e459b8b2509521cbc3ccc66305be117c1bf80308e6f038c0614731845a47d455144918dc64442116c731092208b439881670c22477c37d422d8f321cdc2fa85fd045a2d2239bc73121e605bc3cc81670c221bec443888b0e6e1cb441588791026212c3cd80b5145e08ac2f887bd238e134a3cdc92f1256100420283db1bb60dcc1c584d305be2cfc32586550f3617b40e3853aa1e718448fd91910fe11e663988253125e24ac2e885e1049609348f18b3723aa05bc018837f08060fec0bf850b08c11cc68798b2d21ee138459b8611225a06bc44781890e6202d43cc8a2f04561c645a482ad050602f458e51fb882a2c741ee80bd081d44fe1e88084a25b18448e150f7a1e62cb437190f7145e09042fe80b5225a0cea87bc5f1233a2c72879c92f12560cf637190f3067a43dc16f82e1227d47e68c58068a1e71b8c2f0824b049a43ca8fbc7750f6b21943da51f3843e16ba8f7c80d0f73207c3dc50f5887211ca494c55f0b590cde3018336909b21342e3425384a62cb40bb8253165a1b8c26d84d90bc243d2263c72d10f5094e12981671252131c05a81af0311354639b88790dd5131e4948a2f04a6059c2638719169247d455182ad20f20d6c86a44c784a6131c8f78b4d23e6059c49485f10e322d248fa8aa3055a08ac37d888b0e5a212c2e38d8f06b635428fac6e3048e0d2c19d51f38c1e2c728f8c2470bc547be3898928a3cb1c4c5a6473387160fea19bd1df23ca472a129c9290e322d243898b4d0e66067c371892f125647bc1298a2f048202d413a818d06b60b241638123066e02143318673096a46de1c2845e84a724a43898b4d0e322d2430185e90e66067c129824715460ab437d888723e21cdc28f8853236d094e4948713169a1c645a48603238624a43898b4d0e322d2412986030bd21ccc0cf8887111e1cdc39888530fe247c428f84150c5a2c7415482ad07ba103c55180b706960a728f8c88b0e5a204c49484a9164a10e43de84d2a3df17442fe822d945e08b458e473392521c4c39951ed8cc619cc23151eb8dc6091c1a8861f066e19a438451198bfa4462399c733169947a612091188e6724a438c8b490c06094c0d78f9b1fa21bec1a5835b11222a8c7d5873304fe1dbc0cc51e590221bd439b864723c321e437451db911220428e5c4cf099a16f48e5492d8c1e1bea494d1e90dc62cdc8f091db125a24a41a6835b06ba0d5c5a68aff23ce221c39b882123ca24bc0c38f83024604840c781331ead476e27091db09b62cb28f2cfab23ca3eda8f4d1e1166e1b8c19d83390bc219cc26f8b2d09c243528f3c6990df1477e443888b0e6e1cb443c881323bd478659b91e323c24352413c733104d479610685070a0a03741df814f231b01a48c6831aa3c7138424851e182ce0d345a6834b1546184437d888711161cdc3968879102605dc59691df899e477626685b70c961ba28edc4e107ca2cb28ecc1050271475e371833aa3ab110c2228030a3a71c4c59b449182ee2cb2245c4910cce122a8e8c6112295155e2928556a39f08641098548a39b14b429881f4a38f19542e348498e6e21242e351af8b8e21e4444884890331ccc40c479b8dc60cf419b816709a6192c32a91af145e1e6c8dac5f10dd5)) (q (ReplayFast.packedGroup 6 0xf5c2b152bf8c361a9c2b58563257b08642d852bb898e25544a985ed0dd62bf48958343147e2d648f480b5035e495c091818ca573148c418860f07ba17b44238229087e12a422f83730a762bf40e381cd04ae28fa95bc43f08bd4ad60998025018d4ace37485ed0d122e0a958c52d08f211dc2b1856b03824abe10c81f2a55b220c37452ab86ea1f3c03452a98f364a9e35b92a59066219a94dc43f0956020c040807d0b4e45841e8868925354a8e2b686b6a36f11048db52a18bf20e1c89d529f90ba222a94ec09701814a6e232848f253303f40995297898e21a294ac105252705540995291844a16aa947c67b0ae21ae2946c241233d4a2e11285aea51317648eb483b87ba10e441a883b0532221c40184d30826065423a528785460a9412281f6a50b1e8c39d5283a282496a940c2d7064d49fe04b80c6a42317e4908527d8922133c5ac816723ad49ee39d87a3057149e612391148fe7084410187f2a4ef11041c5845ea4eb0e2c21f84a90d12117a399c5f90e6549ce04b8736a4e3025c06142c385860b04042526f87ca135a936c17716b148962fc9224a4d7039406252698fe2205a933c1910a0d499623c84bea4c7209c28152618436077a92fc2230b5549761ee84caa4af0b241638084a467041409952258d1248461c5913aa3c71cec3d182baa3730e2c344854ca32f125c35b4ea3846a0cb274ec2230b5d22263ff847090fb038c06248778456211a43ac36b075121b6881883490d715c435b48658e3a1caa3ccc2e10f31218e019921090c31b848dc427d8c2609f242dc04d24ad2006292880090b3036c8f1479b8d361e6a1d5c05307551fce29287f290a31b84751484f8a4a4892426c5f724650a36028828c9087181c8cb484182fa3a7229bc5230a6d154e292855283a300dc0e841d3806e074a0e7c037039d0de601c837886eb00e41ba437780720dda054c0330151029601980a4814f00cc05340ab806602aa097c047025d045e01a8116817f011405f41eb809207aa0f6c04903d907a602481e8823700d408d437b80720dea08cc0350231045601a81148737012c1cd439d80960e721ccc04b07310e7e025839e8aab14942aa482d90fa20b2419c88910651da644487688e4b214439247d990a21f623c0c8510f011d2e428874a9053214442147a190a21e823f2c8510fc91c8e43287228fc7219442047d790ca1f5a3c4c8650f111d76432875c8fa321943f147b18fa21ec23d5c7d10f551e463e887908ee31f443b848039052200a3b7c8290edd211e42d884c908b216c42c482f90da21aa3d3c86d0f4d1f76436882e8f9f1f3c3ee481f8f9e211a407c7cf101d1fee3e787fa8fd31f3c3f447d5903e21123e6c81f0f991e8e40f87a28f17207c3c54783903e1e0a390c8770e411f1e43b87d48f0b21dc3e3471d90ea1c723a1c8750f09196e431865a8e83218432d45c7909e171a034c74300d11cee3a080688e731cec034472b8e7201a2009c72b00251c9639280128e4f1c9c00947238e46004a390c7210025496e0b683270cb20ca42e286530b7e1bd4409c88b10fa204c26945398a4614e229dc5230a75469e02791a68e6f013439b52278a5a489a8f4c5fd23d148ee2fa923a8e530144394518f80a2463a8e7c52b239d46260299188a3b3013c8ec52598c1e47128bbc21322ed4576112915c83e701440f941f580a207d20fbc05103ed07ee02881fa8753014c1d443ad80a60eb21d3c053074d0e9602983a48e131b7c38441f980a207e20ecc03f03b143fe02890fe89b71b8426d44d98dc2136219fc6e3067d137e37084de89af1b8426b44dd8dc21372880c6e12201071629881c486e314bc1b840c7809a031a2b5c52d0ad504d602781348273013c09c4137809e04da062c04d0189030602680c0818701340614133809e04ca2a4c52b0a91152e295854a8ad314b42b445678a5a159a2b2c52d0ac9158e296856283af00fc0eb41df807e077a0edc03f03b5077601f81dc86731b8c19c454d8a561532927c04d249d3b8601f8ee08a8f17cc2a352318bee48c2425c6e11095473602891cc8e3b1c7400952578182026492ac09b0bc5044e03481130eb61cea929c675021e0282928c449089600c2050c5dd0bb602848e450f9a05a412417c8f168fe718242aa46fd8c1e103c37e90f90fe5493e072809b0185493602680510541492e30880bd2296464c14352498bde0734131524780a6122a7e4c4ad09153a8e34384410ce937f67528dfd08123a8a770c06f0042076a76fcee11c0e102476f4f619cde432c20490c49dff3f2471984091f9538ee7b08eff032a38ea415d0fb10554916292860d0d3a491287bc67f046a490a43dd0f710f549160f38554a487184437b523d807a010491e524183ce40d291fc67f0bda1baa6a8c52d1aa11e3e42d878ea47b12dc230523b807601042178404a33300f401f8ca11a320bac6ad5121846a44826a8c5990d46489a37bc6eb23321bda3f8c85b0fe11eee6a887baa4731784201523785c619d291ac235064948ce1658278a45300ec01f9228a46300ec01f82bf047a09ca917d1950f81217e436843710bd451e8a3865a8f2722243c9522d839a3462915c1ff1a7948460349211015548a61208276a44f18542b2459d8882119a2a3c52b0d0a16742a345df8bbe100a418c85b1061489630485528e7b) (ReplayFast.packedGroup 6 0x1dfc3a480a4a74b4d7c08a53a381f204529d0c06100ce09fc04481eb014a48143c3539f890a0e929cec75b02294e6e2a08687085e16c29ccc7830ec14e5e17c81b303d94e5631e8434a727022405f5391a40a029a9c7c09101be030a9c6c6f52717449c192538984ea09dc9c3c21b03b54e162709318a70706cc0e981ed0a66153c2d6513f808244fa9c0c44709193ab675e8ead04ba372a9bfc82f0d714df69118536a6f7033c0668fa4a6f3036c0688e2e9d6300d401c80371d614dde1df8daea6eb07fc8e54fa99f5241d42809070a4a3494424653738cd219cc2465371846a0a0a43ac3c510e94dbe417888ca6db06cc0e7426984d207628a8c04100760ffa194c235229a4544194536b8fa21e7a9b4c40908e94d9e0a98136a6cb03840625363832a38ca9b0c20b23f14d7e3a5875ea6b747e49ad535d8d1a1be29adc80b09454d660828134a6af19442de84caa6ab0b5417e535384564c229a8c6fb0df216cc32386e8a1fb08d487e5345a68a1cba9a7c68d265d4d1640d8819102222449a251b38c2246ca9a6c1c70a714d2e0e686830a714d2616a9208a68f171419653458df61be42df8653065944861a19120a687184437d5341846a44d299fc23d05454cf60cf8366a677034c055533982da0caa99bc1cd05dd4cd62f685f115094cce1ee861308254cc629983768e6b186c2b545c78e6a171a997c6e908161be2996c52d0d5619d28e7c685239d4cae2e084caa63b1a042f8931ca6530244018529b8c3e4a6a993c5f10dd11a7634e8693186d4c96307914aa6471a04990d10f0e5d4c7e0a88132a63b0d1c378531b884a474c2515319a3be1be243bc61310ed4c5e12691d6a62b15b42b2531385b205b419685c509214c4634086eca61f04b479d530d845e0d148d6530b905e1aea984c0bd0c260a0a983c0b50bfa08f415e8274a60b063c79d47c98f921d7408b5303827247640838338a6030be435d52ff8356021297ec12d21e94bee2f08274a5ef04b434f90f4a5d30f7405e8613081d4ae616c8326a41b453c1934d8f82ae04da5c4c4cf16d70f745f64b59887e118a18cd19b099d0b965c4910106321c4c5c88717171e1a3437c888b098e0b94331868917062bf491f834322562d6451f91e904820d6c88a42e586321c4c5c88b730e2e2e3c34686f911164494263888d035e19e45c4895512a6483495c8b6b1b1e3f4421c920905a64bdc33c868d08721be44468d8f24120b4c85182e525d22d62172c95512a60ce488a817302de092c1728031092a4be61bf845ea5ef111409c8f3f0326063c7378f7d012e47540bc92f58496445295cc35b25722d64974925aa57347a451f912b15f9483695c8b6286332e248808b7b17122dcc270920d0e361abc86a835706b60d7484b90791fda42ec06c820d03420c643db87a105760d1c57e520d96e62dec2708b8921aa13841ab835b06ba0d3484b90791fda42ec5ac80d9041a06841a283430626483415d52f38d521c22944d2890e114bb628b92ed25e33d540c98e82a5db147428b8fe8a567054c099529b869e1c22936c75b0e712e265c4929b0e2e2e3c2728b6b09ce2e445b192591116131c286867924da25544a992b30dd62bf41a1833d16b14b961f292dca5374a6c972929b17121c0c97652ef82ee446a976c6770cbe1b841f2868922722e0c57e81670bda05dc5ac834305ae1bac43c9145065608a411785e30bfa28fa975c22f05ae0caa94dcb8925362e4489c816702ee2d6489192e986862bf295dc4ad09e94ace2f6927717054a6e370895512a61bfc38183e5088244e494d817702ea05c40b38b59239219d4169870f171e19e457e82e30686070c37585e310f217f48a28a3f045e0caa5c4cb89256614443898b9116c61a1c5c7868d15fa1a245c186770c1e1bd444584c7257644ac1c28a3f25cf17f405a8404a5672dcc5bd84e117124acc972c6870e354ace5c48b730e0e4aca8e5d1cb08494ace33b866316c60f74972881911064aca972c4cf0922059c19c8b5897132dcc5c4871317222d8c27b8717171e4ae6307868d0dea223c33c927525722e0a5c4cb8909e54b8e44584c70dd14ac62f6867f0dd14a6e2f285ed0be22e0c51f838b016a100a5c4c70f16e62dec5b18b8909dd49f604c80c697131c1c2708b8f0cf20f7421f87030dfe1b7c4aa89531712457c93e86e910f2476c267849102ce2d648fa91d7256209343cc527d92aa254c2f285ed0be22e0c51f838b016a119c2a68403020207546ed4b8989c22e3c33c83dd17121494305929b0dd2220443c884723b608a493e529b92a617942f68b8324220e2c94d85af043e15328e7c6a3239d44061f29100a5c3165490852df869649e296ec5fd016a1002172c88b098e223441786790d6e1aec2b692111706148c2f692090dd60b9457e52dba21e132c2db85bd25b31ba420586f4a5af208c41092d5898e43ec88652c9906214da8e7c595239d49b633b860f0d0e1a245c78b8315fa1a342f686f51116131c375834324da44e2285c3e50bf20e2c93b850b07f5473e2b185690b9218748e792c903e54b4e24a86b6a5a3110422f52cf88161baa966c61d0ac54b2e0de81d6867b05dc19e52c983721522961c2d706864b0a963c36b07494b16220927724220e2c1eb84bf02ba119a961c6eb0f7a0c9a32dc8030cb54b0630d86a70792))) (q (q (ReplayFast.packedGroup 6 0x11ac09b46d38da64fcaa8dd51b1ca154de1b18fa0aa6b54aca99c0c31ca154c6015854327e554be0fb902caa5b3944a95c19303223c5c0828f68aa4b1ad4a92552981ae029aa93c08b014d54961b19048aa470894042552188821372a8fc35d20a1547607080c2aa370a5c8285519a71e3942a8bc16322dd5456286905caa271dcc0d2551181fa04d2a87c21f22c154361d29054aa170f4c28c84beaa13012c9de5507802e007c0425505837a0b8a00ac015003a02128b6c14705d245b49f5d3eb0235540e1e9950188f20e92955c04b06d24aaaa7fc145274553f623e94f4a9f700d40d287730eea1d6c002c73d000a04528f7c4a723de0c6aa2fc21328bd1cfe01a873ea9f300d40a483bf0e7d53de1b48551073553d60ab9358a9e710fc24954f18076039c04254ef86ea53b63e387e0a9d719e437554e981f24f0a9d3c75902294db605493a726d9539e07c82eb022d539603f80810abe16baa71c15708fa04d2a70c73b29bf1ee418954dd80920edc2a8873b0f1607b2a6dc0f922cf052408a9167093d536608291a6a9af07fc0d981d2a9ab089410e854888cb10fc256868708c9534e21a94d18bea100a145c09905160302a67c3c5258d45260789148a99b0a3c0fa80270181532e01c83bb23f120b629c882d106936366c685011b15532604b91c8a9871774a6154c7a96234546ad82ed193953160668c82a98709dc9c38274a983189c68254bf81ae02aaa5ec2e9028e045aa56c52b0a5a2cec59f8577167948aea56922b1a4d52ee176936ca97318fc2d34cab829a051465554b78ebe0452a5ac0df294d52ce01f803b04ed1ede8fc86b50f6e0c6a9c3c52b0a624e1aa4ed49d168952c6a588ca105ce325aa58c2e905d63462a57cd2f05d23262a56c20b040a34428fec1b323f952a6a548738a957034c06d8c5ca9531d6c08d54a781220302a52d4a31aae080469e54a3841e0814694548b8792522aa50c8470f820caaa4fc27f191d4fde2f393f6a93b15bc5a4549b967a15c45a1547f8a5614c4a3f5499a932305c2bf8c1ea93315c42bb8c18a92f14d468047678fb21d9aa4ac04b008e332a8f1c0d923c5524e332866f0a5a14bc1d3848e9b63524c28084ff1b61524e6d484fd1b4d52462958531043e076aa47c439099952363ea873aa91714b42978479075151e601e9478a913349c65882eb1ad1521e03487cf06f55216295852d00e201bc2d5548383ee0a7aa40d285056d51fe10e81daa8fb33e467882eb192936ce6d18db308da334aa3dc21503e951e607f8093239151de295852d010201fc2d5547587aa1904a39c0f1086951c60ba8171006151be301946d8d1a1bd2494c3cb1251462e8c5849ea8d717242e882a2a8d307041715467a30e517c2fd913aa753055c9d44929843224a2a32c7d91015518e9f98132a8c3085c0fb545f8372075aa2ec6810cfe2a7a97ac2df25e9516e2b592af0ac551662a6821f2275515e2fe8276a81f19eca0754559be6404c12e905ca8a7190c1b3545181c24a72a27c3e509b5513621c84d2a6174c2c446544b843a077aa24c69708724b6aa23d2cf0de9511621c9444a5b7138496d479b8a4a1e6aa22c4e128871ba48cd925ca8831a442708497252f1ba494b86b6a87f106c1ee86050bd21384374888110f2220c3f891db104e103c93384cea87b13ac38452a98c0a14942bb92a8a877055409b4833906621e2a1cc881108a18a2a1bc079026550d62238488a867131c375520f8e7a483aa18c57f0d6d50be446882f0d6d50b6272926ea857035415b80a5240a1e72a06d40d0d6d154e35b92a50aa550a635c8857905e215aa13c6ab0ac51d064238740a84b4dbc37a5423843e077aa10c39724b2223c3f8840ca83f138492e881911061bbaa0ec22f0649506e1c58546a83315b49125417837207ca9fbc6030d1a15fc9fb86f4a82b0dfc1b846218d461882a03d407111d21564168854a6ff4dfc44654138afe14e4a0686b8a4230e2c908846108ce0f5ca08c43f097d503e2bf8536a81b20b443452c9a59221ba9a6c8312699502e2fc83fb080644ec07585a50b460212a04c56f0a6d501e422862aa80b199c36e54038d020d0c3755401a34a1bd29ffc17722714ff61c58466a7f705dc9fcc44722354fde8d286288d87041c08486cf0d8619d29fac2eb039d4fce08481070ce9101606880a70e921f44204839883d307a439543fd880a173c1fe53f185be092c8cf53ef822e4fb618993eb8f721d829e1c3b106d204549e18374a7d315440f553e7842e0c820f4c74303d209ec06053e58066035c39553e38ab20e9a23fc55b08fe0ea29f0c0d30066011c07b873ea7bf17442f08400a7bb202424f53db86d20dd29ecc04b008e3d2a9ebc61b0e114ed69da877aa7ab0dd43e7874ea7a716bc9e8c07f097d4f3e1de8862a79b01e425f53cb81d610d29e4d3c302294f1e32e866708c54f162e485d708014f0e3e78762a783058425f53bf810601ec21a53bd876e1cf21fbc3ef07ee178a9ddc22507ae1b6c2d84317829203dc236812e80bb06cc02e805f0f161ee43c181ed062e15c40e953b9897e1a1c3518674a76f114422b8674a76b1d0c0f553b3821619d29d8c0f702294ebe0de81daa75b087c01581030a87150c0ed53ab80ca018403381cf0f061d843a68117001602929d4c48102694e9e3c1874c8eff) (ReplayFast.packedGroup 6 0x1d8c4079525094d0c5e040831720aa003c82f80bb20b20f0c0088ebd01ea00ac1e6905306d24e9c3ef86cf0a7e0e72367d5390d850c5e06486c3004a1b3c0989507078e415c06183168d9f0324007905f017641641e18ebd005a1b3c7d0954d2a7d1b3e36180c902a61b3ca8346c3801e417c05d90590786004475e854301ea00b478b80470e7e1b0c235846d20aa0e94367c3c720ae035c06886c7aa323792361c1150ec6203c1e1939d093e1ad40d19537209115063f480688a7f153c2a8952e880b0a5c94e431781a2394205dc0bb20aa0f2429f4109820a060a05dc0bb1f42042482b80252a56156c72841098022003c82f8ebd0a8602ec7d080db076e012c08442798e0e13ca097c6cb0d7e4fca05dc0111d7a007c00b81610176415497f80f5079e4f0c829410981ea1cfa05dc0bb1e2e058400f8017005a350c6a283c9010a038472881951ed20434085905d0792058423c850f27720ea205dc161003e005c0168d431a8a042408380bb20aa0f242408085075206b49dc40bb820a3da4007905f02c2004475e80350a86007c00b80bb20a60f3ca7880851bca032404595090e92029a05dc10529d23da2008cebd027601940a2813d0292051c7d08f1720b241240828f6900223794045827920a604bc82a83690176415c1e99500825f350c6a283c9090204bc369951484f3041c6a18d45079e4edc097c6c70906545205dd3d52a51004675e814920b205147d080650276003c82f8025003e00ac07394f107920f3c1e9905520a6415c1b4801129de0da4a7b839b205a153c0fb4011881254ca007cebd003e003c008814502923e8418b90588023003c05d8ff71d7a007c00b812f002241641eb83171f4209e404280df2a5909e600f83171f420f5c2a180f50056055c0b1904905d6045c3ac875f0e861e04828827903e60a5ca964279a05a43e49c14011825e003caa58ebd0a8603d400b81150eb21d7c3a187d9080a09e482983bb29964f6c1bd837520aa14cc00883cb22c224a42d6902d0a9e07ac0f6827b0a82054c0af90f88a833e8406694a71ca110162a180f5019203aca7c905684f303d408a8763101e552c2a1801f07ea416c82b94f9077e13ec06480db093e44fc7d0846b02a63c5c23694cf20a904be05d86af0dae03d475e81150ec21ee47fb854320920bac18d400f801e1b2475e954b1bca003c202905902921b0c07a8543005a150409782790e7e0ed4a8646c38a8603d41d783d52a361cfa097c46b1bca03d475e800f080a41640a481150eb21d9433186610cba1504a8381311e2e043c097848f005649c4aa18e5121f254ac0af8fa08a8303d40a481150ebe552c2a180c929f2532c82b90530a8210cc2d84405aa96150c07a801f002e0f5c367845720a6101478b813d0d860214a8a80c90e7e0ec482a847920b91b0e09e854302c24eb47d0905507624f82202c3d72a96150c07a801f002e055c04280c9080a1cfc1d8905509025452202c1051ed2022c00b83d7003e055c0428065028a051c7d090492a020384aa090571ca211ac240905506d21012007cebd1a863514007813d0292051c78b905920921b0caa793f2801f379400780c904f3032c72880250185003e6f28ebd2a9603d42a1873f075e04543af874b004a00b46a18d45014e003c04580891ed23944082810d02163c5c33a827920b211fc82a83b320ae156e07280c284f303d42a1873f075e045401a802d04f241541ccc55b074d0c5e1eb954884f30ed41cc426f84de174413c40bb9d7a02ec78b95312a964cc47d08153062e150c07a80172a8a1cfc82980c922c24f0c82a55319a8635140a4814720b2412436195312a9f120caa0554b8056553a998cebd028a0c5c2a180f5004a00ac998954f2a961cfaaa7c04b00924154aa1902caa9b036c0a2854301ea0094a81c73f008a54ca998cebd01763c5c0a283170a8603d4016807d01921cfc0259055273e417218bc0bb1e2e00b41d7933120aa551482983bb20b212041d240bb805a02ec82a954520a60c5c1dd83b920b2415ca81905caa0305840779506a75b0f2c29fc02d2a02417218bcebd027a011c2a180f5004a00acaa7853f03ae0c5c39f80b51bca09d4065823d0182394218bc13d008e150c07a80c90e7d02ee75e802b26620c5c82c80bb2759546e06b9056817711b409e8047006a150c012802b06d2076c29983770fa61f1c3ef80bb0e710e6623680470a8600943ac875f0fbe47e405dc399019202eca994317a6620c5c75e802b07ae5514829951b2a9a076aa8dc125003e005c01580c9010a058c0b090f91f4207cc066951aaa9b14cc1b4813d008e00d42a180690f9e0dda998c3b12a8a414a18bcebd027a011c01a8543062e41641eb954520a60da4aa680690f9e4cc4aa7c02b03b55536012801f002e032404281611f42552e0669532aa8b00ac2ae431780560c5c9d6d0530abb15140ed4317862e14cc0ed4543aa8a4124108905f04123fdc101902d03fa00ac6a18d450a864eb42ae81f68ecf0654728431786d20c5c3b38376aa930584a784543803e005c015802523aa5514824821120be08247fb81fd03b6150c2a28466a73b128c9ce8806aa8f15142d6554586ae4142a76c39d29da0ddaaa1c55f03ed54d60129534aa83058c1eb9515aa2a12faa9fd057078e0e92a9ec3cb074954ee3ef839d2a73)) (q (ReplayFast.packedGroup 6 0x20bc26385390d720b9c3755121a8061ef489054f78ade4912a0ec2d706825072a78c3090d261ae2a74c14529f547be0a791eea8171a14a0547998ce61e62971c5e925c5464e2f49192a9bf0824a6f52ab87624aaa9b6c1ff26d9537610294dca7df051c9f752a98d364aa2908c68924214bb628892eca79b1a649e652ff876a4bfa42dc3c310b51d9e3468766a843183ca1053d387ae4f4a962c6892589539e16c941ca773186c9dc54cd8c06452a9d0c6a927410dd61e183749b9b051c6e65201809e480282fc22120bd530e0a394e6a97707fca5d546581c65332a0bc14502294fa610293e8a7eb08249fa528f8d1e4a3a8c0c21f2301157610f855ca81f0584a85540982a254429f1c2192a854f862f3940ea7b7172ca61479b8c161e6a9cfc3c7273d4e4e065939284d3086c134537b81a24dea9bcc0dd26f11fce34a87f2a5c31a1497053358bd24cd293bc68924ed213e34a884e851b085414653d78426505a9eac6a727ad46261e29188a2ef00fc8bb53cda28246b29dcc6a728b54ece0c98e5aa5c74b8c8a5471f9bb644b438f5193a59e452a8c8d1932611218605a852b07ca218420185e302e205d41c09190a763451419253ad859647a29c6c5b30b724e329d5c0bd0c261bd444791950fe24e8e14385c508254e8630d93d7090a15aa8e1c22123854e6e30e8566a663086c0eb52ff82860da4236837728ca128a2a5c6890a9546061e8954688ab115422e86749e5f1aac2b44f2d808e050c39e4f2b8366074214dc24905364952787c0e524e13b9e07c81490229216e10887d7829e1cf21bac14f0d6a129a004c0390fae1cf4004837488ff038c94e428b85163cac1dd8f3107723cbc28b885b05163cac1d88f2d07763cc41d7847f275a12fa23fc28b1e560eec79884af00f211fc1d88f2d07723cbc1d78fd529a53736175811a88ff0a2c79583b91e5e03ac1de847f1e6d33168c081a490b70a2c79583bd1e6e0eec36a8f3088ff0ebc9ca4399a57e169a145c28b1e5a0edc79b83b31e5e0ed479884591d1a11fc7838399044a08641118f1f1e1e3c5c17581b32662216a1ccc38b05163cb41da8f31076e3cdc1d98f2f075e0e623d0c2bb0a8b1e843bb447f85163cb41db8f3707663cbc1da8f31075e151410f83998c7a1b542d8428ba766019403083991dce0a2c79b83c31e620fd46e6808b014e1d243ae93a308b23a32145d3b310b60ebc8c4855f1e1e153c14581b1004e0dac9d983f327c611fc7838cc519864f542f1823f048a4f6c78b825d27423844963c0e501810a2e9d9828b10b70fd46e6428b875e0dac9d983f327c60e64773847f1e0e01040308067198a330c04593d50bc60a2c0538e8d0e921e248c4854f0abe3c3c0d981eb04f64b1c78b93b91c22039442d52c7a58e4624355836b00a6010411193db28ea090c9cd810300614526111914887334bfc1cc8e8ca707027c04e85e287330ebc1b593b31986331422c8f3107863cdc1f993e301fe014c02083ed0bc6027401881c308ba11541cc8674a5ff4bfc79b83c327614bfe9e6811127aa37349d9847f1e0e0dac0298041075e331466193e325fe0fcc2f1809d006206c411f824527b63c5c12e93ab05d63c7c9c18225227e057c0c653db81e2088c32082d0a7ab0fb49d952ff875e0dac9d993e3279a373423f8f0700823314661802b05160fb41f985e28517014c032806125fe1d7c3a580110156384412e80e505163c5a9e6c3f527654ee603383af04fe07ac2a783a6a7673cbc1df93b19e620dac1d783a5275b11e479a533184ba4eaa23fc36b00a601041d78cc519864cc49d68f2f077e0f047988f370a8a087c23f93b7037a55149e293df03b2376c2fe85e2a75b0ebc96391890d560fcc6628cc307da0e2c9d68f3707863cc425493b7230e4ebc91393bea75b087c2ac85e3274f06ec0ed539d8716508a9c1c0ef03194cc699883f51e5d4cc61b5805300820ebc6628cc3077e0f047988f370a8a087c23f9545276e06f40ec80af00614bfe9d181151dce03d404e8030a51b17d42f1520182a648028b8d28d22e246e60b9816f239144ce071885aa1f30f1c1d3505f843a09ba152c07d27990a7615285d90539416e3038282a0ab136c26e844709e9414e30f834f048e0d941514e839d0611b473b4d459a8a0662816c5e728113fde88991330a113da607092709d7b111c27584d69bcb479c8988d458ede2242494c0bd1cd51f662f494028ecf19e4a234765846a450a369ce8321ce102487046cf872e15c440046c7827a4ec2361c0db241d150e38884f28a7f52342c7410d821a4eca008c08900210c5e0658de4817717e48dc400f801e547c7d040118196029a007c00f00f654d2007c00f01fe03f47b48f170022063c7d0401787920212008c00f02b20044a8380ff1ed203f478b80e10ecd004600780fd1e2e01f407f8f69004a0654a99400f8d8614fc0a98317001e417c05d90590786004475e854301ea007c00b873f022a012c02280090ebe415472887d901c202141e2837520a514fe18b800f20be02ec82c83c300223af42a18fa10a7e415c28094fa8a7f1b0c08281831d7a0c5c007905f017641641e180110a8603d401280eb2a050c5e06486c3003e005c18b808502a63e8406680d30d8d0c5e007905f017641641e180111d7a03d418b905701b63e8482d84fb022a) (q (ReplayFast.packedGroup 6 0x1a242858a2489c717a4a37888b098e500cb108a29114e138a40ec1672b49138e33c92e328de2234417888f10621a4ca03951927ee4f84a1880dd061a0c2ca65881d09c5588ea37888d105e223c418869305b2148c33d94072a324fdc9f0943124120374186830b077610e48c542bfac220d0c15f8b35057e58441a181af2c464c1c05a8aa12c0a0622b11c2bf2c220d0cb108a2ca2870edc90742bfac4e0afcb1382cb2c461c640b691191592450ab13c7192c4d4d1e9a384d2ac4758441a18719164e1c64b1382bf2c220d0c34984412c462a72b13d6110686588451354d5a9aa0c82b11c2352c45142e2859100ac4b19d408682e2ac470f94aed5621868a5842b0fc611046a211ab0ec67b05b20c240e6941d068257dc3df54f18cfa53c2b0dc22f0bd6211ab0cd3e128620dcc24a845ea86319eca1845398cf614e2b06c3cf08cd148629095caa4b706ccb064469a4b6449c23456179022224c3e1881908721bd42de84d2ac2b1234b09c6ab2311584634986792869583e2bb879aa76b06cc9da81d2ac1b1e2c3c181eb251e0742a1ac2d9271a1baca1a95f8ac171aac30e8564ac1301ec03c8320ac0f18542b3560582ce1d92b01c51125c91d963088764ac031adc31484952b114d4e156935287cf02b41f38400abf717e46ed95fb006157fe26395ba909f15dc42755fd817a39baafdc38107f54cce05e9332a6ab0c249aa55f9a71a511aa1ac8790b7e45148d65147a28e50d28d0c2352341099611582ad04c9509e30e94268b27185435585930ac557660bb92d987ca41528d0c3250f7a1bc22dad5d90b6a16ec96c48558afe2152430d1a110c1464e3019192889f04e48ec844e8a7315fc29c55f78f4e0bba8a8c5f522a157d6525912b161157c62e495f08fd7187c3f555f38bd21ba2af8d3c508060f3421a55ef844245eaaf6c07905a157ae020803b0805569e37192df0ce2569aaf4c177067219cc97755e78fd2004aaf2c23d267d576e16c84dd02ce576c37c55e3839a4002995c87f10f248248ed932aabc321e487d925916bd577e1a39446a5c7180c97155dd82ce4fe28a1c229228550362bf940d27c1576e893832ca28f536424951358b8a17048a39134abb32174904888b10fe4432aebc2d902da2052aeac6032389574ea1e85d71d7955fe1ee957eaba32a041a38b389113222444655cf8be644eaae6cb972b97183c37a45f78bee09d299fc2bd04ea4e3c99f55c982ce446a424c5251091571e2b8934aab8b18242ab5243868a08bc2f89242982f15fc60b55c38c2e2182ae0c4ef27a956fe0c3818d012605e2a32c21528c956f610a82d0ab774cd437455b9a71e0a82adbc6a90ce956d6117951a89bf111c27584dea87b1aa4a1e55b39f463c640c98e52ab631844a2355af8c221bd2ad6d0fb28dd2b263088ac8ab57180c2f494468a43148492e55a9886645ba564c60f1591569e30c91f0ab4b02d40c455a38dbe187c8f855a187ca3af2acfc6df0c3e45a28a8c077008200ec03994d322a156767368f3d03263f3a15fc2bf047a4462837c4ff20dd566ea9a945aab332a142b88a8aab2f55a4201559586a249e2ac9c61b0ac5113e227911aab231ad47e3558f87ca1002ac6c5250c160f7442347ab8f562212ac5c75d0fed562620a851eab0f14d41bb5369825a1a7c9b4819ca80b1984a0255858d46158a142c049008a0a12ac1c6630cd21b72ac0c1951d0955fe3098846aafb0144029856aaa9f1804aa7557b810607d2abcc1e7108555de93882a2a86b1aa4a1a55758aee1a3c35c52378c0a18aa016c02d005e48daab9c0b527be4462ab8c4470ce921263058848aadf00bc1c09528aadb179c2bf862890ab4f8442a8628aad704942495315a32a2114140862b03c24c5240dc61b0d4e159240ac8151036482440885c3065920ee1cb883b0f3555a62e785e104ed559e9c78188aacb00fc01d826eaac74f542d3556182f203fc0c6555f805a05e2aaec10d02f1556e05883fca2b717d48ad53498d264d22913c6ab244d556679a81931cc9555e7db9555a7663c92aa9c0b50319554611b871ca54b079c952554f8aee18aaaa6c3512a97091c8eb554987e20fe42f15547833e0632a09c5e7282555162e485d707f5550e303862aaa831654799c6a30ac9398e7318fc303263ccaa9fc3bf2a7301a43fd8422aa6f15b40e385488a7f0f0429f553580a60e8c0185533842e07d2a98d271053954be30e81f1038a508c2b2409f813e024c2004737853e1cdc153517fa2fe469c249552da8b216bc89d52a58d1e18042bb8555254a1ae2a95c3fd080201046ed55298a9a51640eb4837a38a10e441b534d8afe19ec2f3940728de0aa4447934d04e114e641888450a72096c3155525a4fe031c04c919e89af17b433f8538889b1134a3884d909b6113c1f58030889b11341f484d6aa3f0f9405a85fd080545562189154aa371bac3de91ac8b8f0f742e39308aa3315fc9bfd37f28dd501e30185e728de15fca0355158ae249129d8c8790b7e4ec2234c16d0df61be42df85bd0ca211a2a88c6eb2a1b102c8f3550ba256102c9a155038d0615fca7854f78c2202f46a286f4a85b111ca1653898bfa4e22a14d4290c5520b62f3856f105a53daa80d4f126de51ba924c34704560ab489592490f231e4444254fb8bd21a04346946f0afe223c446888b1062) (ReplayFast.packedGroup 6 0x1a6c41d4bc9a60e2a4a5e3c56f2a312efe4459342976f1a64a1a4bada3b645148844ba38c32456a5cdc3cb043e16c25abc41b17c52c3634785e90aee4a5a55fd33d0a11293e1e9947292df0384060496b8d1a4dfa4b4d48d0b211a2e1e483a88b7b1a9436e445d97361a2c3438bc912d22f2c34685bd175a44e40b38689177e17b458686770c1e511c1a38a4f260e547c05a8abf08ba551ca7b49698b7a2eb4345910112d22edc3438bc9161a19dc2758ba3092e1a444b5886910e2131c413912b149e4b94a8f80b5082a1174aa3850892d71aec1848b568d1716f45d6844112d625bc3458a4f178e08fc2f084dd28e2447e1bf951e978f1a2c527964f0b7a2eb44b492e52a3e44641c282c908691a2e2de8bad08821b844b5896f227205d40b891c92c9e2f1c2f5911f0cea1a2c58685bd175a1104340912b10f2586487d8bc92226593288fc5bd175a44e41f2844105a62c34340912b068e220443f88310f4e447c233811102fe0bd420181cd0bf22efab27d64f157e1c445e596532ca259561659118aca716f45d6913912d625bcb29951f047e0dfca3856538e222f2cb278abf2ca3293ca858b0c8bef0b2c2fb564f8b7a2eb44b5896f0c32110489c83e50bea05c40ba91c922b60914a38837f080605fc233564d8e1e2f2aaaec681287d4ab69c1955ca3bf4d7c363496da3be1cbc9c286fb1032191c2d992ac8b7b25a45db84e10b7a25b4b25c35d21a925b62608969176e13842de8fed12da3a140c881931f063d5c0828133024656fa4b6c969176e16f42708fed12da21e48ed964b1f06061c0c78123024204cc7ab564b8982059c04b872f099a05e45e5843901fe2e8c0c686a9253652d2b24c09702f116f64b48bb709c225b443c91db21f6592432586470cf2132c5e485bd0e1e1bd45e5564992d22edc2608543178e50fc5cd563d824611824b6d2b1177e48941c5896d0dd24c9c2f48a4f178e02d431e83fc92db1a04586496992da25a427c87130e2e1c645e58bc9178e17a4301868d0cf251bc447888d108a20bc0d796492c7a18a435b86b90c5658041df820d029e0374b21918aac931c645e3871717921c4c5e5946f1116131c586912b149e580eb019100ac8f0e14230564583261042b21c46b09ed447e1b9838b223e2efab20c68907160ff4a2c9154aa470f54a91563f817a3872b1ec56d0afe48945df563b883617a4281887b0dd15866440887f106220bcb0c563989c24ac2b1bc1c305c558d624a8508ac3358644038bbeac6710fc256848c851308540df828903e547f60ff91fcac6304dc09986a527e558be1e78041009a038c8e152c9a51e15c4964562d85c20cfab15c3e522a111de880852b258a11dc93b56298bfa090412b80b50716075438f8402abef4c741a381cd2bee21fab13c43924b9488e26b92232561588e1b9811108cd588607b873ea76b07fc9da55c78bde571aac3c3bd2b0d45a63709168aadf17e4ab7515b8dc2456a962d2c50a171a242855151a4764542ae2c6952b894d2e2f7934a83d301240f455938d4e564a7aac7071ea9587e273926ea6e306449b856118aee15c459e560585321352430d5650dc22182aedc8452ad9215e2f3857f2862215cab6c605083618a2a8cc6010c51532e95888332a294d369838a72a68f0b6491a52d58c0a106cab652d38786462a91cc1e12c1522968928299268d1c8620d862c89c7180c31442bf84be50aa11dc6e10a5a18748b44239847608e427c86af0646138c15f852b0dc244e48808689017649dc96281712a0a11da15fc3e50dc258441a196210cf21a4c45288a9145217b499782bf145a110489c95db02ea05c411482352392456c30c8a0889c708ec11c84e32c220d0cb1086790d26289427092db0e4210dc40344e38d2608e433c96212c220d0c11d8a29144a17b4271472190d24b54433423b8e4208ec594c38b2a3d1c8611d96110cf21a4c16c87210b661b9c37a85b5111a10dc46fc82f100f1a24912838b0ada4b4c22f472184761c84b0883430cf208e434984e30bf62cac3b2c2cb016a0e2c91c911884771c84b0883430cf208e434984f90476148c2f684e30de60c8c98388072b5e1d9444781672c3e44e41ed92dd06a649ac27995fd1629201e9838aa115360b2c22083e5223208a4aed44e389c24cba11dc80704765814271480782da4e12393c0b503151c8611c86af0de613e42e1c6230e35138e89c8b28857f51bc446882f27ee13eca18423ba60e2a7a11cc6af0de60afc311871b09c605b427182d9057e51bc446888b224a0cb42e186930cf2482421c843b087a16e426394032a3208e411d85c50eca1c8498388de8e430b64349946f111a1ebc40e888f0fe2180cb1187270e421e2c3f08807269a15b42c585890aee07ac1ce82fb061a1ce4a6592251631546616c82bf28de222c892832d045e16e427184c70cf2500c45182d928de22342e18693241210e421d843d045e08e411d85b90f5e2074b118721100e4d342b692251451532e20f840ca69b51bc446882f111e211430186930c521adc9bf83bf061a127a40ec049008e0c02271c1af057e138c40e934d0d120afc27185e928de222c26394030eca4c1c2858a9aa69b0afc0d784e3103a0afc27185e928de222c2639403224a0b643b2832d04524c1c2fe934d153d138e2f4946f1116131ca01962109c6))))) (q (q (q (ReplayFast.packedGroup 6 0x5e029801689b70dc48b183fa899f17842e895ea872b0384b04836687030e545e68381171230421cac38118220e5461e89d711164494263913902ce229488b4395899e0e521ffc4df0bae50f21cac38118220ffc5778235072a13ac5fe84db17d90e565f6839517fa0ffc577823509b702f45c782d917950e561ff8aef17da184c1ca838118221aa45c782d923561f043df82530f5e136c9ea8557071a2bbc5c791ab0f861dbc3e087f1232a2fb493f80bd274645341ab819d05f24eca2abc6a9088e451a26dc3811822111c61b869d03ce155a1cac4db07fe2bbc1c08c11072a13e4275870717da02f4711926b018a3de407082a51eba14047bd44db870230441f2838109b630421ffc3ff171e0e0460885d509d62ff4383812d23b2331cacf92c5151e593c61845d58702440460844cf82ce0ffe1c0913918210e065a489d5151e0e0461e83ff08e62f321ffc39509c228044fe89d71116131c958962918610e06340839509c227fc1a18bcd04820d348eb816716d6133c40c888313fa0d3412091d7222a042c0b98a0125ea00c43398663072a138437492b10bca30c42ea8381016a1c7c1b883ff078e54b24ffc39509c227fc5e68241069a475c0b38b6b14fe133a4ffc39509c20b5c0b6920c93ab2d241ca84e1263a21e48a291db068e27545e6822f099927564ff8aef072a138498e887923b627548fa49ff872a138498e8881068e17c41158bed283e27ee32a957e872b0e545c74473868611a21cac23b1776304469d89ff13f61a645f6932507ba223444587af0ffe0a649178bfd087204b497e84d308ea05a40b5839516920b543408475076a0bf442e84730a52129c4078012a45f08ec2548b4905aa48bc5e68d3b17da4c9444584c7111a1e9c447883124d24a0c8958a8ea5071a0450089fd048258a412b8c31038e17b429d82f506e604442305269969248bc5e68a0113fa0d1c54782412c5247a405a9241a7120d6c97a522f9a762fb4307869904762eec60888a52505466e0a5920e9a7730f4612c7130475308629881fb1a75306e306922e980b0d141178bf78c221bda53fd19b14fd2f7e2f895de97772e245e688a50e2630f488084e517fa1a5c5f6860f17122f3437a888b224a1104ae492b9171d2e2650089fd067929fe53f86ec96fb0f74b13926908252cde060929d262d2b960c88e6e94ff1a045a449d7925a2fb2452c34316910cb621c9617114a0cb444585bf0de927560b38177182213845c447658c9a1baa396c69b0e5908ee5be8c050dc2275c4ea8765047617942f685f10bd2306c53f95c3184908ee5be8c050eca0f9475e8bf724822eec11d8c2117be2b9453f8345258a306c91f888104a61e6c388856f18492b964ea89d716fa301459b911b02ea05c48e4876524822b945dd4b3796fa11046024ae5ab3e2cdc8908ae484772cdc5be8c0524822eeca01912110f22b948a2823b283a29fa884c5f122114e2e8939258a35f02b42014c298a4617b48d7923e96fb2df459b930718522b925bed241177605b49208bbb16fa0b6453f85f1068a08bc1958811110a4e2a3ddc7bb0655596e29d87dd10fe48fa99fc52d0a5616b2614d24117760d0c3408b7d224217a4612933f0e2230a299fd241176e2eea3b2d33f0be229fc2f68c1b0bca597c3b28c24a67f30a499f8c29271621e487d965b0de94e2e9208bbb28062cda37bc6f72cd619349c5566b8dea191c37b565f98522df4301924117761a6437a888b098e1f6459b565b8d322df2a2dc5e90dd54cfe3078bdea59f15ac2b2836d2a7948be9a381e7245e0a02920c9d713aa4cfc53f965b23ea4fc45728b7d259e30a41a6965f166e516c1a39240acd308941905667843e0762a2dd3f10672475c331866905c217442ec824d2a52516c1b58030accb0b7c125833eacc7397c7dd81931e51490661081fb2481596e9678c29069a275c4ea816f02e64bd4b2d8030acc30e04201565ba67e5984344965ea59f2cdc99f8a7f0be20d1c34092cf2cb55986ab7965f98364bd499f8a7f166e0774b2ec347039a402ab2dc92d17bd1cb6305872cacb34cac98e565787ba133a99fd6571836275c4ea96288bab0d3497a85fb0482186c2ea933f06da4ee2b2bc533016a09049c492f506b647a2ab8c09300614ec63709570a283196432891411d454e369c695f927621baa5cdc56b173615923dec7bd24691b3e30586cea747184c05e93a2a3fb01248fe44cd82da4ce432c84ccab2f17f4acb56539062135ab28c43902da134a250c5fd0941593e1a287c523c71ef491f487782da0f74a4691e28ed705b41ee876b10ee478e3e088172c9d21de0d080bd0c260f7411a8523232a1fc4a46887726120a1c97485e70402105c8f1476b82da0f748a6876b05324494b27c4d30cb23a8a2a9c691072e182c2a9564d90f248fa8cbc691232d21de2918876ac3317841fd45538ae2154aab5c26701aa098aaa3c20909ad4eae28b851b1fc921de2f788768ac71854913856303c24eaaa18c60f0c222ad28fbc14b034a47dc189536f8d1a51bc9b79430a7570e349d5440b88161beaa1ac34528695466115910286771bec37c85bf06750c660b38318a91b08d4abf4815902a134a2abc55706020e34ab5537fa60e29aa99ec17f0801454e115905b855a416a884c22f068a546a5f1c56f0f352f2e09691529077) (ReplayFast.packedGroup 6 0x21bc35b911709fa2d741a191f684e309c45219147160124c62968531042a07da47fccb7032a31b2416c03d0a6214bc04b80ff00611836045942a8ae705b4270920c8aab14b4298821903ed0c162aa860d105a35b461d8d5b11fe0c142b99199222d15ce61d8d5b11fe24cc88b430586b6350c18280cf01aa31e49c78c54860b30ec6ad8305198e330c1ad8d43041a14ac5a085ed0cfe2c4c2b9879f2b6a0ada2b9cc3b1ab60d6c6a1820d09be32840a38935126214ac3da875d0ae61cf418d8d87075e1abc99f811700fe03d4099457392622d042b9873c998f0c1461d8d5b0a5614b4298804705f2050469781f703f60a5c8ab81fd043231e46a18d87019e24c45a08cc70ae649ea182cc3b1ab623fc2968531060a453469781f703f60a5c8ab915900fe31e46a18d19298e4a64661819519c251e462a825d011250aa8a6cc3b1ab614ac29882f919864534099807f02a2076ca58514d9876356c295852d0a6214bc07e94b12922076c6c380830aa20e9c6b948ff809e0144a4b482d8aaa174c2ee85cb0a5a45349ed88ff057a20b413848ff8bba19c4552834311fe2b128a6c5dd0ce2485496f88ff91fe467a4fbcc3b1b260d6c8d7460d8a5a1554576860d13ee14b4546852b185e14c40ee922d168d27de29685d30bba172c15e827104ea20b68ac95b88c1b14b433892df28da11722aad14d0a5a14c413d81fb0a5627dc30681e71a620d6c1ae8cf322e22f149d9867f038e20b45e787150e322f445de94cb09fa15528b8cd2f1a521774338919f22e2527c626825f24d1527e6978c3b1a5614ac298949f03ba28c412d8d10a2e319c42ee919f187634ac2e58251296609d48b8949f82fe52ba4fbd14d0a5a27e44fb911708b9525e66182f91a5d51b61a18b46a76717742e58d2f04e248528a6c27b0a5614b48a683230a5a14c40fd83531a6145360f38c2f0bda44845a34c3ba62e0d5c69883571ada0d5c29685d306c2177498b829f0ce2445461d914d1a8e09fc63d81e728da172c1a28a8d296a09d28a6d14d0a5614b45c38b8d0ae215bc5c98715172130ee8a685d306c2177498b8357053e14ac29693b315da2bac38a8571187551b622e81e7158945361ab914d1b25506694a8cd6a76714ac2968aed15e215bc5754c3b98762e4c0f38af2a63f4c7c6815377a6ee0f0c1e08da6a6ef4ddc6db53a3876e0ed46db531f99e6154468753178a5a14c4a3052fd9fc6343a88bc5dd0ce2445a8a6c6d70a5a089429585ad25760f5c8a64bed8a5614c45f65215a42a0d1c1a28b12a57714ac2968225257545c62e985db0ce2172c589893722e228c295dc3d10b594a9e088818c91ff23fc48191b8a54748c446d5283989233dc12e8cf0a4d3237446d91b8a4c709d40ec522f90fe44aa8d7c5cb0bba09c48d78d56a38f08241068d12a35f35a46938d8705ce096c518519d841a036415d517f9b4213fc6ce43a98a5a14bc24083a8a29b19bc32f845ea28f0d1c9165117a372467a7f1d49719e13f760c0817b0141331e295852d198d34f636a84629a77176c2e591ae97fb14c42978bfc998f2d042b78b46987b037c0424c3785ae0d0c1774c3184324732608c52b0a5a01f403d85aa97fb51c44254bed843607625e6cd0f298233da5e5c3cd08012eee0059416971f0414a6445558d1e19ec2b892a70aa92e26a4f8d3c96d70ba4175901096930b5417d4b0d87a610d2577c3d5267d27fe1e991c6906f17a48ce46cf964a08c4ae244d589aa2594254895d092a258441b896313fe1b3c4ba4a7fa1d63a1420490e493ff135425b896490d719e458644d589aa258c41bc8012201164e35484470d3913564ae84e109f22004029804f092a0f7426a8503083625cc43589790c1e20dc8ce912f12c217b44b3859308ba2c9434a888d105e3f2491292a312e921ae03680710e1612fc412c6a9087e1a7226ac3dd00a6013c4118821053243ec92e84d5226e10dc4b089790d52124a400c95d100214344b2849510d629fc3258647095a2bbc4b08b490a06209441087ff21f611c492c839713fd29fe43588010a1a29fc5a4c5f912ca01ac03884e112c60f94a0d838b086a0fea53fc4950a1a2594435880114fe220c413850315df106ca0d897294ff1ba42f4871512e527fe4bc8a0108b921ae4ba886b0cfa2432435c97510021254912856d10d625e4438c68d285e2a3a435c06f00e2280438885ae9003259c33f805300a21254400897910d627fc4ba868d151e223441786b70ada15c4797845c90d7143427a480192ce01ac2868071100210d420a870b1402117433f850d12ca01b4038849512ea12fc347857109d61adc4b1887109c2498a400c9670a1a259424a867f100225d453f887f10f220bc87d8a8f12f2280422e868f10d52a3e307946c94ff259c95884e112c64b94458912b12192006400870b13ff143495d480192ce14344b2805300a225cc38789791002117435186d50ad120062f68b250ade576c44746cf887227fc4bc8a0108ba0e5c30586cf100250644b34a018c361a9cabe49ff8cf21a4421c805300a2183c8e2888d0ffe20bc23886b7072e15b422e9607244a25cc9b7896693fb064c7ee84091fc5275e2048e1a8b331664ac249d58be25462452c03f2a1d1a760278053092517964c8898f00611756334917e87ff05dc1ff455785f207b226fc0fd263d)) (q (ReplayFast.packedGroup 6 0x1142b78575239604f40a48ccb1b3e368c2878d6c873f14b41afd1891b3900061d6874f00020e7a0fac1811629000600081f506ba362a0fac64100221d243ae81f50ea20d7c1ae8d47194635749c38dcd1a351d460fa87510eae0d7e1af83551a8d1d5e69f83591ab91d4622c93a30c8214ac1e680110e8a1d449c9827b240a1d240658033008a01042988757240247340ed922b0e721f5c0a08cce8eaf011405b806f03fa1ce43eb8141199e03f45c641f58c8200443a28751272609ec3a4875d240a032c0198045016e14b4298827f0eae2e240fa8217042607f46b48d270fae37346db845919611d5e1fa866f0a5a14c432f83b7041e1ce43ab81110ea6051c231818b29b232eca998cbe8eaf0fd4020852d0a6230c43ab804f014203f40fd8c988eaf0fd4020875708b2048405080511a6e050c65d4c31827648cc0bd87578a5a14c464c8c9103ea085c0a08c9c8c830fd40228c67076e0d9462780cf041e19043ab885b82a648ca3abc3f5188a05ec6218753827a5882320c3cd07ea01046238641032a3112320cc47011e083c06783b701de011405b804f2402054c05080f501fa310c39f814718a245bc10e8c4d189609fc0d980bf27d21e2c3ab400187a2000406580cf10b60fd43e88c4e800314ac1e8866f0bba172c298865f0c821d243aa801110b60fd43e88c4f0ea602fc0478c4702f6118c13a8c5515de599ca63800118951d4e13d827f18623132320c75d0a5619bc2ee85cb0a62197c695864100160224047885b07ea311c0bd8463188609d457781192cce531a320c641008a02fc3a99205014e216c1fa863d0eba14ac1e8852d0b564a440fe821f18a2312c01b8dcd0fae310c22c8c5e90b731742ed85dd0ce214ac29892dd02fa0604b33885a9a5714ac1e885db0bba19c429887d1162a4b740be818104d2216e8cf8d771952365468f464184f630c43208d3504fe352c1ac8d8a8c8309ec61883d107ea1f443208033189a09fc62747d18a5614b43e846418c8209ec618875d008a34a469883551a5608343eb8d3708b232646e694911a211906022827f10b619046a38d7d06aa34fa6bec75d0a56177429882030fae353422c8c9b1b9a5954b338d128faf0ed43eb485b8a560f44296925f06ba351a1cfc52b0a5a34141e683f5189200cc04480cb014e1d243a28751017e09ec1cf8c3119e609fc67b87d18c82497a1cfc75d0fa2011468783b710b6341c22c8c950d8e32dc1cf8cf9028e084439e439fa62e343c1db838d263e0e7c5eac46b2875216e1db80450cde197c24a885b08c633e4a3f8cf104163cb426f8cb68e9f1d3c684874f17a933861a286f097ab105458a85db0bba19c40be8181233e35f465692dd0a5614c40ee8d951a451d3e2ed838d082a0ecc1d685dd0ce214ac2988bd50e9e2c540be8181233e338464992dd03ba336c6cac2ed1b272c0c1a28a209a8704845c6474f99b21d3c20a8b158bb6172c200474f808231fc65b817f192a105406885310a5e1d3ca388b1509c21b1cac584228e9f14ac296807100de01443a7898d263e1b542d64b1599fa25fc8dc8b9506862c525eac5db082a19bc0b384dd1a86138496e8a570a562f542ee86710a62467c5ca8b1503ba0d149164d6d88fa13ba6a1c66f0bb6059c26e84150082177433885cb0a6214bc6a1919f1ada25745cb83e7035e00c409081869adb05b41a292dd14ad350e67e835d1ad934be29691889a035214037852b0a5a26ec4da89b90ade364a671c609288d33266d584091b4532960a9935898ff013c0828fdc98b31b542d3482d8cde197c231474f9a0a341c0278053276632dc90e8d02875b366c6a18ce30e9e31fc1d691730a1e53f4680819319911d3e62c8cc9009a34bc652882d0e9d31666978ca5075a451c6cd474f99c648340c78d00875b0eb48b985111b350eb66cc920d1a0245cc27c8d2f194a14b42978d970a3e0efc06d8d4319c6445c0bf8c7f18b200443a787fb084610248ac8d95075a33226a1d20d1a02350c0b38189241b06bc8b9cd2f194a45cc07e927b241a4ecc94c5173a4f6483433285db0cde172c247917329254ece332866f2653013c029848ea41b49ec6cd847d199234bc652920d0bb6172c9115299807a34ec8e45157a2ae08ea93dcd2f194a5024664927b109605ec906527b89de366a934c9b909c22732911c181080548368ac8d00a35f0134994519982ba45c61e984bea2b334bc652818f0326338c88b8c7ea2af14ac2969498a29b03f48e4514781fa538a88bc04d10593f76298852f007655c26c6c215051e47326c3c20f2a11356e148929c9a874e3c0c88c7e9a5f044468cc66f0cbe119a577c2250db62bba1d6c4850759044e07b8112987705ec07e8c3a998f176c2e583fa9943088c31f85aa9877013c0504b91819a03646394b8d807a3f724fbc5710ade0e0247fc8ff031e064463549358ba617740268051054d135e12e942a860b18ac8df945a84e314b41828b8d12b2256c2958b8709ae1c5c38a8b7f172215bc13889f7038e488c2708bfd16ed09c618284d70e2a1c5c5bf895912b61b54a3b827106b60d948a48d8d19fd135e29583050a5a2e4c26b94b904e352442958b870bba172c13844d78a5a0c145c6868f0a562e1c2b8867f12b2256c61d8d931ad20d6c1ae89f71b0e355c68781c7041a036426b92231062) (q (ReplayFast.packedGroup 6 0xbe41d48cb68233125441640a98a5e003402680410bb6172c29884591a0e02a46828401077e037c048803101fa047c65b913f2922050c0fe82250432088c6788cf919e633dc01b82f9036603740f440a98a56003422c8d0707a214b41fa863d231245743e88c490b56340c67c8cf70a3207f402583b5029e0dd2006c04d02320f34072800d02b657bc22c8d070a5a46240068d8d263e128c6788d0f0cca14ac32f8cf90dba1ad40548c2d039a2d120adc119001a190c1e680e50cde197c2318517086900361fa84a319e219bc32f928302b60034231415b87ea312467b80d509464a0c687852d23120f340728cf10416010422c91170152336467c808b02b6029c8b7874919e64c7c3c481b303d609ec93541199a1e128c678820b006e01340208d050782046422c8d070ea233dc5e680dd0ed63cb465b80fd2392172c1f3476b81ba116468387f71a1213ec2144751823211646838d051a1e013402086650a5a14c4297865f1b1a33cc3a880d71892024401880fd196e0d8467c86dd0d6a0be45c59189263d1d462518cf11b1a33cc0d980e30232116468391171a1e34141e0820b006e013402085310a5e1d446248091006203f465b814303d20be467f835719f11d46679804919b2343c68283c119e2082c01b808b0ea24e4439c475188b2341c0a7836119f104666878d050782325408c8c4901ae1d443b58147029233e4b178d068ed7128c6788d8d19e60124687820b006e1ce4902876b2a4e33623b5c0e31ab633fa3a8cd050232312406b8c951a1e0f042518cf10416013402085d30bba172c5e68645250609cc4688185171e32dc09e88628233325402680410ba6172c298852f01be024401880f50ea204ec0a3813d029233e465b8d07079e58bc36c8cf7179a191408c84f9097e11f468547519a0a1d4406e8cf7296a0a4467f47519a1e128c678820b1a0a0f043a8804d0a5e14c40208091006203d439f8c948ea319bc32f804b008e340c65b83c50752118a251cd0f009a01042e985db0a56172c29685310a5e128c68283c10ea233e410887d7192a4e1c01a814719ee2f34322840101ba037c048803101ea1f8c683876b0d5e1cfc4f889f713c91dae1e78d0519ee03745e68d0f07820104296876b095a12f443a80851a06084c025931f12d11f8e67c8d0f0cca197c24a86b50dba1daa3ebc75119f2343c25186650a5614c432f8459222e341c36e86b50ed609a40c4476b8ba6172c5e6864507011d4668784a30a5614c410e81d90bb64b72251d47f07ea3124251825117da33dc12f8cfc894733e4108852d2312340c1db804b07ea31240548459192a4e1c0a38cf706eb035443140a987ea3124337865f1a0e118c1e1814f0d6a445c66c9139011602a43a4920706ea128c27c846b09de342a006c459192a312402087510ebe1d2c3c080ab015203540068cf727ea58bc67c4751992a01343638cb7171e06123a7c22522f516461fa83cd0fa214646248cf701aa11645778c9519f2051c05587490eba046ca48947c8a3314ac29882512cce4a0a08ccd051a1e0f042ed852b0a5a037410784290fee1d743f18119022a1b1c09d8147196e021467c83a9042e087498f8cf1185616440e692dd2b31143e296949d2959039e2ed866f0b96197c073846289af030c062808704f61c442798c631a4a135c6a9439f8a5a01340288c81191e321c638855124d1039e0c0840080030eb400080e7073d0d5630385e710a9039e1d6851903ea19bc32f84630a5a462466480410bb6172c1e7840102fa1d3c33786710a1e176c26e8d6d021e172c20080e70bba14c429783e70062467c26a84f30a6201bc29581db0a1e058402284ef095a0d5468089350642531c44b88e312421dac48e43558a6201bc29581db06aa0d3c3eb474f8cde172c2ed840102fa1374388850f09e514661d680410cde197c1e680ef07ea1d3c2318519086a1d444548bfc8ea319bc32f8463079a03bc28c843507ea1d44077866f0cbe118c28c843511530d74388827106c624d403785dd0ce214ac298911509aa076c9ed94c711c622a449085ef068a43da3ebd4c7017a238a3a8c66f0cbe118c0b0852b0082177429891c12caa07741ae87508eaf03dc17c93ee8ea302dc2e985dd0a5a1c4415184f31842318c6578d811a4a022413082ed26d91d3e1d683f5016e010461d83ad08b214b48c483f50e9e36cc3378665091e02dc29585311a8601bc4cf93db03b6244c45b81cd1a491d3e22c852d231219bc332848f0bb6144c0bd84dd09dd0e7e29691891a0610246828d0b07ea312400887490eba19bc32f839f192a118c0c286c729fa32da1cfd20707ea31240658033079a0104295853108b2341c1da839f196e11b4796814303fa128c0ed86af19e24cfc1058d0e873f048409180b7009e48cc0504001875a14b4000839f2312340a1cfc3ad073e0fd46978c5b00221d243ae80b70e9e332c0278d43194e36241aa8d5f1ae6051c174811a8e9f00443a4875d032a1b1c672817b194d15d602986650cde19c4335865f0142048423183a924a50e7e1d6852d23120eb41cf85db0a561774338853103ea4b7458a8ca72cce05f468e8d73233e36521cfc1f5073e176c33785dd0ce214ac2968d2f1b4a329c58a817d016a13746b9919f0c8215d422e834514b9190652d8345173115d601a83c101a2) (ReplayFast.packedGroup 6 0xeb41fa800d079e0004020855501ce58bc8e18159009e014c08c87510aea332c6358cb91986102417689108aeb00040a285750d8d1d463a880008233014c0288043009e00040ac917f02321d4664181931999046600084ff0766348c6688d3903fe1d4a073c0010aaa05141d6800d08b214c4295826901ce531c08d875f0ea21dac08c84ff1a4635946dc82092916368402587e3876647e208cc0010aaa0514298852b04d20eb40068459298e046c3b5875f01ce0fd41e78d611a3e08246d5948b023224c42a18d9d1b5e1f5e1db91f88ed70eb41fa800101b605646c5829129691d461d6800101d20fd43a880db02b2024406082911b151d461d6800d0aaa00040a285310a5609a422c94c70e9b046c2bac75b2a2515561d6800d08b214c4295826901ce03a41fa83cf000201046568ca909fe036c2aa804f02ae0ea48e18085194e32740fe804b0766466a2aac001075a003422c83f51952036c65684ff0a6214ac1348c9719221554a638c9d1262082464c82f923ed155600083ad001a1164b17819318d114762958531294a09a491545198bba14ac2e5853124c6344a287c0e31ab5135e24784ee873f03e439f427788663042112c225227d02a6027914c81430efc21191d3093d003600083ad008219bc295852d0cbe02841e884630246524405483f502fe02c428c800d267e16ac8b0804f009a010c02886af0c4614740ac82771b4e34846cf8c851a6e0ecc01b840926e909de42c8ce7031e3332054c0a10cde0eb4a48865f08c6048409183d10002176c2e58401073e1f442c880a91a9a353c689814d09fa155413b81ff1a5109de1e887d11a9a14b42aa81331a52524c65e804910ea09dc6a440a98cde197c2318121024604cc1d6804101420f44337865f08c6048ca4885cb0bb6100428780a900021f442c8839f0a5a524c28e887509ae333c690825d01561d343d185751ac6467415b86230326063c13d8c11190a4a7467445758a5a4572287c7d10a5614b40fe91c7040e08042d58d152b52344226bd49509ae09746918cb91a3a13f413b44d7a92a218c05583b5240a36843b984fd034902a600080a10b96176c2008c5f18c213f40544277876a09da054c3ad07a21f4462794911896081c1cf80a8894706942a282b6815300040a683ad07a21f442c8852d2312316c02583b5241d0286337865f08c6048c0908133075a02a429583f50bba14c405084a327120772251c001019a14b41d683cd292621d42ba851d292a0fd41cf84a318ce317c6308c4518b6312c27e846d0416462a251c3ad07ea0e7c00080cd0a5a14c400887490e7a07f40fb922a814314b41d680a9079a524c43a866f0cbe118c090812307ea000429585310142445c25193db03b9028600083ad07ea0f34337865f08c614b4a4988750aea135c020852b0a1e128c77080a08a1f000406980330a5a0eb41e6949310ea525429783f5008214c402680e50062021404381fd0a1d135e6208c45222e135a2c8c0d901a6313a287c51d0a1d15d69d18d9f0786369228ec14d027e333a287c739240a029c62284d7831e311a251c39f292a323c6428c8718de31046358c810786053427e820b01a609de236918a815300041d68db126ee146426b851d02b215d40548c8518de143c25140a980020eb402085cb0a6214bc054814d195604fc66780fd009e0f9c01840a98aea00041d6851909ae14740ac80a926ee09dc2c8820b041e0d846894591875a146426b8591008a00046d8920e8b2300dc073839f02fe336a2bac0010a3a02a4647827719de064ca0c44a3829a00dc251454380960124699451d8bb6172c9c7840082b719ec96440a9875a146426b80a902b51466037800c89af176c295853125ba07620adc00102b2135c9bb8db1075a056c6478c7518de084401b920f0a1f010c00644d7829a052c6b1415b905a00042ed85cb04ee4cf40ad44a38416483a1cfc0370066312a13bc1910001056e0c984df1965056606d94c481cf00d401b8c9681530eb4026800d808219bc2e5865f08c60f9c09091c880030eb400680a900020d8c02680e102b60e7c0ac818104ee172c32f86650bb614ac29886dd03ba0d945e5835d035e06040ac8041009a2ff407086650ba6039c04284a303fa1c2426b871a84ef01042ed85dd0b9609d413b821b17960212251c54308690e7e0ad882c86eb08349f7415b81c211640ad80c283eb335c1db8cca82b7024404b818a822f14b4a56850f13ee15fc5a140018152003400083ad022e19bc32f815b0a36118a0adc117191e056c6438c690bba14ac298836506c631e4639911918ea07741748c6f04b607a651284e1144d056e020852d0a6214bc425947102ee31e4028805318e232042a89218822f01040fa817b109606041e6851d1a8615d41cf40a980020034054835d18f502a61d683d1023200342e985db0bba172c02680e1022e056c0b08401227e024410c80a90181056e00680e7022f003407083ad07a214749ca40a986ba0a7a006c001075a19bc32f8c6d001a0f440548119023e045c2c88462823f1b5c95d41198a5614b46504117875a000463680a9001a0f44337865f022e34f499f411799f233dc1068d0501ba32540a380350a5e0f4402680410bb6172c2988219043e33cc678947d009204646838401012200c407a81170ebe1d848fc94df22ea)))) (q (q (ReplayFast.packedGroup 6 0x1d7408d81db02b248ac98b948883eb07f4107820b0a31047e0028063001a000408f855518c6522c62d411f800200142e585db0802212c0c983ad001a0f3c08f8da30752334a08fd48b199653f467240a78002003400280a70b96176c2008063028a00d4025838d0e720edc08f8555030a1d243ae86c702b233bc6df94fd03e90616000800d00c6172c2ed8401023e1554008876b02b314ac296835e823f14ac296835f18cd001600284f90002018c0a2800b075a00341e783f5023e055c1d48c7f22fe061402580a729fe1ecc3af815909fe352c6d5847d057212fc6b086af041a09dc18d4159875a0034031800107ea047c63f818529fe1d7c00283cf075245fc0258157009e051401a80411b520ecc0c891f9190e07f461e411f875a0fd4002800100c6051401a800b001a05643af83131b52353c66880471b72522c8bf83b323f2083c1068dbd023e3592189c3ad07ea05643b087b90ebe00140008063028a002c00684ff1a9633346d58047291645fc15c8d61041a09dc1898193031e0be46418d8b030a34d406f8404857300040318145006a0eb408f8daf0a861f5a13bc2e91aed056600280630002056427f86c71999056603186c719a1029e1d6806300021d6ca7f8005014e1b1c0ac83f5030a31fc66684ff19a10616002800119ce13fc6754159801a311c62294fd18c500160008063028a00d400583ad000a0fd42c881850aea05643b98775014e313c6c38c5a82b300041d6800507ea002c2c88158830b00041d6800507ea002c2c88063028a09dc0c282b92a250d7e31e8c5885730004005859100c605143ad80a70236314417594911895061600083ad000a0fd4005859100c605140c2427780020eb4006800507ea002c2c88063028a2bbc0c2cc672a26029e902875b1776029a002c00b0bb6172c2008117030a001415c8daf1aae09dc1068d6885730014005835f057208441078d3e86bf0eb429683c1076e0d7a15cc11700c653a400040058b96061408b85db08020ae42a1800504ef10c402583b304ed150e005852d0a6207f40fb94a484ef00040318145073e1d4c6778c7f19ad001615c82770766012c00681630b96002c0c28117075a176c200800100c605141e78041016245bc28e839f0ea6001466e8c7f197909de15c8277001a058c2e985cb001606143228117075a176c200800100c605141e780410a5a10c4058916f22ae528c00284a910ea3522218c00d1b4a522c6df4005806a0f0431384290fee1d7400242b984ee00340b185d30b96002c0c28645075a176c20083cf008214b46a58daf041e02c48b78d3500920ae41db8d9d10ea12a48ab42b98002045c2e585db0802018c0a2839f0ea6339c63f8ccc84ef1b640064185801a0eb40c286db2575061608b800100c6051401a83ad001a0f3c295852d0daa46042d681fd043246242a181850eba1cf413b83b31ac2373468f427780c634746e68d5e830b1dd408b800102b3018c0a281a4822f002c00080db01b2352a073c0d90349018e1d6852d23120eb400684590002002c64d80d9194e039c65483b3195a13fc08b84290ff61de43fc87a30b96176c20081a500c604fc15c8c9104f631fc6498191296a31a208bc00b075a003422c8c9b0a5614b4311862718b232c2073c00100160eb4006845919360364295853107ea310c0738cb115de32740a58117034a1dcc90280ab04a20974b338c96822f0eb40068277079e13e49ca40e7875a003422c83f5188600cc000804b0016326c06c85d30bba14b410783b7022e327498b80e7193203942188551054231a4008827f0e922b840d0873c822f002c1d6800d08b2326c10783f5188600cc00080d9029654243a480112a4e31a47878c9281cf0edc00583ad001a116464d820f07ea310c000804b01b2067c020816301ce31a402689ff043a325c12e8863030a04fc5c78c9081cf0eb40068459079e058c020916f19321544621800b1936174c2ee852d016e004413f82a10e9223d43c4808527d208740d98c9680170eb40068459079e01042ed85cb01ce100407887d1001632c42ba8ca7022e08441028c9d2a2e326208bc00100160eb40068459022e32740a580e71886034c01983cf0b96176c20087d1196205640259142822f000407383ad001a11640058c4301a600cc1e785cb0bb610043e88cb101e20104b1791c318d2013c0218053002232446538749027e4ef2005c159075a00341e785cb0bb6039c20087d1000214b400580d3019a319c62091891b1a58bc62d8c4d270e31442a88c4b05d62ccc21784b7022d002e00587510001002e1d680e70a5a20b400588552312316a42ac82d001600042e585db01ce10042aa8011109700341d6852d109646247878ce490973204a458c8a905b0eb400683cf0b96176c07384010fa20004633855500221dae6778f0f191d002e0258001028a00d42e583ad001a176c073840101e20f3c02083b70ed61d4c39c873f0eb6002c0538c45270e013c62591c31b9a31423b5c5cb075a00342ed80e7080203c41e780410422082c102876b18a2545c626476b875a00341e785cb0bb6039c20087d10002004499d825117da48ac6c68c6e8ea305140ac8cc48aeb34bc1d6411981e204622aac0d329fe4d7ca93415989f2172c1d6800d0bb6039c20080f1079e0466321843481cf03a4298852b04d2) (ReplayFast.packedGroup 6 0xbbca7891d1039a15b42a588f084d748ec135435f86be254c2a3923b225621e487d826b151e1a34895887921f6006cad788e68a8f11c42f8801b11c2490c484890f2476246c90f93ff122911c633c868112550d7e38a895286770b5428c4271a28a43ec19d40df911e211427140758d3250d201ec6030c55006e00d803d007e02ec4a6403d803600f406f803f017500f600d803d06be222c13884710c1e010403a803f0b8a261c2ca854a88e3452c138435f80ea0104263912b0b5a151c48f403d803600f41af4465808e1d4a1afc03f0176247a01ec271068e1a048c9401b8b3a158403a8271007a01042328687003624fc4a3869708ce10dc22089430cfe4b6a00dc04100ea00f4232801b133609c434c868708c2119c24a843706be1ff444584710b8a1bd41c6861d0b32180c4e7435f808200f403a868708ce10dc13886990a4619fc42e82d51235006e138869900ea1a1c00d888b0a4600f4020867f2562138423384370882217416a89148037171430e82710d3201d4020803d08ca006c03b86f52226183c1af85ab0b5b44ac492456184e2158434c8075008200f4232887921f617142d6911304e221e487d89a324b2263a2e2c2710d321bd4592860f131516b60208077003601d401e84650c3216ae1d285988ac301d4020803d08ca21e487d8271127e496449d454387ca5342267c2a3231e0a7206fc0df118901d62ce8074880b0c2416a82ee86bf263c91888b280eb09c43798073007600fc020807701761c6c1628619246217d413580750ada19141af89c7080a26cc1f294d286bf17d4918803f017609c42b881cf06be262c4e588cb0c1e487c3b389b7068a0f94ad3845c86bf48c401f80bb0ada073c2fa82c50c32191420a852d0ac209c41af897d1172183c3b3834712290d7e13884cf1306183c1af8766899f19ec138868d09c24b6c90f92d70a06196445986b52bee243a202c271130e487c2f4840484d700fc05d89e90bda08ec039803b008201dc4c9921f04d626f203ac03f0176073c03a8983117a183c48d83470ecd01d601f80bb0082073c33c868d007a01d435b849508c101d633c886910ce131c87d86e909c201d4267865f22b62a3c4be43a980ee01cc134c03b008209a2138c3a90a8609c438d859d807a00ec02084610a2e0ff22c8cecd05da420a138c3a90c3224cc2c882710ac248ec4e184e113b501d603a803d008201dc2308467247650422c8c3a90a8628142ba89ed0cf64a8c4ac82d5061257da2bac03f00821a242f9854c8ac3133c8ad4543807a0104343859d0752270c4ac83a9007e02ec4f6867f247a276c2708041007a11944d6869f08724c1c46d893305aa596228cc5232415133621c865b25ed10c612f8ffa880b073c91889e2875b17a437743a9808201cc01d80770e261c44134435f9236037c1a388bc865b12442e284cc8627065478042b99f0a0bb47d742b78ce6119a146c65d0cce119a139cf5d26c63bda135c3e504d509b60a58ec684d7534c1fe4269886a0ff20fac1ff24b5073e2f685f11189061633c944081bf0af4ab2405585ae0d0cafc4007809201149ec8f151c3a015406f81cf1b9e07d42fa85f922ee06147868f5904d23c7412e88d1118e001c29a8f5107e63d0a134c0e32b7907d62fe8054839f037c02294b51c39061610c83cb0abe16aa06fcf3500923c540228e1d051e3c7406f805500923c54128825b1e1a17e48bb40df808a38740248f15051e3c7413d800300ae50ac9c78dce80ab011470e80491e2a015414b8f3e80ab011470e805501ca3d4406f8dcf01c63c7403d80491e2a4f640f981f927ae06fc2b0855f1e1a09cc7ac864504ba001c4684055808a38740248f1527b2335402a8184800f001c3138f1c830b030401480270132026c8bc957b074d01560228e1d00923c5466a8cd30536030a003c0491e2a011470e8cd319aa4f640c2862300923c540228e1d051e085407182d1000e0d84792400784da373c0228e1d04a2000c02a80570efe012478a93d9000e3354669818504a209ac79a8f0d05ce073a0c2c28f28ca15848994159a732530a031c27f056d002e1758ed8800b00041b985db0b960fec002815904ee06040c2817f03ea14c4295826900020dcc0c0800b25fa19c40bf85dd233e33f42968d8d00c64c7c22e8343167506160ac8277000a060467b80cf18da04840c2427780020dcc68c41f591fe33620c2c03b0a6214bc8d7415980020dcc08bc5db0b96100a002c11701a600140668c412956315c148926a822f045c08fc00106e6331a08bc531000a0334296938f022e0a3463d4117819a4e3c08b806319020004002800b191e14c4295826918de14d4638855106c2321464786650a5614b432f86dd18ea1ad46164117819a4e3c0318c81000200140058c8f0a6214ac1348c6f0a6a00ec064852d07a6045c635893118e215444f091c318ea0be45c0411787a60004066938f00c632041b480050016323c298852b04d231bc29a803b0192013c0ab91c3010a31d410a8c710aa2017c3ed958680bf06cc030805f0f161e0c3ea81ed29ae0c242c740a78d320b6419640638a5a14bc87c400d85220302005c3d50fa100162c8938f172100061d68001001600142c883f5022d001600083ad001a116400285cb0bb610040318145001614ac298811f014e07f40fa81850e92)) (q (ReplayFast.packedGroup 6 0x844aa349b3806a051406c872a935b224444184e126a1268e1569542933702d4ab492dc932717e437185e323460934ab7803084cb17ac132453b806e00e42f6853a931f0754057845e846308c43cd498b8882587a4c3c39524e114ee33f853a84cb00cc01b82649307080417c80a985d24fba00dc01b015125f600d89fe802f006c00b4971803659024b4c01b2c51256600d959a92a7006cafd4951803654d24a6c01b22a9113600d844c928f006c900471f80361c7a19ec01b0679250e00d9470927f006c8a4493b8036502a49ac01b24a10b0e00d82c29267006c92b492b8036480a492c01b23811e6600d8798923f006c6ed491d8036475248dc01b2391245600d916e8063006c01840858036021247bc1e711ed243e12f825b1bb924260a088a891ff1b7cadb48f78e5a08c6118925891eb09ec93595fc90bb148c34182d510b916fe2dc85bf08161ba2478c40b28b520e600d83d310710e5607183948a7317bc29c47e380961f8a031c0cf00c501ce16b80728bab19cc2ea48e7806e47f22a9c67b0aa511de34484768b33012c2cc48e38be23382470c5d7259d236e30891409077182c41d48d181f252f2006c0e300191fae1a787ea900310fc4004007808e001a2c9c4eb0b2521862fc8860919f175caf848cb848a54ba462c67d2a01230633d940c917b19f49a448b38cf6504a454c03925551fae11e87ea90ab006c1eb822324051f8e06d87e29097131c89282d7280616e419240af80360e2c22291d51bb602bc201482b964a479c4a847d78322386a3d1c6ab2af91de6a37882b27c11d4e21f84ad0cb519b6336877907ca1d4c39989ee8ea719b43bc83e525ca415446e816702ee593c4bc466d8f462154425877900a60144010806f0cda107420d841707ca415445e88a9118223142048f9525ca07647c581ff0ef20f9482a80530086013445987530e3637f42fa87d6918b059c6a2892c91831e8c42a866d0ef2212c20d83e520aa22f44548417083a13fc0d08193125a222c26388c10bea563c028804d1c9a010c010806f25ca0764722803703fe47e43af817f0d8e3812460d2b113cd22a645484ff117122f60b3817d25ca05dcac785f513ce25ccb2788d29173014c026804f1c16102477c48a980a6013402789d71e9119b642588550cda22a43bc83e520aa05dc972816711661c6c2fa83fb06e622e44648fd912cd22e62f6867f00a60144496888f111620c426385370a7648fc2b682ed2c0e22e4b27890c917323642b888cc91531de41f290551152563c2fa871b11671104937880109e922a6029804d009e05fc0be8e91032637f2336c8550cda1e8c4258779009a39fc27a84472236200438d85f52b1e05fc7018167009a013c70b80511c96008403792ef25ca05f436381d91cc238dc3af8e4309fa1e041768e7b2976535cb2784d4912f04f49e1486784024a1403148598cba1984247466d809a013c336485590961de44c484412272059c97792e512ba593c45a466d9e9e39f402989fd00a601341ae866c90971de41f287328f471de488087a309e92006029804f095a1a9424747f7829a052c35d47a3888e2614307806d00d6014c028801d009e01bc038913907ca1ccc8ff87a3091e1a9435593c7129608ec4e682392296223c12995150fae259447785c90ba20d2c39b47d782fe563a3d1c06d00de01ac03883e50e6647fc24a84ad0f4608ec9b789d28f470f9489c8447220201b4035806f00e217d4ac783fb071647fc05a816711824bbcb2788008ef313cc3d18779136226141ee87d70f7224b4446888b105e0a643fb8053009e064c416cf4b08123d423fbc9b100a60144026804f1c9e38740c784d30c96194421c899d09163f2424a823b2602252a3ebc053009a1fda3bcc053009a1de4026804f12fe13847428f570326592c7f647798ef21f5c3fcc7b90fef0d747b047d7809a013c27f87d19cfe064c7a847b980a601347f28e3d08123f7a3d9c4fb1fc91e8e27989df138a265c3bfc4e10ef3014c0268a7e8ed711f46c7448782aa04cc09b848727e50c7600d831c8ebb493c06280c3086a026430c928c8ea3006ca914599876e166237bc03301ae1cea36dc07d00f616ba336d0c31cda1024864465b8d0e118a2eec3b9078243622e2c27f207916b62f5822b055a098a1cfc341045e0b5c0e686830bde220443f887910621e3c3d39145223a098cab58c3705ea0cac1de820d028e0e7a2d5c01b0cda44b48f8459d85aa0c241d44599806e4d82268c7c31022206444284d10b6e1bba2c8c26f274e09d22bac01b009e48822b0d1e3064909a671f827f1f3901de05e8e7080e71a041a191a08037006c03980770b3a09a201fc6812be500ee2f491208037006c01d8711126500ee388803b007e213400d88db00360d1c2ba89ed039a006c01f923b2c56276c80884e11385151e11a8c1a87531a0c99b400b801616421afc1e70e59073e1748eb880170b9c005404186860bba00dc59d0036188c1d4401b8082006c2a388b30aea48ecb1581cf06bd151e01d803f2ad24542238c6150b31006e020803f124a233c05d85fd13c617b400d88f7224248a44b8435f9172487c45e42ef846a2fda135c3450ded01062f8801b06be1a6402088f7124a184434095de80831c5400d803f008211c4135854722560b54184834710fe21e43d3882f21f6) (q (ReplayFast.packedGroup 6 0x3c6a318c6311c5e032c6e94c959f4a3eb477983c108c9324e73f84ff1d0932460c98e569917052c09f8e8a990f0c4c5774c85a6f64de472a4c178aee305a641d4d9030d166606885989903320483790749903140427e907098bb31746ff4599823616643af463181a603346e141ad835206b4042462f8c6216cc3174c7f8bd219e463f8630860b17a433c830498ff46fc375477b89c21dea63ed23f0cfe4df263dc2f929c10c6e0a393eb063531e61249255054131d60678e3698e716bc500808498e30ecc8714c6f80a60f140424c6d98da13fc28090f098db43b427e90e898d7011470a4c69819e03546e04c67876e1192631c1931eb131860c98e9298bf064c6e74c5d83263a3a62dc1931e8131660a2811b2306039a3a6c1450e99315e1de84648f6f0f0c3db4c558c4610d2628c12f0269313e2c4920e989b121409c4c4b86ce0d3c38d4c49828e4fb408d4c47806a422c8208147009252a2622ceab08ca3c0a621c685227531060c78cec987b30f46868dad09fe36ea61ec35d1b2130ee36f86e109e130de02480451c5930c66188c37041e08048194c37986240ac102904e9863080c108820d206124c617482ed20010a2606680d301b608548c78289230a24c47348c7d07ee371a615c21503e530a624b92f68bab0b842ea4c219f9a39ac0c98f3a98371aac2474c11861a0bf40a186ba980b3ba47ae81931c452ff61398191031e384a189cbf70626063c70e4bf79ec60c4c71e4beda3be02925e6c1470e7d1d961bf80308ea317c411583dd0c261d4442388171102497432593268ea3195432494428e63106c30283dd09c2103439895f2864b0d1411785f10eca0c92053c16d014d057e0af80ef0ea116ae33885aa84d708bc13549d1a2561a041cf89d113ba01d44a4439f910220c41cf934a93a344ac440883126961c44387823b0afe27441cf4bcb87ba18146144bbb8be230125ccc22f068a4f324bec04d12f92e460e18674971f198c339845e971b05240a6814f1d352e2e1ea939497130b941848380862706441894b1580fe57b2577ce211eb6064c7724aa7805600941274a5d804e2972544c1c103ed2a1e51d812d14c92a160928e3b031e064c7144a839c6e3e5c13f8fa494ff0b5c16c8b0094f3433480b8535217d1b9616b86e4894f0efc2534a7181c60212533c1c3049e297601282e294b7014410c8084940b06f40ee490f921e2812526c6070c0a18045654a3da8aa10c6218825b04c237a2218c4311bc128a605e86fc80fb01f404182d0942b1a94b194a05a01a09746f749ff84ba37c21a0ca9514160d0455349f7a8be077c160829e93e31a6417d48c981f203dc77448c79de2064c715472f96ba0b5458946e585aa28ca32cc8c7151219644968a5a8cb327c453888c902ce1cbc53c89f7149a231c544888b0532296c1ee84d30cb21c5c54344cb8b6e192c37284ca919327c453888c914b606d44fb8a4d147a231c544834b142a18448a5888d0ffe27fc44787f10e5e29e49748a052b1127fe3978a79092a12a497b8a66919327fc52d843f1191281639781af14f123264f88a71118e2a240da89f7149a0d2c50a8611147a452c44787f126660e343978a79119206bc9f88187031204840568031123e50524ffc8c713e213da397c72f14e227c64fb89f093fb1a041a18bb693ef231c54489fd150a096444584c713ed27f64638a890e2a2a1c11c8a3c92db402c83d82eb1d9d0fae0b6896c87d30fa41f58030836b23240da8a71067a27f452641b5836a1cbe4638a89147a1a6439784e1150e1c5454291131116131cadd8681145106d64638a89147a1a644648a790e2e1c645438a85047219e4526833d14e206d453384392baa22344458a29105e22f414c83090d761704269849513fd06d653c8717150e232451e88c7151208e4526833d14e21a642548a2914b6572c1ee888b036a0a6426989ff82ce0ce48eb824d0f3127f64638a892272059c891834314511cbe51e88c71512138434c867925b6443c3978167118e2a2411c8a4d23ea285432c91d093e34ffc52649ed836607fc0e893990d8d231e463871314f1231e388870f150e19e44638a4d13e256ec43c91db228a27b41a78707142a28f498991ab14e2059ca2749ed8e221c3c543867913e256ec4408845266a2a144f68a6714b655b42bb8a830c3650f4a1f8a7093db1c443878a870cf227c4542849713d927c64638a4d0e1e2a1c33c8711266a2a142708a7107ca440452d8ebd0e0e299c348849713e227de3ec8a2893e3181420d888110fe220c422882f104e18b435d8509055244f2463c8c727fe29c24f6d63b14b5231e3878a870cf21c44542943f14b5230e06380c5004e01ec0f9487b841a483a3bdc50710f61bba32cca290872299c32c888b098e223441787af0d1a19e40da84e12b764c8c0b391f5147a285418494f10ada0bec0f081e7244e2a0a0dac43914ce10f421d86590caa19e4446882f0f4e223c3468a79095228f418494f114b61aec30783dd0786459c179820b036a211c38c9334836b232446188c7036a07443bd871d010e08dc3cc92df142927a6107918a93cb19d422f83730001278e76b82eb2025276e18486930d75275e1dd8376939f28941a28b069397583423149c7895a12a411d484b8686212a4e1c52b0d0a19d24dec9ad0df21bec40c9356936f) (ReplayFast.packedGroup 6 0x3a416892790552330c153945f017616c414a82890c46517c05d85b102fe3ac466186df00324afc7ea917918ba11443ad8773034a06d40fb84ff23762e020fbccd10412084481441b588a21d6c3af81f70842315c53c81b5057208b45858589068a31fa0fbccbd09fe21aa00cc17f0c46517c05d85b103ee00640d8806718ba11443af875b0f021dcc0d2842118ae29e40e982b985da0bac83d4289992a232c144429582fe086493c945f052a188c05d85b10b5232bc0bf8eb119861b7c00c92bf1faa45e411682b9057a333c2c58fb8857b1ce46558c450f8e3a842bf837a85733f2c0688e328033188ca2f80bb0b6245942c14017a71e1c3c38980090e0e046c1b3805d002e02d4311859901d205fc10c849500fa0b443b092111986333467b81fd0436574c23c92bf222a0fe4adf80f50572322c64a8c5d08a21cfc3ad8773034a10842228a790669005e311870f0e260024383859902360d9c074805d02fe086438182bd24f20b0400b8ca92422330cac989f7054e00641d7858382fe3ac4ac982b91916325462e84510eb61dcc0d287d110d6160c5c0cc5b1d0121ae39c846519591f46228875f083613fc7318cbd19a20ba46c942b982fe0a5415c8d9318ce37f234ed4b517f9136e233844109dd025610c829d28d60a8c02885e1012a091448e810f00620dc423c82a509b5046e9c7811a888b421479c82f920750cd65b88b81170a0ade270886a823700243838bfc80131c4c02e8623001205fc146811b06ae1664aa2870882370174004817f051a1c4c311811b06ce1c2407485c90bae2c341fd42198cc60ada08dc05d001205fc146929b01261b7c382834d0516119c32f811b07ee02d48808ca1049d046e31187130e1e0d6c62581c3001205fc02e834d0516119c34480b5012644040bc802b03ba03d431187130e1e0d6c62593792aae11146458c910c4e083419a83d70b6208641fc811b084213fc39f8c611d091116aab937902fe3aa47e28fab052a32746c9820d083232c20e1c7d11fc9046e08d81c318c2380219acc631c12324c08d428b888a1104adf400980120d5c66440098e26017438786df0c46061c22d84530242332c1b38c4b0e0a1c041a6802d00124664056869d123600c45c883f6801300241458bf680134de45fb95570626321c19a814b041a0ee40048775034a13fc7c14ccb86b633269c78bfc99871744b0c402d8a5e00b2642c3a729e51d8603e8b15097d16661e993ca852b05fc14a4493810612fa145cf81031e3d4208dc1a50ee61d6c363828b023511463638cc287f3011c66c43359c4a064c775432f81b60f0490741c38072036c672405d816a02b41b980010dbe0174381954908ae114437f86750386116419a824f07f20fc436f86750b321d82139c0d91909017605a8457079e1144387805d02c60cbc2498713097d0176389845900ba322c88083f907e20fd405880b507160dcc0008457079e1144387862304e612fc03f85b1065e4f549c78c5d06ce0b44ad195bf01ea04543ad8773192a069464981931e7d325606d80cd0346329c7404a67a7aa210630f9286865f0dcc00086df0e0a1c041a6834f2a92299c33a427386e6000436f832e80bb02b436f83730002115c228805d0dfe19d4381954908b20cd4383850d06fe0fe41e7870f108212fcae992ad271e09ca420c1c308b201b401885998216061a19ac335030d0176389805c852730dc14942b990823efc7e38e311f0e3ef464e82b90b31017605a83730002115c22886df00ba0cbe47f84930e0a5524197834f14cd01761bf83f907e202b41fa80b1016a0e2c1b9800108ae0f3c22884590e1e188c25f807f00da04ec0b185b103be01749ea8875271e0d9c7e282d12b463aa4633c2b91dfe364a61bcc7519090a5615c8cc880bb0d6c1a6805c8527319c64a405da2fa0dcc00086df0e0a1c04aa486750386093c1498031052a017461b80f519c2332c9bc873e85170ba414594e899df063c7be44a381b2128a661ccc30235124e35493d50925322e0a28c8a892746242494c9199223c72633ccef1fb63bec7528c671fcd33fe36f834d0e025892677c62719dd33f6a82867498eb037463a4cf7844631ca679c20f040e0834674900899e333a46734cef988a0ecc7f04ceda70600c2675ca0503ba14c433a4ce983fa519c6184ce7841208447fe4ce58772483a62bcf0b2046315c80f4ce19d32189c7554cdd9f3e189c7dc4cdb841a0c6e174831a8a6b00dc29a83bd290d1d8636f86752b4658dc2f1405da99e0fd47ed8efb1d4a3ecc7f38f8d1f2e0edc363846505d60be402e876099b301240228e0c99a7333c7dc820b1f093346802820b2131333e10482111f2132be0238cae999b014410a80849987330c78282ed1e3d332e20a85a907820ecca678fe085730ae417482eb1f0d33264208e9b05ce3a5a663cf2703263972661c2e905d63c1a65ec03523f211940228e1a997711aca674c4b989652d265ccf6b032a3c62659c53325fd32c62328cab195f01147054cad808a385a655c03529511ede10887b684db2e341364c959d323e4c7d68205192932a61eb86d518e61c6a653cc170475328e0138ca1805605e264ec147028a04f477a4015802a05e22c1c58b0b0615ec6164a71809a29c2602c75f0e9600425fecbfd1809326e0d5843499330d94ab94c97832a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x116e10f92ca88af2bbc22b8191031e383a22bce2f032a3bca15cc2b9150a1f5c71d40ad815a41921d3c0f7130507ce9f881f286f702ec399945f11c10d0648f876510d50cd6023854a85732a1477742b79e3a063c7b7421986f633cc7fa820b209d07de0b18320839f020c9e8411b844629c2056c5c51cd902560a5918c80ef0854544402f8b9e4bea016cc8b0925006611794a0801706ec0ee400980120d8c004800b0302116428d862303561142005c0ad095a002428d81610c460d740059211005a558a005c6230012146c05684ab02c207dc25681ab06ba10d4ae983650d5210fc36f84950572174c005801903164e3c5c0807728be30c4222829d213a00bc1a09211055a225c22d88ca80ef188c0d58435002e4844866858113ee28bc58e8b3f165a01dc8298b1080ef08bc1a28bca8033188c21a8161092a05f403b801720c2243c5158a27144a0adc517400b8572002428d80ad03560d740058095003200be19c92251409006600481610a3602b425684ab06ca0ae4005945f06ba06ac04a818b271e0a7461881c70ba6188c21a95d304ee1aa436f84952422077450287d1103600bc9db83a70032046c83480dd188e3b7208dc81b02361a4c184907b1cba423c45984090c81046e533841b066a2aa49248a34812b188c25584350d5212b421f81610dbe05f403bd21107fa115c675400b815a00240b0851b03ee12b4255835d0ba60ae4ae981ab06ca12540e7800b067247d48eb866304321ca42e8854906e6089c3e88085149e1a4c4608659136a47fc479898909c21d42005c0ad0012058428d81f7095a12ac1ae84950572174c0e7818b271e0d9431180770c3e046c04a83732422002c2ee8a7916321a4c83488c10cb2429412d901c80ef062c9c792110fa2206c00580770836364c85241cf8c4606ac1ae843506ca05f493881cf25ea414c0fd8227010a293c90883fd0fa2206c1b9869309b6230432c83471241073e9388623086a073a2e9cb572b25073eae980290d520e9ca798703039e4f7c15141cfa4221f4440d84db039e364c20d807689b740547338df51db2420c6028dcc802b541c00a42b98012146c05683650e4e188c25581ab086a09dc0be826f23d20ff435486df08ae4edc0869504815b1c3c05641f3aa9a07ca056c0090a360a949e0808325820d941ae80ad0572187c0618027804e0264a4142b98012146c15280c50159002e15c800b20390ae6313905106860d1c2e98a52815b002428d835d06ca4f041e7940f172207dc056810f83020ff2056d3c125820f3c1e4808300e2503c31182b91082077c10c81f919860ff40e2817d015a2474087891f10d50ae634484db05712e463878009281e32625c0cf6d192e39525abc47927a92c6611d841b163929e657b841b15f1270e67595051385299e5bc8b5313a228ea527c94b083624f20fbc76b03ed27de31196110afe2cea2e9c577068611720fbc0090a360d749b384830e12175c2e484ab02c2188c2e9845703ed225e44b85811dc6424c8b690b280ef329c58b80771539116e44b845b066a15fc771916d2125174e38485d30dbe518a465c34314a5225e75f905720960ba4624486b806224741b8481b994e15fc2bb8b568fa308ec20d8a61159a2c749248be48ec350240c347398daa0af2004c00909be320c00440178e72005c76882eb20191ce600b82e905ce3aca0e7c1cf194e106c380c343068e29122eecca708362c642bf8b1c8b5313fc85d41cf8016073c80445998bd250e402e45818b020ab432c857f145d160654f857f154507de20193cb07f50176340945a802f400c76282ed20f9002638780170012058c02e40098e2600240fb445b994e2be45a9834321650af61eb91f285731a249ea828d08ce1c2421f85c927a644ea004c0170012160422d845302421c0436f82b919d60d349ed8cfc85731c0436f852b0cea0d34a8240178e1e188c00b850d057a0ae41e9960908690af600b87070a1a07de31182bc803307dc00c90df0762436a2c1c1931cd11606004818c8a97012c6354493993a3a240a08e9a836b3dac0c78f18805b0f5c2d8839900fe06d200bc0090e1e00b400b87130c465824228cb0d07f910866318e86805b1c4c01643b383fa07e4618437b99e633c2016c623005a0af615c8a4f06cd00a6014955e8573002414ac18d052711641fe411ba536299c3548492805b046c004870f0c46063422c8189005a0f5c2d8807b17160ff2016c45308b600b4296881b22be070467f402d88b21b7c1a6870108a6116c01683fd07a632148cc411b8e260024311870f0236005c9ea86890a9615349e985c925e5046e389868900121c3c08d854b0a9a0f5c2e7834d052612fc0ae818c85271a24295843f11fe29740c6812103123af40bc411b8012005e22c818c80131c3c00b81630012017610e832080131c3c00b816327ce188c00b80bb0e1e1c4c004805d0e0e166466183610e060a7ca5a811b051305fc5fe41b58792499208dc3f90c464eec40d816304324454190808303fa12fca1e84792b7e0a4c07a8273023606d462e411b994e07dc62e81a10e7d005e9c7801680330ecc2ee4017802e12bc09d807f0102002438386ff00ba046c38187130e1e02d41b380e90c4610d400c41b598b606d20fbc5810b1215e461641b59c3e39e444b8e74803305fc10c862306ce) (ReplayFast.packedGroup 6 0x4b7c30c85aa81e700540e1817f0bea05cc0b786e3018e092c1fe952b278a0b7c2fa812308620e1422a80f30c8a1c54042859b0d59092e04e81c5002a070ca0484f502e605fc0638c052ba210b421985f50c4605bc0918ccf0e2a24940fe823b0a9618c4125840319263f5497a8ac90d1a1bd4446882f0cf20d5c5c5955712121ca435a87f70d924894668424b8bea1b8c1bf83ed0062092c64e431d9cde3cfc0c98fd0838b070c0bf8015048247a44b492408387027400a9553031a05cc0b786e309ea11848f683f525be52d4058838506fe00c412592f52a920e948ec81c30cb60c74a028165273a296c0e241c38476001c38d862306ae0d6c319802d2aae248431881c30e5231f435a83c10da62604213401589ea17ec7e280151eee1d840c345fb8bf602743d04761a812063c79a45fb802a5692145cf351eee063c7e24015813a005427a8ce50f423f140b387610d0e0a2c07f94092c92556200acce5194602d42fe818d01fe048c48f87652a56320400a44a79012129a2a6c5fb0a991eee33c95108c7718ec1b347618f4208ec3b087ba8f570bd43d586ea93ff17b433f965a8f7732145de47a18f420d1c90b47a196120d1451347618d1a322a373c68105ae1eea364c0e701b21e82310c0790869178e0a1814f1de9110e0a5813f1e450986130900f13fe416204ec443013a1d82221c09d03124e3c04e8cfd118d10c6091838512490cce3648a8309fe13ec71c827f1f31027667e809d23b21ecc7878c56813b34140c6940919fa027466e41e9a0ee13f47d5409d99fa34146728cf3195e063467f8d0706b60d5c3d98415013a0ccc1a583312a4a152c09181e90e364efc35786870bc6117c22194050ada0f541d286210862097c0ef8f1d20ee41ac659906c8c4313843738a7701be29ca2f1c3f307da115431085e283d3341c2168639199e0fb47ea81fd121213f4978409d81fe328c0bc891f013a18e49df81d7086207a2682ccfd1a09341e6da84fd1a19341667587b29a07096c680ce471e1a064c7c74cff9bae13f46fd4cf399ca33cc67e835b19b933ce05a818d01fe47a4679911899fb33942764cf78cce117a3b2c5fd005e44642018243047e1d92145c28b08c533ce121817899030f3420146c999023ea43648fa495072a0c64084fd208609fc73d46c989f63e9a35ec6c90d7a19d2678c4410cb5037e06f825899cf29441a38b0e99c3339c67084fb09fa3f2a636cc6d1fce3fbc27d8fea84c333c46f382611ff133c612f825b1bbd1ede0a787b699db050477e4ceb87ea33a60bf846086e30f341e3837098cf17c46334ce799c2431c27f8fcc99cb13d48804ce1a19e43242808fce8ba319e49a742a18ba20a82664c68d284a1ae23d9c7b3199133466fd825f04c241dc9309024996332c46684caf995e42ea66ecfd121a213f486a4ba38d0e4b42122c2451745336689284c70649334685a8fc30a0242ba664ccc91fd9333e219842d010932c665884fd09fe42b2665c23f00613326875850121dd32f622084d989ea13623d9ccbd0f663fa265ec4fd09fe439a65cd12f289132c67e084fb1f7d32be7e284fd216d18e631a86388a6b000429a88a91a3903ce21980f2995b1a348d94ca9983a2ed411c8b78994f388c13f8f64994318d4aa24c9d880218d42f14c9980020dcc05a8116992f22343d3888f1062073464ad11d2c460bd23aec0e50eb9324e48f94d299233d5cac08f8287df0fbc31cc6390bc500a66518029020a33b2642cb39190a2a02641c5f11905322e37c888b224a131cafa884b064a289a643c3d707a61912642c6790be20b5c641c22f0f7531fe06c80d31bd131f6107820d21351c9e1e7872698eb1a3433e91e706124c2a635cbaf15b24d1c5b94b1996323e8a265c6ef09961bb2634c695253e2c92633c5ed0cb1318e2708502866f17a419b4c579fda3d5c0c98e84989732e47294c4984722ab2623c95129e531161b483b1073930de3ef839c9863188c9df4bf797ee38d477c81951ebd2fde5fb8e2703263bb25fbc191031e3852463c313118e2fda105c20b042230c48c38ff4985b0ab452a48f18c0623c2602d5591f8909b60a2826c8627059c1894be58bda31f2397ca7f0e5d0fae27083ea934717ac4d14bcb8bd255b2031c20100c52e460ff939688ef1b8423b4b81841a339a4acc0d918e9219e0ff8f2a8e3f181c98a45e18092219a2b1c6ab0ac5171e30985c680ab1a0402a45df8d5625622e6c5e10e3d089e7cf81471d3106fe2e685de837706fc0dd822696af19e4a2d421999d2086258ccdd504ba3e22577cf4b1eb2154478a4a8595020ab45734a798782163a533c053006224741b58466949f1a249fe4a2b84722dc24fbd113234a00f24c4c14b027e3c92484cfb71fae3c044848fde93073fc47d586271fc9248649080db01b241ca490cfab01ba3f92487ccdd1f65230606d80cd1cfd22ce06c80cd1cad225e12d825f1ba121ae76a8ec905ce3ad2420c6cb0e350fa61f495209037500431647d78bce17ac32c47d181ca4a722a6c1d50a991ca62108ff08c6332447d5454b8a9618c200ac2c9058e005215bc2b71f551c9e1e983fc8c83087c9d745dda8122ff22e2d199052507a62e2834303d1171652584e11491152e06c8c6884eb17f413a427384e630da2a4c2032071136e7bc8e69032a3ce2249c34508b9)) (q (ReplayFast.packedGroup 6 0x1ba440c85b70921348642891a69a3f4b1455e49cf8aee15bc5e14791939e0d1c1a18a4887530d1c1d442638be246d43c882629a3b013c92349e9883e10648fd48498d4a27a23a0c9c7098b0e2c95b40198c1614941ee85f1045e0064424874110f213144714d1b90d253c268cd1912649345634c95b09a1f0d0c138884b10f244a2196c4e10659342627791ea857306240c394b509be0ae2671c6a50d0e10fc33a48039032209c401948f0a0a063c87a4621a8be1882444c697238a10e44444cd792b254e2665d4fb152d32fe89c8171223e32e61218cca996f11b48464c9d84964ad42134c998cf24a5a620ccd518823432647c2172a6131e6349935498c331848544babab5a214a404c809175500060008d08874b00041d242458002091235ec0010d7918e600086388053000401443ef80020fba628c001193930de0008c509823000463c49938002264a243c001090d1d76000875c91ff000447f49e980024ec24b8c0012c61246e0009382921300048b448a98002456a14dc00105350436000810c825f0004097485180024fca1fbc00107ed1cae0008850820700040814675800219d2373c5e909c51a2e1c693328cbf1fdc90745db81ba54fa1b4c3690739172e32395f28a6b396472482f91c2514c6b29888e8a5b1ae44f486ba88531be49a1935d085114ae09691d91e01102e301840b0759070e0e18ea88a3b4bc47f444cd8e5218c431390ca88531a5c5694427884e3f4213bc3c1085109ae1a186e6834317f4484411f89c232e208bc69f099903ce3498c10804f009c943401b8bf225c2002c5f104d50006002800106e6176c2e5922304ed001600d800106e614ac2968531023e01bc0288053197e001498f8d0f13c23f8c64c81d8800b047c0278005003632fc0298051008601bc079800106e614ac29685310cbe33e408b8c990a3a075c0d085348cbf006c08f8cbf009e013466b8193191d17ee61b872a823f00041b98d3b1236048413b40f381e6145c08f452f80d601c421a4219828e17ea00dc5db00020dcc2e584030036060413b401b81e61c5c00d811f01e2190c586401b8a5614c468a800106e609dc0798ce30cbe1b5410c8d3b003632dc00280010a5a14bc25688a90d163694a4a85349a2b32640ee4ce38db203ca34dc69b19c5344e242813699f308ec4e48571139932fe038806f267d32de65f8cf9028232da65fc13f029632fa5c0c67917013446108820304123fca683c14b1a0d342e48e84629a131b848b54d078282053c77e41b5836a3e8a682c0ef22c5331e6638fb898b739c462d8fd299ff0204041832086670ccc0564ced9cbe3ca40ca8f7498e30f041df8c7082cb12bc0b244438bc6110c6768fb499fb08341038ffe839f073c0fb4cf38d1a509435d4c2d94ea0ab456d4789985a2b12031c20104fe018c0f587890f3d0a0e308828299df37dc831825d203115261088548931f1a94256898e93cb10fc4f2845f2c26122a233c43f08cd33761b483b129de0e72668c4fd25a532ce2cf9224971b10fc2474935a06a414413f8e5e91cf033c06e8e608cc3122c0298934891b1974330848c8db703948b1455f85ce239a214c62708510f2e1e5855f0db512ce7d386b51f5909b61368b8d0965178e0a685e2988f1aac6234cafa13e41ec35a90a4896712cc7da4c979c5e189c71f44b3828e052c75344b1896612c40424c938b2a310a645c047008a3842642c23b16722be411c8b08926324c475782e71d852ba62bb857f15d132061df918a98fb12a48f644a5877e12922f0c0cf0bc131a6220846298c342dc2368f348293052474645918bfa1642424c22f1091276e24b89da98bf1a0c64b4b818aee57cc8df8bca830b465c0c288690b6e58125bec56d071a564c22e4ae588724caa543c67d13b52a0e9128658945702ec5e245a38d0a168c95049e38d3e0cea4c7c6870db919c63058670927712dc28f49218c3a16aa484c687096e02ec1c5898e91ef0dcc81648d18cf21a045a648638a4a31a2364c6790d6d19c61cb8525087249745be86c9102e02dc11482530ce20a9a404ca2b18191d8605d880703aa02ba369c68d2b5d02be2fe80ae8da3523458b46c58bf21b12364c3dd2362589a362c38b0d1254a2356c57f269519c60f0872c8cdf48fc37585f10cb119ae340867f1661199606895388c670e2c49d462193c6420230cd0891e7e0be481f420b9702082c8048207209d092e1258fd08bf700d493688d087970f2ca728a5a8417083c10545cf806a00cc6e5421d843a075a2d0c0810c4107160e28fcc8b3f16842cf808486eb03e41ba459b8b9e175c322454b81ba083443144559cde3df40ca8f3e83d307a483c443387a2296a218c049008a393a1bac2e906e9109e5728f7c8497092c6778ee8874b1b4436286748497063c79f41c5a60a3dea0e1cc611c0d005600a80f38ce2197c337866b0cca279204ec91d25f200c200ac01509ea02748fa818703125024a5a88c6813b00540b9809d0f324b7a04ec0f3013a13d400a81c302fe50240e281730dc61e6412583fd08aa49fc602871b2ba21a8c1d28347153a2be458b8b2111ee2cca125c09d002a50240bf817302de13d40638c050e36092ca398631074a097c1f6cdd718be37221d2ca13150e58fc52c424b8d0e0e141e383d508be0d04a02835725e903ce00a85f501e6) (ReplayFast.packedGroup 6 0x13a625384e9098213dc029804f10b210fc95b8c1b06e627d43bc927513c113a6029804f09d2139421f8c1b137113a630289ab122626642f48767068e4b9445b44a7940213a44d0441f8a1a014c02789a513e60e3e21f8c1a836f1c4c0db8a0324b2222c263838f11a602d44cd83fd07163b821c7d12b124d06de38981b7140e496444584c7111e2114450860502521434285851509f201b40298051009a013c037851b04a217a419085e3083e3d1470b8f130c5a0e3c2f0441f883e129c45c451b845a44ac46c450b80a601340278f4d1c3210247a341b782521c4cb2184410c0a06dc49b85e90ece4b94269d21b25de24320dbc44125ca06dc46e912b110220c4356850b13dd06de92c888b098e446c0bb87d9225622c2094c1290e2606da12bc2571e4911be4d28577135506de0948a01009a014402781b7131a06f4237895d127a47ac47481e71c9e34ac78a446f809e013402988c7130a28044c6806d00a2007c00e8071064605e42c9897b127a04b42958aef1ea2140428e86d5097d06f6500898d00da01ac028804d00de01c41ae83650e1e1c4414e899518e6264449e8aa311d106de09481b708de2804029804d037a39dc73f841b0e222bfc1cb89f2837b0134029804f037a064c3fc446f80a6013402789b10b2626740de812d129506de094877f104a267450089cd009a014c02781bd07ba0e5c73b8195289a205c129879b0ada06dc91289c8836f28044e6879b0a662f8c67c870b13a504a63368b1102522bf427c80530086013402789af113606f40d787b90a3e24ec460813f092a26ac33c868d151e223441786bb0d6e08442b69225133e1614907412982522c44029804d009e06f40db871916220134029804f037a280c49b868109f20144010806f00e206bc38b87b90a3e281c460813f092a0694954877313f21d6c3638edf08b20ff4aa280b50ace1b142d841b787ba014c026804f24b210e4445829909a60c4c0ca851b1d0504a60948d1d095219b2094c66d1622014c028804d009e44044e2889d1332496434b888d037a04a409681af0a3e1ee424a84b71182064c4e08c891c9e39dc33c887108de53740db9208963b17e4ac74b1196222c744c245e58e32179258ec9970e32264445a8afd12f522d601095d51116131c488912b0fb222d44ae80b504820ff41c59388962313e43364aff934a164c4dd4afd89523472572c053009a013c5fb4aa38aee01440f39040874b0e94b3447218c0a1c8254ac68d285e51ba497c9cf08b90d5654a8aff15fa0d5457d48039006220a496c69f09c22b92490c5ed0ae2326230bc6171151204e00a817b19e11f0e06395fc8bbb17740c345ab89be062a273c34514391246972951f079a02d49df947310c2164219ed3f10d8908b6497822d145e12440d68b10845b08b41c0833d165a1c64388823b169a17c490f8b1c845b188c3e1871b09222c44116892f09ce187c2d5959489cf2a8c19e8b2d09ce1d4458e47c38e26139c5a6849116220cf4596833702ce06bc8fa82b889cf0cf459684e109222c44116892f047606bc3e182a9055a2a8c1a591f509ce4bd41b3960928c254c23e1c491162208ec3898b4d067a2cb42f5822d125e354c4478845007a15b49128b3f0a4615bc5a284e7154608acabf8b1c89cf0d2c490927889230cf459684e7068a28bc409892d0f86204440c888502da47742484813867a2cb42708813047524b619e8b2d02da24b49a28b4c925b139c1a28a2f067a2cb41168711070217a44968aa326822eb432691e0925b187c1a795e489cf0cf459684e708d22d34496833d165a08ec27083ad10f2476c8a2832c89cf0cf4596871308d22d3219ec4e7067a08eca27816702ee47945888fd92c0628ba273c33d047608b42738511169a563c2208d4e925b1c441c0433da20224bc27c833d162224b41c0871b227256842f4822d0e06000411492c5197e2cfc517867f068a546c57f492d87ca1b84116892f0e222d3422091391a9e059c6288fd91aad236e25c963c90272c741ee892f035a2c4405a81af0e264c1c5a68aa30312059c49688db1025355e65f8a2e9aa7479c57f4d4f816a4bbc88d8a2f1622059c7ec4d4d9fae39cc0c98f42891b122c246843f2c2a4ada6a5c0d3019a37cca5a8e649a93052c06c887a8b073f2c2c18f389a8f54840bd84608c570834108862a9a8b3d040ca8e708abf4334869904120d2422c80e90a501ba053c12d855e979b3e8c72981911ed523264648bcc9a433dc479081951cb1120e69084831b1d1ef63de86ea9a870e7ca014d3f86de123a67bc65d19ed34f61da91668e770efc0a7873a9a770a5c0dc92ae9a6f41542794d3587a61d7265bc4df07ea062a4f2c3d514b520b60fe8c6e861f162c187942886b34e940084257996e42520dec82d1c3906b612086e3016a0cf48f48257043634d40de92f503520b241a6835909e6063409184df010a1c9c00a848d13c906a6120825723d2086c05a8d37035206b44a68d39870a0ff269bc24104ae47a410d80b52aa6048c4a683fd070a24ca69ac241016a25a49c4471f84560ab438f4d3392661d92698d2ef09ed0fa60bb83e89a5f3d4484882f92089059609181649a57064c7cd4d29825a31e225ac4b9096a2492693c1052b7d34961a183451411348e27082d9046a444432584e102da2eb475188790f86))) (q (q (ReplayFast.packedGroup 6 0x10544cc84e125ae4c842838167033e13b419240218082008403689b1002e10540358071086a26141ee942105a22732010c06d0042010434b801f0252270496d8681045901b600f804100ab1bcc67240218082007c3798ce5092e010434b8017082a0084281882121f61be2010c4e1092e007c036801722e201ac0388435003e0104379801700a613b487082d100a9007e00b8257036e44040378041003e479c4a5401f80de014c02781b709161254020801f003a0084446882f100210fc4e38c470d1a19e4364880719f101be00b806b00e210d4020806f1046208414c90fb164a0d5430a87a286ab26e44c684e1226d01be035801700e2014c02781b70916125420a806d003e0074010804d00de1424631819f1002311c31e89c113721ca49128571136906de00b806b00e20e3c21a8801071e0d5402086f309e605dc0db89750723343c11641b786aa0e3c02086f309e605dc0db84d51a1e08e448241b78cf2111c0bb8041002e014c0278859183649dc95b8ee107ea20ac426888f1116319c4189125098e1bac0db921909a6259cae388b0871f095c00b4355802e095c02086f306674fe42794325809a013c46342578a2e144468e41bd80d6014c038832482b7014c0278f5721ca11b48774041837a010400b85170a22056c357838e82b701b40378321140e24dc029804f091626bc20f8053009e095a020c15b0e2a0102192c4710869056e0de801700d601c40ad89f9086a0b4602980510c7a581a0adc1bd140e277c16880170c7a06f4029804f244a265c4f785ed064a125424b89af087e216422f893706e6256c184815a864b15c42f686790d1e154c64c86c9135e13844378869087e271441884c725de14dc91f897906e60d14a8f88dc85a31c6c0dec7130e220102094c9c1087226aa02ac9b9072e25fa020c52f002d008e1c592e70d89005e0118129002e01540de80410e0e1c3c11d82d113822654aae822c85a328044fa805309d626544d5841b072e4302118c343045906f61c0870f0cd9005e011812900aa1abc38d86ff002e13bc11889d3001206f2118c01709de11ac036806b00de01c4357871b18e628041188495001227cc57f92250d1e138449089e6846313bc357871b0dfe06f621f9328802f0f94a90806d0d5e01c438d84eb097e4b9438395e900d601bc6398703140219e4028804d002e0a741538365045206f44e9894b12ca17a490d951a837b1abc6368cb1258a06f20ecc493119906f690d9219139e25ca00bc06d0d5e01c438d84eb097e4b9438395e900d601bc63987031402014c028801d00420b4412780010bf20764192823106c606f40be817b07fa0dcc00b841b18e227cc4f385710abd005e028804f002e11141aa432593a627344a58aa311dd08c6028804d066631b457488f880ab008c02a41b784720c9445540a189e64fec27a40558e2219b2020c66d004704a402081b70046015438b80a10bd22c94446882f111e211412985150a1a13e4021804d009e08c433c960f109e55d42bb954f11320e4c68387f319ae138a118c46b0e2e2c944478253132a27045f192c513d50286592888d0ffe223c12986090d2a13e40218439116a0f7411883972c1e50842bd888908ea22840a189e880ab04a402081b70e2e008c28a850d00aa01bc020854f025206dc38b80710046188c2d785e9164a2234417888f108a094c34a85150a1a13e4021804d009e129c33c884f2aea15dcaa78d070d6e138c154895901420ed4272897b1136102443d8c968143010c026889d12fe0e4443d84091c7d0156592888f106213e402a822d0d0226ac029804f10b210fc93a845f11ee27aa02acb250bd22234417888f108a094c30486950086013402786792aea15dcaa787671a0e1fcc35b84e30552256405095731902563412a88948047015400f801d0042008c2f24055808204a40db86f300aa1304b21871709d21c641c044e9808206dc5928717111a20bc38c89a524ea279c4938b89251d015628a871900a9129e4e084e5135501563048695137613944d2839715ca05dc4b98055124d06de38b871300de01042a781290e3201c42d7851500da280c5038577126e0c840db449b8936483a0dbc1b7083f0c244ad41b7809a013c66340418e321c5c020898d1402265c4ca868d0252280402980511322244430185e922261d9c4468343105e257449e94f10ada3cbc2748568808301bc03881b700821c4c4fc87170e3227d44f985af124653ec91289e0808304a45008041071e183c02980510e2e1c641c089570d321bd44478845083e15b4797812d1355107e2f4860f246e0aa4ab988d913462e6447d8975048e1874926438f8e2e281a020c7191402014c028838f0ada3cbc9cd8569083e256c4aa88e509d224e42f480411209107e20f823909d204b44b0441f89d2129c4bc438f8e321abc500805300a201bc038838f0b623cbc9cd85690a16146c50189ef1206179c20f9121126d146e11c841f89d2107a285c65d0a1a256c4aa894f11ca2a3c27485e90a461de44478939291a0dcc9688944871f1c642868053009e0e3c50080510a162384399450b89d2142c4ad89551272183c2f4876706862412285c4a7083d13a63338d30894f08e409689ae883f25e44b9867912d60c2448641b78e321c5c09481b7083e143425384e900a6013c4fc838f135d) (ReplayFast.packedGroup 6 0x17c3f340ed81da054c1b08d591aea01942948525077e0f14666804d1a5a07f4111821b0092361468b858f006e20f440f87d500d21d0c37b80d103d6314c63b827b294d0f161df81530a4e14941e883c51b0a35c42c7953b107919c61e680f10ae9074e294852305d6074a336c5270a46275a2c7c5250a461ad410883c30b1d199e293852306ed195e78781828c6708540384541890235c4025806506f20edc2a043798a4e149423584811ae20edc1ce40fd8a4e148c1bc40658c6633ec09f8cc1028a327c07e814d1af2019429385250a4650249d4846b08b235c4a768d6e8c670d8c6ac81470282327c26f8cc08c13060462945e582f6337a2f1cc5d1d3d178626f818117f9173641991b48b97183c2074545a33a151407345b19102223c2e591128b3f4adc8c48b8c8b270f740b688770caa19243278657102915c61ef83e10e3915a639294b68aa7063c180452f849a05cc8eb452b8ce21172258c6810cf208b20c2c185157a14ac2588abb0a5e2b142a98ab7092e1a4455a88570e222b020c2c1851572154c29586af258906162a98ab70a5612c455d84970d2206142b68569244a2af22b4c4e1100658e2297c52b152e19f42a98ab709622aec2979449157114be2b4852f158115a62588abb0aa62adc29584970d5e4dbc68f44cb89c2132a2afc0b1009912c654b87130e322b1456085e90a5619f42a98ab70d2251bca7d8603111a2af43b3882f09620d1c50645538abe2aec2a98ac10bd214ac33c856915721384374888110f2211487d946f158a2ad427086790e622e045be8bca8ad310fc2af8abb0a56154c56086792b422b1455a868d28de223c4468845105e4b544038abc8abf14ac2af8553158249d46658abc8abf1c4c56245538aa61c6455d45538aa61c4456245538a5619e4346852f15724b6c21b855f157a154c2b3c8df1119157e2978ab90bda487c55a452f8aa6222c2638a97225614bc50645538a562a3c55a452f89265952295cac30e2e2b0c3878ac5157614ac56082591116131c54b912b007e28342708491157114ae38a8ac28a3710e44314517aac20622285c623092114261a38d1484e309c4b2644ed8cfa1a345ef44e998fe3eac06a8dd6871f055c1c744e582ae30da26ac8510265061627086790309134e0a6935a802f005c4094491802e12420d4c017035112d600b84b48963005c3b041ad802e06b2253c0171a650fa600b83e88927005c65f4471802e32e20afc01702bd11be00b8d0a889b005c6594445802e12c20d0c017034110be00b8632883f005c2cf409d802e027200ac0170029102600b8cce87ef005c3b24029802e00a21a0c0170681089600b82248727005c4c940af802e02ba1c7c01710710d5600b8854864b005c3a7401b802e006a189c01712d10b4600b88608587005c4a94257802e25320ecc017089906f600b85cc836f005c4a1415b802e24fa094c017227d029e00b82c2810b005c4994071802e24aa037c017124901b600b879880a7005c48f4051802e2472027c01722f500c600b8030809b005c042404387ee1eca020d0d10a02432a010c5eb0e3d007ea1c94ea802f010c00b8041004201b44b989550472007638b8380802f01c400e804d00a2005c20a8041003e1a5c2f4806f05520a741a580530c061bd4447884509c615b49cd8021009e145c288871718c207642bb8aef025a255a038d307003901be301881a8087007401081af009a013c1a5806f063900760108017085e010400f8697004206bc00b801d009a013c038889f11f22644288871724b20e044468679105e1f0c9768313017a0d5c1ad84991cae396ca7b8041003e1a5c01084f9008601343fb88b310f501c602085e90c06005c20a801f0d2e444c44788450c5218b4010871700e226544748577055a029c4c6407180421c5c00b8511008217a43018415003e1a5c889888f108a18b4154825300e20ab4053812913ea23343b391e9243104a600f8053009a0e5c396827f1ced029e0108717002e01042f48603082a007c34b9113111e2114314856d0c5a0aa402980510ace1764053911911b1029e02085e90c06005c20a801f0d2e444c44788450c5215b431682a90afe4464541407180421c5c00b80410bd2180c20a801f0d2e444c44788450c5215b447d857f244a23ca00fc021035e007c0208017082a014c028801d009a013c28887190e2e4bb44d289ab0c0617a4a37897b111e2114314856d0d6a11bcaab89a106ae4e6c3e188ea80df007c02086f321e613da036c017085e0086010804100e20fac0374021808201c40368021002e06f44dc8b251116131c09480a7137504a63ec8918814f1c54010407180e2029c020806f00da2514a2486811209029e00f894080e3007c03680410de613c4037804d009e1a640388999270a13840b38c9080e3010434c801f00da1bcc278806f0042005c0de8415009a013c0968e1d00e226e44d6938509c2209c9334071803e01b402086f309e2013c0968f3f00a23c540f3807112c60d2c476407180822c9444687ff25ee125400f806d00821bcc278806f09c2056a037c06d002e00840de801f00821bcc028804f133a27344a5806f12ca13c40968f151e7e079c1a588ee80df252c00f899d008201b405389b080d7179c5e34021803e01043798ce50082007c01089ab0d1a19e44ce86f3002e)) (q (ReplayFast.packedGroup 6 0x1a495340d3a71e01a467d800d01a63302034cd75001a330402385290a4e01a466f80fb01ca314c01980d701161c743a2952681cb03940c08c9e81cb01a4060ccdf001a330402380650a5203ec01a85270ad2023c63b80872a3901a603480611af200e46b7800d198205ec64f80f702c20f3c6ba804700ca14a429280d706b2045463b875901c251443a1804d04f607f40f5873f1a5a0f042198d8480c3018467d835d1ad501a60be8c5280c335d41df85010182327c01a806500d2203c030849e818335d40068cc1031e337c0bf8c530182018601c8d6f001a018466040c1801a33046b5818f19be064c63b850f1a82140406d83bf008e019432785bb0b821924019806910f61fec3f4880f084609dc06084a508261ae441787ee8183149c292846d07390186235846d021100e62938523007201844eb8d7880e3017c67d40618072149c2918377018235d41e980e519f60584077804d03fa01c464f83bd076201846c28d710f0e057c452877d1ab2074c68b40e58182017c6ba40c18a4e148c01c83b906ed01c601c85270a4601c46c283bd06ed024640f878c80e300e4293852306ee0574294852300ce0ee41d88d751ae2056c6a0805f19f601840778787114a1df468b81d104ba182202fc00d1982063c0c98cdf1e1e31da01cc039001a33043ed87d30f16017c67d8071075e019c1dd83b9077a35e46ba8d850182327c04880e501a7064c63b40c1801a330402385290a4e03dc38e8193010e156c63b4091801a3304294852502ba0c9452d8d590aae34b2038c05f19f61f3c01c8069801a33040238065031e064c66f8c771ad6143c6a080d900d2080410782071a5a361469d8d1680c30034660852507760ee41de83b11af235d46c28d7102c203bc4f2815f114a34b46ac8b911a2d017e3e78763001a330402f86c7193d017e3e98039001a330402385290a4e06040bd8c5319be022c07d871c801b034c02f885b19be03e40068d6f00ca14949b3846b00c21f846228d71090235e49e4866c80c300346b787c701f9017e67d84df193e00346b78525012235e41dd86671afe1f4c3e787df0ec653fca0b8cdf01ea4764626846b06d235c2006c05f1aea01840068cfb0a0202446bc400d80e2337c26f8c9f001a350461f815326ce4acc01581070182361407380eb1ab21e042ae875f01d103069b3846b02a600346a0805f1aea149c2928523041e0f04313858d107a1f7c6bf839d1a2635c2030c4df00be35d40068d410a4a148c030815326ce4acc08380c110521e040758d85041e0f04313858c81d700ac64f8c3f01ce356410681d30aba345a060c0612566041c015936702a601c466f84df193e30fc3af80c11b0a039c6ac855d01d3530c68b40e788960e92060c80b00c24d9c23584df193e00d40068d4100be35d406e8065041e0f042a0849f1af101860068d4100ca33ec030877701cd018603080918ed635fa030c7e509be327c67d803500be35d40068d4100ca149c2928d79077e02446b88061073a2f546ac409180be35d46bc83bf00e2137c65d8d79193e536c66f407189be327c01a800d1a82017c6ba80dd00ca216c94a94d923b233ec6ac8d7908d6140410683bf0122203440587830faa1f8c8fc81d30b1e35c40248d171b0a34b40dc93e280bf017c67d885b196d017e02f8d79033e536426f83f50305017e1fa805e80c3083406c804b076a03a48fc846b0ebe04e407a941680bf017c63b806109be195a02fcc53001a35041e6806100be01c406081551ab2083467d84df01b2019402280ed027211ac0748d7106d64e7c6bf40e98a4e14941da85fa8183137c026923301d6060a038c0350066327c629815101d6013202fc1fd00fe01ec0308cfb079a00346a085290a4e48cc09984df19be009407a8c9f00be00d46ac8225122a361469683c30092030c4d98c77011e1c72030c3cd001a350403285290a4e054c4a3885b01de07f466f92b309be009407a8c9f006a017c6ac8225122a361469683c30092030c63b80cf011e219202fcc9f004a1494291805f1b0a087c4f28d171a5a0bac9da827b04fe030463b405f993e337c2c7883f0eb63b9a006c00d079a01c46ac806119f6054c4a3815b03fa086c6c28d1700be35e42c7883f0efa074c069c4df193d017e0a98c3f00be04d4097940e80c300340309409193e0fd4629855523b2337a030c00d00e235641e6805f1af2018427e8d7a80bf03c40ab838f02b633340fe821b1b0a34b402f8d1680e308843384061801a11ac0308091078636140ad813100e10246032849e80e30ed46b88c4d1afd018624a846b00ca481c3ba807100c20692038c19f001a024406983f518a5003603880e9001a11ac67d8d751af214041df80db012335e467d806527b900360388cfb001a31dc09c81050322337a006c11b18a602440068d6a8237502403880ed02710426a678d7081db028c08440e980e233ec1b08d591aea0194294852702ae0f3c0768d850446046c0948c7701d2011462980330112056409a940901ea15a464f415988fa35fa076c15701b60194294852704220f040768d170436013453880e918ee314c022803327ca02242a0871d01ea04d2076c211006e1504a7a940919be327c0ac81d280e30d846ac80ed1af20f3c1aa80710c6636142a4821b1a5a345c6c7805f806e149429183790a82) (q (ReplayFast.packedGroup 6 0x1c3c1b0836306ae1b0436c86d7060613d4424844705a64ffc52e8c690206124c17194690b3e06c42a78f332c1644e48de80c702fe12f4ace95b30402598c08f921523ce22343d789f100c639ac27e8e32897b1e84b3144ab8dc20d8c36c87170e1e1b0418f86cd12e24e0400a414982923cc409e8ed28293050c0a44355aace109a10bc21703ed032e0bf88c6814b11f427240898112032c3a380a480c3058403041d186aa21aa0afd2712b39032606480c526f1015602a8a3b0e3228fc2f4871314861c5c52086030ece057c32c80eb27fe28e40e8834b25ea1b120afca4129f6287208fc055147649d41d28a1d0e261c6438b8a43148253ec51f405580aa057c388805580aa28cc5218d0f1439015602a8a37023e4fec51c411f9486138402a8a37087e047c52086790d1a0ddc4178a35243e201c633411f823e28fc5218a35243e506c633411f9486138441b8a3480ab290c02a8a39023e28d202ac46b00a9057e2558a3e80ab015452184ab147e44e49ff861702be059c519822918ce09ac50e405589f20152255ca35143a557451c8a1d146a1a040e993ff074a03ac3378713147622044228bcb0afe1c3c52041d19416181c2f484c10956290c25e8717148219e43468a352b96223c4468845105e06bc50e94fb03a2489493a856d09ee580225ec4ab148617a451d921f146912ae50587130e1e28ec5208679146a09f627095f3110221143f885e90836510c13e89fa82b31a240ac44a7808e050463d429b8c3e0a6a249c1032a0a19d2240c16725b111ee9ff847b0ea644e4ad0816710f2451487d822d09022f448f38b5a89030d0c940447b8ea61204233838b08f512069fd822d22561204529942d091b124c05a85f709211206116868928060d0c2f691392b42059c8918c3488f71b843a9843f18d2272c25783e522023af426e847b021a05dc240822d091a343c5e1448d845a44ac91f8087119512065e88c350bda500c11641d3817648940e98b2908b507ae34a81ea81bf106c06f4477a9ce449c8f34159817655bc0ac4473839a1f743d38c948897148c446885f18bd0fd61fa8fb087a30f441cc44338c062eac314427784ee3eba0f8d60b284e07c44a8442f8246095a211c82f0f4e53c4a9b8130883f0adc93f8630865702d40c4818b06ca048409b428f851e16aa056c6ed0dde192c32685b909a20caa032c0ad00c903be1ea80ef0099103616c840c8827212c3d68c78881b10e489a96510872575a202d5670bb9007e2f4801e87f70dfc018406580ca2aa21fbc61f0bfd0fd672c81931e410fbe7b98e5b03223eda1f1c3ef1c7a033c1f18faa87df4e3c27483e386b63f421e3c8c11fca034471e43c58c464af21decf7f1ef2189c7b543bb95020ee611d8a3b0472292a1dbc18518922b9a1d2c3b707720e945c343b983a21c445c143b796f2074438c8b8283a30edc5c3800907762abc1db8b870c3e1c3c5c286790bd20ee45bc8b61287e2dc489c84411212059c32c92ef16aa074457d43bb876e2e1c3878b850cf20ee45bc827b07761c1c5b0943f16e213ac5b48497227249fc49443bb96c20edc5c3870f170a19e41dc8b79287e44045b843b9876e1c4c5c343b7874a2de41db8b7115f60ee432c81a908e62d521dcc6030bd20e945bc83470ece1c5c5c243b78c060edc9ff8659000a2d521dbc3a52c062de21d8d12b0cb10e961d28b5516c20ec45b884e1243e20dc63393ad17050ec61d28b5509f21bccaec43a59a1e2bea089c13d02250e4e95b8014871f05ec00a4113808e00d408943898bd20f743028bcb08361c84b13840f081a140c283820f019e0edc269437989be2d621bbc87f111a4432151c6230b410a6e1248c1105360a8a150c5c905410da66538f6a86b301ec647435596d64014176907e864b04cc62b43179eae411c17c909685d70834101902e85272cbc5bb8309182909061208274851f216c26f818c84ef56447e0426f844a502438c836506b61c4412ec4f50639089625784ab00dd01060208fd084471f241a4400182e205dcb1b8000843748941c585f90e66100c1ea93ca84032c6427e8cee83d715bc4fb41d382b611da0e8c22f04d50566a2f8158837308bc1a2816d229e0cb419588190c9a220c471418fa29e21e48ed832c82bf506c962415b87ca10bc25e927682b315aca9e856482af055c067831682af394406a8dc4815303dc0544155a376344484541538d121d0209bc0b507ed04d631a83ee81d31a2407441318cfa1012097c3e32829046e2898d04822b014c1c94109897612f4026410782e600c207ec17709e503e62fa83fa81e32d4c1a28a3a81d703ac1a38343146503b651d834715f103ae2738af481d30e2420f95ce81af216c06b40e7954a0d1c50d40e59d863aec17c8e8e81af0ce417092b281a724c44b640c1826604dc225810711fd021605a826f1336565c1e68084810f02d4253407189521232034c28f10f9019681e8f3d05f2421a030c3d714b5017e1e3875c80730604149400d80c200e464f805f19f60034629817d0181003601c8c9f00c2017c67d80ef001a330407b8069008e019429485270ad2021c04480c318ed00e603080710bca00e46b78061079a00346608c3f031e33ec0ca8d7f18ee144c3ae406980c200d40198c9f18a60604038406180c235e401c8d6f01a601a422c8c9e80d3) (ReplayFast.packedGroup 6 0x363c1b28715059a07dc137802d06b618fca29871105962ff42c183f503f2316cb31816705d20f041088215242a15740758b05121637940d18caa80531e842138d830051108602087a121450f4e1748cab19a6084421043cf86ca1c4438c8014842b132c10a43c9980a0dc6aab82e90385019e174806719550afe5188a1d0692289434c8785270a544a10ac8cb0459070610a81050cd207046158a89189a4b3213fcf1104fe384a14bcb21068e2992148c17b0ea5031e1b8947280d30d8c844405788e209d2001c0c71186031c14b827b00d24e3c001805720ce37e415f90a283df46240f78c6e818f0a4400380c7018a0094a1b4291809240fc0248291205e4e3c6f1800707923d9c938807924650f2613d80570c1a097c024903680970124025845d0d9e25da1d9cc670dd10ebe33c9108866b4d741c0431b88ee27f451641f986ca09bc2f14019983e2f7453e8c03166a1a3c33c82d7003103a664283bb04760b1407483b724c232a418495e282c34c7432c40f989c22eca072c1af01ca13d41ae90a308a20d7476d81af01f24f040b081ab009a07f4357835d06c60c6c84440f981ca06bc25d871b079e0f4c1eb83650b3603e2072c1f90e2203920fcc1af0e1e4f02072c0e502fa1c9a072c36306ba114400492c107920f5c1d7808306ca062c0fc861f26ce03920fcc1af06ba11441e79139051a13bc38440e585ca0ecca5a81f9066a14d462580e51a42033c46442eb948e0d0c51142b7a09a3b0478e905d205e0bac17487568407080c78a406d8e320e040368bd1045a0adc01d8af2856f2e4c5e4806d0aaa2f42036c06d0e3206bc1c082b702de05cc22b834b25be4bd433182d30ce606a41168a93225621fc1a3803111a211ccab78c3488af1c641c0802103522a4a15bc18723ea008418a8a932216137c1ad82b680db145438c838100da061c0c491f509be4e3c18a8bfd06b6115a036c719070214340b9842b00da2a4c96f80208b5747d496f817300d913661a28c82802f005c26c45a1834e06ac026458f8a1a4eaa2a6c22f0a99157e2af801a8b1b48fc32c43918722294a2b7c1b7223515ae5188c79152515a61bc8a148acb01ac22e432f8fee0cba2aed215047203aa1dbc23b076e0eec5a98bbb16fd156e54e8b0916722eec51340d381a632122abcc93299e473a2a6d38b235902ce059804c894f1a241c5854d015e117a252c6550ca244121ffcadb2aba2b3218ac2a923d20242101c27f1c3902460108a190c0e17a40488c2d0406294c18a8a930df6223c446888b112228bc41887f104a61ffc263876f096200fc2708a6125d24ccc31380550d3249141ff86590d8a054c9f881ff02ce10e49b443ff8a6e0cec21c8cdc862b1c4c11d8a2f2aba2982101c5e90b262982048c02114324ffc529803b145d00860108091055a2bcc55894cd1116131c895822c8393080c25340db9f123c240c98e408123132c01082510c460ffc0e4871b0a22143428a835706b613e482b90592092003c7d080db029e06943ba87b5240e129423581391e2e04b45c98ab101220c521ffc62320a22c541b2887d03db3eec72f9663032248cc7ba41c986b64172048c22b0c0e0ab42f5912b0d02492444082632b56465442281c903961a5414089a30c5a29e404881ec804300841ff85eb0a934484116402187fe15242ab84d1045a2d948958881232a0084abc8bea8aaf2e7c2a4c3ff055a1c4c11d85eb0e42214c3c9935287ff155c0c28acd0a921c4c11d855b03fe08b4aae83ff15b5156e2f593ff0962511456d4557956215061a2822f235a204444285408a930d341ad87070a922ac40c28555896244222a4c2ad20ba132e1a3822c8043186c01041ff899630040ff8ba7045a27f45b644cb96da15542a48ad303fe2e9c16c84cb02ce4dfc2588c828aab07fc1188ba68a93132c0b381ff174e46ac40888850e220e042a0c4b128b5132e89c8c2517e607fc5d38b6d05b208b41a1857283ff15042658c010e2208b45b6838100120d3497a89a9134e4c0c0ff8ad323ea4b7c0b9816f0a7f198c04e41ffa256220442291950f1e0d1c2f4822b0c0e0ab442192490b5a268c82d9579213e3ca431681ff0172050c29f44cb96da132c2a0c1ad14d5132e116950d22550fa61ee861113aa2efa14cc299098e132a081c1c10882118c08183e928d114c61a280188a534a54b1692928a4f0bb465544d18e260d3435086a70d5219a432e911525ea0ce4126816f0682027443a8a672332330a19fc4d124fe0cfa03dc07b058255da289c6810cfe2c2a287c6eb247e1a04585450380a6100a280c56d09cd10ce2f687bb23ce096c298430b8cf21a649718a9512d610cc4fb830b029e13ec2ed44e780c61b72215c1af016a554c0918121010e10ac69c44e58ada2a0a1decbd1179e0ef45ae44dd965e0d0c1a38bb3035a29da269d6652a96475c19c85d9049a0b842ef4451835606bc269818108b21c5422844db94e6138453e41b989c206e2269c1810b89019e03382e9063612743a644d1848e49f21decb13077a2e82255c1af030d0ef634983bd0ada15fc9128bc4877b18142f483090cf250a4a7882a910de21a442284c70c52017420a957324290c7e1d18c1a85c7116400a4201808a19920d8cc4b09b6189c6a283bc81ab0354909411f85c200c2031c6e1063e1b344b884ab0e2e))))) (q (q (q (ReplayFast.packedGroup 6 0x1240af8439025a4bdc4f1920908ea28b416982db05ba0ed496f8aa1220e079c1f483df07c2579c1cd415f964629a416a83a882bb1a644f882ff05aa04b45914159a47e006a097d12b0211042e00c8c66814700645e0401b803230ca000c01b27fe000408581588003006c08580a3070219e400082e5025e05745d29109092229a20aec2e5025a028c1c0849700360574000913923b24404085870702ca3d4c15280e502bd059600d910102ba0004051810b05ca44e48ec8381092e04b43838f3b23b20a940728b0d24e2160c27f8ef682bb000400d9101021613d20accbb9021600045fa82e501460e040968413166904be9ff801b8216300c0008bf101460e0417286790036056443f882f13b62caa00dc1650035042e085871318260b940008bf101460e048f3888d0f5e34a4595410ba7fe028c1728713021604b41c0812f0472479c44687af18f22c3a097c2e5021604b40518381179e104c5a5410b81460e0400082e5174a08e45ff40a38e1e1c5c00084f52202042c0ac870f1826028c00dcbaf00362caa085c2e510f243ec8f3870f18250006000815d03422b641a591f525be4bd408581730cc619a401881bf025e12b404e41bf887e12a41bc8d3e825f1c6c0ae800103422b6403dd2df23ea042c1a592f502e600c4123843f0c3e1cdc03d90ff12a204ba0d0c15d00022cac0d08c13069a4bd400c81ad18160774b2e8a72834300041728b2b0d02057400c81ad18ce1424539415d800205745d7816586862caa0aec001175e0b940ac8879228a31ac986934c81470b944fe8b2a80034ffc17280a30d4a12b4223865b09be123c34384e72202167c2ac8ba3003244e439582d32b4250b40bd800109220fcc0aa8cb1184e2f7459a8a7d183219ac34c844b2649028ead0942d070219e40518bcf2212124454840a3a85a00641c083350472222c5e084c7014648fa0acd23f0032302a084c019167903a62f680b380323062058c0190856055433740afa60e2bc2051c49102a9006e1a381ad14e5006600c801b00a702ec0ea80af149d006e00c80e90176489410f838b00360a3423084b709720af412b837a8037489405d821f00320e2c00d846107ae0af408480b107fa326c0c6401b81d2006400d85d70435006e1c5828d02b10066912801900360f5c253401b817600640ea9225043e0e2c3448053015e117c0ae80b30035014e029801981d2068405d9225043e028c00c85af0e361a9c30d81588033028c05d9225043e075c07481a1258a0e041c583d707aa165c1fe818102fe4fc40aa8cb100322ee2051c0bb244a087c0eb81a1070219e408880e90ada071c0df80810b2e006c0bf80a327e205540b285f1236a220443c878f04a643ec133822f174a1c4c0fc416582aa059452841bf8176489410f838b0b5e06fc67b815d0abd06fe05d9225043e10bc1bd41a1837e0684029c1210176075402941bf82b64b8407492250ada06fc108834703ed06fe912815b25c203a42b681bf042329cc5458a5f107629a20dfd22502b64b84074856d037e07de5918b2b168620ec58d41bf8be206fc05d922508b6056c0e381f702221a042f886e30d7a44ac21b887f0f4e0bd416a8b7b16c6507c5b941f78d024b8407492250ada07dc41a888b0e1a07e45ff8b2517f507e60fc8bef0d362fa20fcc79b24b230e20fbc681286506fe97080e9244a15b40aa81bf08ba2c3c5d28a51173a1e6c34085cc837f056c970811101d248942b680bb038e05942f8822f037e2c8c5958b4316361494305879b07ba21b20dfc5f1022202ec0e3868105ae1eaa0b2ca2d1516297c534868105ae0bd43d4879a82ab339c1a18345145903a607481518dc610fc91280bb0d12131418984ad057a116c996405380a6086a074c43f0d1202ec912838b098a087c1eb8467095a12bc15e804d0d5602c40df849281a7473caa08595299e1724621406f82ce32f2027c4d125110106a5a818880530d6c0fb82250052013c38c806f01a64dcc19c804081a707dc38c80290e220cca037c04f0e2a33fc1ad87190c7e0d94a29804f005207dc3888225058a0624a5a8427090a0f641f88d36809f00a41b2806f009e05440c3404f80de0b3416780d3009e00a41ad82c506ca1a740c140d383ee0d940b2404186b60d9438a8cff28a602040fb8711044a0b2c167804101d100a616282cf253a0d84069871906b607dc112836528a600a40bb8ce106b60d94a2982cb0f421084242966280530d6c31f863706ca18eca2980d30e3207dc388822505960b140fc84f3078e00a497a816f02e64cc4018895128f60e84218806f02460552014c7a1005230120fcc7190e2213cc1ad836528a607dc11287b281a71c44321836503ee089438c835b01a633841ad82cf0e2a0b2c0fb82250c7e0d8407f8719024601bc1ec837d01d24bd408340d383f207dc112835b06ca08445c684f319c20b2c0fb822516b21a2493084610e2a0b34167835b02ee0e142ba80d2842307dc11293c683f307dc112843f0916122432e837882ab09b486890a321123f440aa80671db507de1ad82cd0e2a0f3c38884b505960b14167836503ee363ca29863f03f24bd49ff8b37266230ac278826f07f20f1c01681c30b060fd43948c0507820f4a0fcc715059a07dc1ad871105960b140fc823b0f420edc642830920f507e616282cf018a) (ReplayFast.packedGroup 6 0x17a4270921f25c62aa2027d3ff0002014403b804f022a1c3c1a6871309de031c0838a4d0bd219e40958a9915962b1c2bb84e10dd2131c68d8aa8825719e4095943f15ad04ae20d8b810aee138400f81ad14220d1c54d41158e1e0d34389823b155a19e49ff8a9d09de0c240838ae12aea21a4263809da25606b4509404f869a4bd429784d10e12013c2ec816f222a198c004809c818f0ffc11640c180422862040cce907f901de1a6852f0e1e047c03b407b8a7a0f4203bd595069a0b8433192f52a96091c8f5861f0e1e01ec1538077018231340e08081022901deaca861f048e0d34153807b00ee14bc063954b02ee0b8433192f523d61c3c38984ef014625442e992c1022b04541cc411f872a030a063c2df023d0146028812b069a14bc97a8365000200240c3846102de0fea028c121000200241a692f500a20ce48eb8663049a0272028c1550242000400493ff09be0d3497a827b0e2605cc0ac817f00620144095834d0e2613442778b8d0b3e0db433180c727be44520aac1210002002409584df069a4bd41b2870f0e2609ec268870927aa0d5443e85d90bae05cc88a803100a2198c5c780c706de0e0c1e887b30476305c394412b869a055413d81ab166e035c97a80010e26057409581f3255e020c21a81b08257000409582ad02aa05741a6827b03562cdc06b91e900aa0d8c1b48535032a09fa0aec34d25ea05ec0b7817300620dfc004846082b305dc08384ee82ab0d340aa815909a21c242ec852906cd05660aa86e306ce121c3319295067105560aa8bfd02561c4c387817302ee05bc97a836702b21c0c13d800109de177c67f9609251610d42c1862718b505669ea870f00020d9c67f9609251610d426641558e1e09ec1ca8b3682570d34095412f8322395a095c12b025e56cc5e6929506cd04be095827b025e49fc0da412f867e03143318079018104ae13d812b01c22cda095c71309a20004095800901ae312c0b9816f02f64bd48f6846100a200c488a836b0bb2135c384412b82ee574c9818c4a821705ec171410986461572074c5e703d502ce110835881631a2426240af8dbe0a6a051c449063d01ee1a883f680e3051c9ee401d829a334200dc14b0a89006613d87c28003006c03880a30002130400c84f32175006603d8019035a028c00e8a91169601c438b838102b221fc3d380af1865006e038801d0146056443f87a700021384613801b08562a4438b8381169602be2ce82e4814701ec038800109821c4c38783810cf2028c27080af003206b41728b3510fe306426d87a70b39028e038807b069a428203dc071003a000403d8159179e21e48a290fd15e221e48a28001003a2f3c0b693070f8a2a4203dc001016601ec05980a301d221fc3d3807105ca02c43879307070229442ce8b0e816302cc05840e980e248fc05140b380e2000407484e1021248fc38980b282131c4c038800110f2451487e80e909c22b8c38784b1260e29f488482e481d300040b68071015a21e48ed91452cae0cb43898bdc815f01c400086ed0dd613840744071815e1c4c0388343064600040aa8b3509c20424b1c930710f22eb455040af80e20d14000801d15220b942158c271a4602ba038c01d000201c4270810b179e309c0d48a91068e2d2a085c071025600042708713021504ae000807100f713843898bb880e301c403d812b260e0552095c07100f602c60c28001173a0f743a880a314a24ac418c832a80f71c4c00084c100f634241a6807b0e1e0e04389800109825704172867925ea000408580b118521ff400c81ad2bfd02c656880b117f501ee03d834d020e04ac5508347035a285a095d2f5016204aa083d2f52772134c1d1810682572d0c1a381ad151502c6172854f03ce07ec81e4071803a2f3c5a58347035a2a42024c16706550076097801d00e2012409784a9035e02c4221800105ca479c44584c7111a20bc3d787a709f211ac34c86af0cf208e40ae82d522562a1ca788c79171220744f883c3093e04ac406880522ce1e0c1798867006e06cc0fa85ed067615c4308843b2aa212920aec4a900022c3c08481a90a4628b458d83e90b562a82058c12f00020b9402491e7111a1ebc09284df18fa1d4c1c0823918f22c3c08481a925be148c5168aa107d22c6a038c12f035e01c426f9295030d01c61728049025e479c446882f0d321c5c258830307021ae444584c7095210fc0388c1b003210aca4d912b2b3101c6024812f00e21c5c17291e70962222c26383570a2212a4058815d171e330c88a415da5ea0dac8c484d3020f05bc083412f85ca479c44584c7025e006460c923f02162ee46878b3482172cd40d6810a825f0b9400091e71116131cb1c8699270a059c00c832b025e1962024c2e50092000426086f309e21a648f3888b098e057427083eb270a58e486a816701460d741a582b882bb000417291e7111a012400c8bf5183210e44f18b3482170d1c53e404985ca0064024842b0216479c44584c702aa0c6c28740498352042c00c84f905ca1a6400091e7111e22344458831098e057c21c8165021201244db815c82cb131c42e83b082bf2c8c8958a6882bb19fc29187ff0d32000421c812d25ee278c9048475145a0b4c17b83b525be47bc55086b5045610cc65640498002479c44788310a7619fc291888d0ffe1ebc3d3869902ba)) (q (ReplayFast.packedGroup 6 0x3aa40e18ec11c0e3b2c06c814b03223a540bb94d92466476415f807f04b6027475b406780f60d5c04d80a1069652d403e835b00ce18c47d5812f11663dbca6c81e90e99019e03e818700f601f41ab809b069652d405080a30282041c191816702ee019c62b807101b20afc12d8d0127ae02cc0c983a71c9d02ce1018a9b09c23162038cf011c7a0e9c07b8d2b0446517c6814067813605dc0b3807b00fa0d5c1a594b50142028c1068141020e0494a6c923323b201fc03383e3032e3fa471e876d0ee245b466d80450f5e224c3578cab26ba15ac24e80e716720ab40aa406788d6083403e8141020e0c8c06c82bf04b6019c04e902480cf019c0228059122e3a14270807081470fbc7db955529b2036484b909509fa1d32050c07b069652d403e837104ba028c17482ed07de028480340a380fa01ec1a594b506e23aa4765819105ce3a5475b80a1a9b248cc8ec807f013b02c40ef409b831a01f61ae807b80f600c4050852f25ea031a03dc03100d60284083807b0a5e05dc97a8367035a1b0494a86d70db2035404e84ef1fa2428c833901b1e7e434486b80d9040e0f0c1c78edb05da044a03dc0d700d64bd40508107035a4cc40bb84f3063a428c7e88e6f203648cc94a84df29b20114066813b21123b6c868820900cd00c603581070062170c00040318142261c018806b0142041c1b39295016500c697a852f014205bc018817d00f64bd40de837f04ad01ee03581070b8501ae050810700d60384297817702de06bc0aa92f5006201f41b387170a22143494a807b072a4a7203dc5832b66189c62d82c100f6056203ec1ad0142038423f92f50a5e05bc0188155035e01ac03e80990136035438b83610a1a0fd40778c21014608b40e086b518b5026e0508177013601aa070c06b25be14bc28680e081df036cb3182e707e9038697a82e10a7d01ae05081af00d60c74a6c851f19d60a3a035c0a124fe01ac06bd2730143028407080d723ea06bc02040e18142137c25540d78142115428a8bfc8143038406b91f50a5e25bc22a8107014103868fa8189030e52d42f040d5843a4cc41b340b381fa0c7204dc10709ed026694a923303f20d9a035c71725ea47d412381af06ce01acb04927080d701ac1b3406380c60d9a045c67d061d01ae05984ce80d311fc18e404987aa06d2019cc25009e00cc5d88b9f096250fa019c03309c205b411882c4806700cc35485e9137e2f64302841b045a500c1a1803b0b32220456d856d108a187c9128721181a0aa41cf806b14ea303c11e81d5094100ce034808b0476026427081ff0bd200cc43c91db0092523a04cc5e9009e2ec404c854915b502669838068811710ac034c04f011602645298c2502da138403482c4813307fc04585e9009e008430f80990e2608ec270834f09de2e7c9ea852a813317a40b6822f04d608b2045c04f176229d42a08b7480d30d141a18a2e80c32bcc8908bd080bf026c963809904a500e6346869316b900ce25886e88007092c0d7836508aa364401990d1214634d4833824b06c642241068f7d08aa000c07090cb0072037476d821906ea0f0430c806121ad00ce0348f3f0286092c1b290671efa36440d381af08aa017c86283b501de00cc9c78df88067115400180330116035412f90a281df07f410780ef21ad01a679f814304960d9483384550006432c1df80fb030237e4851825f0a9601a207dc24b06ca419c06e84951efa3cfc07d84550006069c07090d51db60804a7c8461105a43120a2c34b062904f60a2813d1ded0b36831862721a50a3635f828d0ce9026e04d92c68583028c27b425d86ae0b32071c14113123eda052c25d06aa038c052847d1875038e1aa8bfd10fa038c38784f50582111212ec25d095a53d212ec00924e612b412e42899a4e061a13ad38f051108fe11f870f05b508fe05a836504ea0cac11f8243018d0b6e2158687016a06340918121010e12ec1c28392853710ac24641d5a30e0a6a029c0b50bfa014c05d838b0242075428142cf977a2dfc8848a80828f18042bb801e8197137c0654141829605040a38f0109be3aa2166ce5b05d2381a165c3d50eb90b160c783ac840303dc23684fb1a7904de422862d07824654142878f0456099442191530042078c1978cf51f3e211c186840704010466972951f079a046409b42c380c6560a15ec51109e501ee29792f500f60b84161407b8bf20f9c97a833902de0b0a028c62300a1013e311804e8053188c03d400180520002153c62307790a9631183d08437188c10d429b8c462e6a146c6231081046e311811a84ff1134000426f8c461b6a136c5430001099e31183ca848b09140004257a9a20002129c639000109362048000844b32840004221990e000209ac135000108463118b0c83f7188c39c41f98c462c5203ec62300f907de2b1800083eb595400041f38c46233a0f5d3ad00010776454800083af188c95f41c18c463a720dfcd51000106d631185ae83671c5400041b18c7a00020d4c6350001068630a800082e717d4000415f8be600020aec7110001056631185a682ab1c640004151885a0002095c645000104563438568820f1c4402740c78d0e05ec3a980e508dd0276279866080ef13844de40518002014412c888b098e027454e4051a7fe00040a885e928ba01445558a9b2a220d1c0d68a1080a3) (q (ReplayFast.packedGroup 6 0x4b8453d40418366180c34c8b9900662c2403294cd153a223c11582ad232a0a04abc81e101a62cca019c681068e56aa014c00900522a0200bc0d5002d00a62fc800903662f845fc869f16720b543408557184600a40328bbd0a62074c603402980122b9cabc879706bd009e1d281b300123074598866b232627f41a38bb5035a1962012c50b0f4100462638cd90b19003e2f685f1074a014c02a400982ba00240078041069e1c1c00f804f2202004200fcc0524fe0a2a008c4df05110026389870f0012003c02080a9003e08ec01280270066064484f8f75029a06943b98775240a481c014909d19d600446f6402980520efc277846b093d00ce00780411f75009e06880cd019e3efc0138fa0804b00940208e5e804f0d84a3a8276803f0024007804119621c3c0548041001e00243898025004e13ac0199663090a013c61880b1003e4e840519592803f0124852857f0aee007c4974027acc6177465882a326b10096012870f130d0096ab3800f81861c1c007401f815a3022007c041018606bc007800909de00a484e81ab035e31541e683e51a8d003e387800f0186009c242847d09d600cc235802500820d8c0498caf16ae22044228363035606bc2b68b8b003e18bc73090ad20fa429c30288e7008a08340a783b51302462a049c0c309d600cc0208b57110221140a385e90dfe067c3bd80b101261cd4ac981d701460a9408796468127035c5eb4027801e030c37f8041035606bc84e821102362e32007c0c309d60094020836306ca013c00480271916427c1df809304f61fac14e946b28be02bc676817b0292003a049c70f0012030c37f8027171a13ac23580250082013c36f80b1213e0efc645836306ca024c49a8267230e33b4105817d02f642840ab85cf029213ec8c54093835e061404990a109f60382013c70f018613ac0198485004d038654e8a1313a22b7a013c00901861bfc020870f06c6069c36f84d50d1232bc20a82a5021e1182012c1a72a3a0094099802681af4b54604402781ae009c06186ff034e06bc02080e1213a30c44be826f091d0386013836501861c0c9b2951d04920a7c9c781ab0dfe069c20a8009171a07bc1fe40d7887e009e0d580c300820d940d784ef00524274618826f004d030e1ae80a98082428a013c98b0dbe4d94061861f0596564c0134097984249cc0e240418082025c4c5850a812f010402786df012710ac05a85fd01260d9416481f30656246c28b4093816a014c2c88c312ae5010602780a90082013c04995a10f21024e0278097009e19e4a1f80438e02364a020c093009e00d406b870f042a125c0219409089e349c02040d7809e02a638987a0812f1c3c10a4043809e00d4004804301d604b47aa4043809e00d400480428127013c0d787a1006a0024387835d042a125c9b38043a61e03aa020c04f0e261e842028009009e1b7c383834f0e0a0104463813928122a9c0218182806b0bac1a383451609003e0be817b02f2055c2e780f5001e33f439f8ead2901001e00480d5000e1434278400781ca363c06b835706b6038c0038d671b0635546868cd5188208340c98c8d271e49fc7878c6504f630f412f84a2800f039406b835701aa00246c780e306b6125404b80930b864bb414a827309f2555c318820d180a231c0bf83c9038608b401a80e10ada03bc62c8035041a001c2c78f010c4a1064054830b163d03be01a820d000e35240898f0081c309cc0038729189e260a049c0e52aae18c41068c05118e1c5c35f86cb0daa043439480e1012605fc0bc81ad00cd03866028631118e001c27483ed031a097c08593cf1a99025e9c78189271e49fc04b80650a2d035e6c780d501ca01ec125831d012e4e3c28b40d5801233942869100819706240c384df04e9031e2d180bb244a0e2c10f88db0abd02b60b684e1031e02b2059c3570db902ae0b98400814706c41ea83c481430004095409dab9a2ef2032c34b00f500a6ad084412202057420a83e525ca446c04e817d08020ff41b280a10836533c7b4817b194a002402783630e0e1c3ca358029059a13ec850806528be07446c940a182ba1054972809d223605f41fe94cf163a0f94200817b194a0024387804f005208ecac98c170f4242ac76c90b9217a080479b409da2364764880870722361054972815d0012013c04e8ce109790276383870f02ea047a016c02d00fa01ec1a5807100aa0d5c1ad80e309d202740508c051be61f4485885a9198a52fa050c07b06960d5c03e802d00e2038c1ad84e900aa027405081770662059c08386e306460afc173830901464f5c18b80b301561dcc3ce81a509f213f427f8d2f0fa218c428e919d08a60a340a240aba40a02aa059cdcf05f2378a050cdeb2aaa425c3e880a12121028e8138de11a021f4481080a1a97e13fc662409d80f60d5c1ad807d1f563edc7808fc505f2026c7cd82e728be3e3a016c07d005a019c7e2402d80f60d5c03e802d00aa05dc0b3835b0696041c19180671e6a42046a582f9013a188481b409d80aa28c451282bf0d324c64270905d18b23b5a04dc4df00fa01ec1a58071013605dc0b3835b0482041c191809d06921f2c3a584e90156375c6e7813f057d027626f807d00f60d2c038809b04be49fc1f6409b80fa0622038d4b50195019e03e807b06b60d2c083832306ae026ca5a80a100ce) (ReplayFast.packedGroup 6 0x1fb43fa84c70ee258e40b080490679007e004801f1742298c89085ed00a62f9a00fc00906a602f400f84f31cde49fc062936500f2327200fc009017a006c96c816724fe39b400f829b14a9007e05e8613109644841a183290fda16dc27f840e80330024007801b14362acc16a8019030a0d4c1a1857315ba428c27a801f102222143ec923f00020b44575401fabba0c9a00cc009035a286a007cd0f001e00640c281ad0072284200cc0091a1e003c00f91e711221dbc00c8025007213cc52b807d017a0124ab3804f80fa399446384df00cd01260b3819d024a00b201cc0092bb10096004801b23ce22443b7888d105e343c5248a4506a64b6405e816724fe39bc0cc8e6d09ea13f45438929095a294a00cc0091a1e06b41a981ad053600242fe84f3172a0cac47a809f0031007e004801b00aa00949a1888f11221fc43b781ad016a2d441a98b4f25b2547c97280bd02ce49fc20a819d033239b46e385cb024a067c0d184fd011a2fb42f184591251003e00d8d0f0d02138400f80252686222c263800f0dd1009602a81ad0309007e340944909c2343c34c92e305aa4e1499785b525ae0ddc2df8167099216cc2f6843b0f5e007c0c281ad27e21b1432c401f82d605a40b3801f004a141c0cf82b8804b479c4479195004a03740688282804b479c447919505aa1a64012803905060a1c0f182ba80730b540c881950a0a0bf463c83bf060e4c6a012c81d0f3e1e943fd842500b60efc391850503ca154a00fc9ad110e1a6468c924b14524ccc0f181e7082e10741ce936b0575006e004801b0092013c000867f00de08ec01c8065035a01f400f8a8100aa289c45d88bf14262964346935d15920b5418480bd07ba223428c8cc919e61bf43d7882f0872161c06480f31901007e004801b007201940248523003e2ce454e83e9162d007e0048025003614cc027803900fa13cc0b981ad00ca1b8c1a381cd003e27fc809828f06e6508c0058135044a028201cc009009200e45de806f04761a3400d85ed0cfe013c2918b97013a0f74307888f288e211c3d0822903e901be0d9804f801200e40278bbd00362c2403780090072013c5848bbd149644ac43c8b5321f65332037c23f29f608ea027c009009e006c0328ae700f60d6c8f48a8104562a1429180490bce171c5f0404f8012006c33f807b06b601f401288f104b2223c8f4804f047601144e384f3022901160048044809f180c00d94fb0a72289a024c009004a00e45d48b6f0092019456a8c07299a223c8ca807b06b647a4537935317a501260048025180e00e45d4806515aa18445b78699003617b433f81eb14de577c5934045800e005201cc009004a00e40228c0713fa2c9a022c009003601142f68049260e2b9c2c98be0809300240228a81068a08bc00d803905b21582022c01b0cfe00e411c823b00ea27f411f8a26807300e40228049064600945b7930701e211a2024c01b0bda0c8c024823b0d1a009400d8523164e2a74ad786d1111d0126004823f0ab500e600d85ed0686011401c82ef155900e601c930700a900e64a48038808b00245bf4039808a006a012c01b004a012402785ef007225246a14039804a013c117829b064601243d082d700361a0c01c84410d0e11cc3df91ac809f002414d8025064601243d0801b0d062a045db80548093002414d8049004a0c8c3d08af916722c84513854d162d005e00480168093009419186e1003614cc01c86a519c612b43a9868705a604045c784e706e615b432083e52a42059c0bf84df020658dc2cf9457037e1e843eb83270f8220c433f8536808b17b46a14039801208ec0128323003600e45bf8c852c3a0a6c5404039803617b40128323047619ec346823916be183ca23829b01e10096004802527fe2ef400d85ed047600e433c8b970c1e511c14d87a080834404013c00909e900969ff800900362ef45a9867f036600948c9401b8012009c11d801b1952307403281ad15be196430884ed1661006e0138053003500c616a83090d261e9c3d7813105e20bf44f682fa803700c400d823b001219e4167401b8062006c03281ad27fe010402240318012006c21f823b0cf21a340188c8515f2019454e856723a100c611d868d0cf200c41a182d7271900c60048689047600c40248b530bf2014c211922f0775012600d806527fe011603e80090dc61a2405884f30906007a018c01b047619e41a3804500ca06b450980550c220c2467984950161006e00d8031008b014c3d040318012006c642803302be1a2411d8679006201145a9842310fe46d402983b8808b19e411c8b67001e578437540318012006c642823b0cf200245fc8b7f0d3e2ef42068d29180e1eb4892806f2571006e0048033000208ec33c8065035a4ffc278803100fa0114006905d1f8a036400d89dd13b22dfc59c8bf915ce2a0460382d5022e0aac24c849a8037000482e823b0cf210a44458357098e42048da801a808b002403e93ff09e206b4032803302be000434480ed052e04b40338123281201c4a6a8f011b9e3c9478e825f0035010600495d0806700242e140298012001c03e8014804f009c0298028802f110400b402980521abc0a94029801206cc0148b7f00aa2d9c57c8697006500a60d980290d32010459082970d0256aa020c0290082289c34082d513fa292c9ff8a6f0a36)))) (q (q (ReplayFast.packedGroup 6 0x3444584c728b657cc009868d0bd227dc2b694071505004e004800d1116449444788450fe2465430185e9006606bc010802f0d3200ac46b88d5012227dc316856d0782014c9ff8a75145e489432c816501d2130c21d8439087a129411b823314c2004c99987e90739014e06f8a531f464dc48d5402f80aa06b41188b5a801b0964004c4b100120194017800d013d00be00493070012019401c803300da12c4076945b10fe21e48a2802f00a603ea017c82f005e0152029d30d045e4bac99c81672272029a006c0e322124c1c04e4009806601b40068009035a027405e80611346214c3c9805280c315b42bf92250095007601982ad0d26181c2f481af09f2211409b89a2801b00cc00493ff00d60d6c0d684b1035e018406a80d701c2039c04980a90612516c006887f06ae22f441790491f5e41fc21c94f1150e0acc15a801c80c30d6c2f48033035e13e4303806104560ab4895834706ae098c1828fa1110221fc824803703964654422882f0d620a14197862c80c3015403c8309254a01bc03087ef00ea1ec443994f12a06139203acd2918f201d409284a90d562e34345808c80c31ebc4178d292a0601d493a8658801303ec25885e900660c8c077800900c202f43de842b01e901862f491210686500c42580e110fe21a4884802e8013002411640578bd2448404e8053a6a6028a026c983121e143425940318b1606bc27c82b10c4e197c7e585111fa100bea81867d006100ae05a81ad085600ac041807f03fa0b1c82f80850426021c05a9119048655cc9838251024206340c5829b047e25bc08280df006603e415b8df9011239ba015c0b500a600ac02b802f031a03fc0c4402f8bfa02d40d58365009a00bc1c3840280af069c02b402b80a600ac05a859103b60d940428057823a0632029c42b035a02d402b8365031a062402981190246021465181da80af17f405a802f00ae59842c840098012018207dc009054d03e600482bc80db002403640f78012137207ac009021103ce004829281cf002407340f180121e2200ac009002903be0048a7e81db002490a40e580122952071c009160103860048ab281bf00241a940d980122bb206bc0091201035600488fc81a7002456740d180122e82067c009186903360048bd08193002460a40c5801213c2061c00909e502f60048aa4816f00245ae40b380122eca057c009165d02a60048adc814f00245bb40a380122c7a050c009168d027e0048b12813b0024518409580122a4a049c009143502360048a6280f3002453b4075801229b2037c0091519016e0048bc4809f00245f3404b80122d02024c009185d007e0d9801f0bd2006400d804907d64c1c5128a21002e037c34386a5095a1402024c019003e01949838a1e803f006c30180050bd2019400c8b03243e007c2d88845179615b458386e1002e338c25682c2803f00242f4801b0c06001403280191606487c00f82510d5e012458386e125b2074c343801719c62814352847b095a139c0bd817f15ea15b444b869913ed012600d8603000a019400c8b030bd2487c0cf84fd008a002435282510d5e019458386e125b2111c23d8687095a04344e1812302fe46dc0538260803f006c30180050bd2019400c804908ba2c9434a888f111a56ac3f888450f5e19dc3268b03003e2f2c39082b5120e2bd4004806508ba15ec2bc801b08361a5402586030d5e013c7fb809513e20bf42a89644809f00242b680650096117424a804f0aa20e5c4f883030f6e16f44af404f8012019422e86cf0822078405b829d054202cc35284f5075642a2024c603000a019430e86a30092223c446888b11221fc442287af098e209c8da8b030cee191c326841b179615b479992cd03c20e342088af513e20c0418181932c6a1b72024c603000a01948f38af48033006c34080190be20d1c03280491a1e5444895887f009e138402d81b32b56194c5a881d308821a1c23983a480b70194895887921f6016a027c0651a1e44ac43c90fb0d020d1c2f89511009e016e5a78a8f16b5013e1a3840b03650126004806500321a0400d8049174206e416b84d909022f6a024c00900321a0400d80490372442416b84d902ce4b645bb404980120064895887f110220c403283470d02006c02480f925b2110467281d302ea05c45e2934b0ada07c422e80392b8e11cc3438bd080930024032801b003244ac43f882f0d020124b1d81b317a22a1c5ae40498012019400c912b110220c4024911d178a00241c581d309e64372024c009092a44ac43f87a700ca0d1c34083730092118408882f5038e0734515404980120194397403980121cba00fc2a90e42000200cc00f00ca0024007868100364c1c372801914aa48542b98a7725b2059c96181d318cd0066004801b001e4c1c02a80190d02343c9928699111e22344458845105e131c00f8a4925b205d40b8803908362f2c2b681d319ca07c42b286588073002496c817102ea09140db81d909ea0d041bf847919d209b200fc4e1287e14841d984370366201c1c840198012019400c930714c5006668793071489003e004800f0032007c01c81ad14c500e6004800f0032007c00d81ad007229dc27980090d0206b402a82d5017a016c999838d00de21e4496876914da01242ea9525009d01be03e84e1035a4c4403384df005a0ae202dc4e1035a) (ReplayFast.packedGroup 6 0xd5c00881b3001e03dc07980c32101003e00980110036138400b8005035a01f403280010186003c51e807100ce42ea00bc01b09c2004c0d6807d00ca002415c81df018605bc93f807f0649003e007809c802700ac0088013000a06cc05380b301920ebc03c40138036004c07680ac8027001400d84e10366033405b80e50cf217c4374887f0f4e002402d80ed0b3a027a008c013260e002400e8c67003e001400d84e10366004400b401f800a319c0d984b10f222024a88827116a1004e00281b30962007400d80131116131c004802b076619bc2708790803b001403280131116131c0d981ad00fa000425880090cde030c03384df00e2107c0c4809b068e00b2009d1e7002500260028008802f006c03b82991115004e00281b3003601dc5ba86d31555004610a85d101d900260af868901620e2c257945904fe0934aad400782aa001600280130012003400e801b000e004413e804e802300ac002800700260024006801d003609f400892490119004600980050012003400e801b000e09f4051400d8cfe1a040254007800e0034002802b002e0024a2e80d701aa001c00986af09c20ecc440887911061fc442291db104e0e2406940098012001c342871700fa4b8405d838b244a07ec95b8044801300ac00280ed002e002407280b7013e0614011845d0022220402e4011a32a55e2004c0070026002427080c700350026015800501da005c003801f0d02002407180bd0a8e4b84008401f800a17a400b8039005603b4378888110f24514010801f0022008e9708006804348d4049401f8c021494003961b07b6031c10d4013800e1c5c00d80170056001400f8013013e027405e8cd90f2a015a009c017000a00ac2f4868101da516c4408879108a4514010941d01e21c840094021802e00ac00280930076039200fc01f00f60d6c0038717002e00ac00293ff015201e4156827920b9007e015800527fe01e41a380ae802f001c00b801f0e2e011200fc01d000e12b434386a500ca00ac00280ed003e139c00c8ba30ada0dcc5f2815b0095005e00b80650056001407681af06c606ac0d380070d0e263c256843f0ada117c1b9812917ca169400c804a802f0194015800501da06bc1ae8007002e031485140138146034489080d2802317a4002845d01b201cc0504005805600a4009860304b2222c26380110f2200bc02e8005144900460118011004100be12c888b098e004c014879100ba2c1a014c02300520046008801f8046001c27c8687095a10fc23184df01862852008c011004613e400393ff003e037a008c02f000e1a1c256843f08c602c422f812302420e14043801300f61e4412c88f111160044289402f8bd2008c27c8603000e09644478845006200bc154862d082a02946704031888e001c148911a805f018c003402989f20102011c01d0035008627c80288027001c2f48013243e0032009c0132686222c263827b003a006c1f584e1066e00fc0b38b0300fa0ae200ec717000d004e00e8013030a01f4003871700a2011200ec0070e2e007a009c00707d6003638b801a8013027415680bc800f001c9838009001a12c4a37888b098e516c07a84b10012001c006946f1116131ca2d888d0f5e1a34032860301d6004c2b685770afe117400e8a1f061234a45a4923905d5007627692251615004e2f48009096200cc003800d28de223c42280651116131ca2d888d105e03ac01b88910ede1a3413d8603035e13e431494f1007a1b2400e890b143e241c06e83bf0e7a1b0c12a918b0eaa44c409681670336061c04784df017e32d42039102801b12c400380650012180c0068005042a516c43c90fb299a2d6a006c00700ca294c006888b109628ba003c4b1005600cc003801306b606bc004806b001a222c26385e90552223c422945b007a449443e80cb02ce0264034836107ea143404b86b5004200bc8d58a52800f00243018033001a00c4447888d111610543d784c728b6010c0d680c1000e008ca7d80468047282429c8a9e800f008c93a838b27e2001c040404789da015432c8d2924ea283a021c18500563492018c0090c0617a4006888f11162114263862d28b600c418a8231030900c60068009111e2114373856d0c0617a431693f7006206b402384ed150500c60048603030a001411c802b00a9004e009802b006100de301862b0b1625aa00ec96b029e2a52009c009001a222c263945b2be6004c346888d105e223c42291950f1e180c2f48033035e13e48958265055a210c8a989a3050a18b410280b90b120cbc7d18357003a3e7ca7081c9044e137c77940318012003444584c728b657cc009888d105e223c42285e9006600dc0219121115e22b4018856d118a03aa018c04d055e0ac434681af09f200c4271896b152a0c4417383bf0d861cf47c8874928be52fc13494b51bb100c62c480df006101363468603035e13e44fb862d011615b420a832f1f460d5c0264043806e0024006888b098e516caf98013111e46540198053008e287c11a93090085014e0d7896b0606037c1b340378012003444584c728b657cc009888d105e1ebc3d3888f108a17a401984f90646015402982b1055e00dc45388a306921f3402384e312d61cec54a40478ada48942c04037855e0ac434688c51a5231e418482d50b12011c09384650a5a00dc17940538012)) (q (ReplayFast.packedGroup 4 0x5440ee8175049e00241b181bb0b41002600280df00020d9c0028011001200340d4800f03ba002c223911b01be1b8402f84c10366000494a95b32cc6036c076821501ea03ac12d8185004a287a006c0050022003400784470366000400d80df22360f9400480ab24fe05fc0be827306ce33840b192950642512c10b81ed0bc60fe40fe80db027a149a008c29b001d0036008800d0036127400b801310d2131c00793ff0cf20a6c00480ed0cdd005e00b800f27fe0044006867900b2117414d800900de03b402480a1073e46d200bc005001e06840ee8229088e446c0b393ff0022003433c829b001203b463386eb110221e44189145002e016c072809f0b0a4d2a00bd1a904d6038a009c68f0afa1b22006c0050366004400793ff019a016414d800901da025400680cf18ce08b41cf86ea8023003c9ff8005002600440d98d0f00320614a85802b14a5004e002868d003612740088d0f003250c40c286f509da223441786c90ada15f422e802b03ee2912008c00f27f2001400793ff036605d40b8822d0d1a005c0098010802f00140d9822d23ce2a3c57b4013800a006c0d9822d093a003c446882f0d9215b42c2857d03e2074c59d4011800a19e4346801b093a000406f86f9111a224441788270d921aec1e08303157d003e002801300f6) (q (ReplayFast.packedGroup 3 0x882005c005003600240d9800f0022019c076821501d603d401a849718ea010400540118022006c001835d1f8a16a48584011800a06c4007801b0012000c1ab835d036644040c38f0f23b20f24aab8c050e5208b403380ed0f2200d43599448801f000c1ae9552801b0024013400b800a06cc11686790012006c5829449160d000e004802700f600ac002800100160d9c004936700060014000800b06ce00240cf8167214600d40768de501d5002e00280090366073c1b180150013003c9ff800f00120014223911b07ca49bc122817502e215bc1a0837f08f233a412b4009800a00340d881a90022003c22380012236) (ReplayFast.packedGroup 0 0x3800d0006002c002812306ba00240d9800102e6005422c84bf044a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33708 : (runProg 6 (evenMask 217) (s33708,get4 s33708 0) p33708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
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
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h15 h31 h47 h62 h64 h78 h90 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u106 (R u102 (R u78 Z2392 78) 102) 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s33708 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3721,(R Z7513 u31 31),(R u1 Z4 1)⟩,⟨(R u4 Z976 4),Z4712,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5815,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u53 Z2807 53),Z6893,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3877,(R (R Z7694 u47 47) u94 94),(R u68 Z172 68)⟩,⟨(R Z1151 u31 31),Z5177,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2224,Z6074,Z2224,Z2224⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7025,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4251,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1367 u31 31),(R (R Z5326 u90 90) u91 91),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2472,Z6318,Z2472,Z2472⟩,⟨(R u128 Z3244 128),(R Z7199 u47 47),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4525 u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u102 Z1744 102),(R Z5494 u91 91),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2678,(R (R Z6558 u47 47) u94 94),Z2678,Z2678⟩,⟨Z3493,(R Z7385 u47 47),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3758,(R Z7554 u47 47),(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),(R (R Z5077 u90 90) u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2047,Z5844,Z2047,Z2047⟩,⟨(R Z2857 u103 103),Z6920,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z225,Z3962,(R (R (R Z7737 u31 31) u94 94) u110 110),Z225⟩,⟨Z1178,(R Z5204 u90 90),Z1178,Z1178⟩,⟨(R Z2265 u42 42),(R Z6130 u94 94),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u121 Z3026 121),Z7074,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4292 u90 90),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z5383 u90 90),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2507,Z6382,Z2507,Z2507⟩,⟨Z3319,(R Z7239 u31 31),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z765 15),Z4604,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1793,(R Z5541 u103 103),Z1793,Z1793⟩,⟨Z2705,(R Z6638 u110 110),Z2705,Z2705⟩,⟨Z3548,(R Z7424 u94 94),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3795,(R Z7603 u31 31),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1058 117),(R Z5099 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5954,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2904,(R Z6950 u31 31),Z2904,Z2904⟩⟩,⟨⟨(R Z328 u79 79),Z4164,(R Z7776 u31 31),(R Z328 u79 79)⟩,⟨(R u96 Z1213 96),Z5231,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2295,(R Z6193 u94 94),Z2295,Z2295⟩,⟨(R u128 Z3085 128),(R Z7115 u47 47),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4336 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1505,(R Z5407 u90 90),Z1505,Z1505⟩,⟨Z2600,(R Z6453 u94 94),Z2600,Z2600⟩,⟨Z3357,(R Z7263 u31 31),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z851 65),Z4640,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1837 4),Z5573,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2731 53),Z6716,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3594,(R Z7448 u94 94),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3839,(R Z7654 u31 31),(R u4 Z154 4)⟩,⟨Z1093,(R Z5145 u103 103),Z1093,Z1093⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6014 u110 110),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u121 Z2933 121),(R Z6995 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4190 u90 90),(R Z7824 u47 47),(R u68 Z365 68)⟩,⟨(R u121 Z1280 121),Z5293,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2351 62),(R Z6254 u94 94),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7160 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4388,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5458 u91 91) u103 103),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2658,Z6510,Z2658,Z2658⟩,⟨Z3418,(R Z7303 u110 110),Z3418,Z3418⟩⟩,⟨⟨Z917,Z4676,Z917,Z917⟩,⟨(R u53 Z1891 53),(R Z5737 u103 103),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2751 117),(R Z6803 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3644,Z7472,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3727,Z7520,(R u1 Z11 1)⟩,⟨(R u4 Z984 4),(R Z5057 u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1984,Z5823,Z1984,Z1984⟩,⟨(R u53 Z2817 53),Z6899,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3881,(R (R Z7702 u31 31) u47 47),(R u1 Z176 1)⟩,⟨Z1156,Z5182,Z1156,Z1156⟩,⟨Z2236,(R Z6089 u47 47),Z2236,Z2236⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7038,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4258 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1398,(R Z5333 u90 90),Z1398,Z1398⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6334 u110 110),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3263,(R Z7206 u31 31),Z3263,Z3263⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R Z4532 u103 103),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u106 Z1752 106),(R Z5499 u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2683,(R Z6574 u31 31),Z2683,Z2683⟩,⟨Z3501,(R Z7402 u31 31),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R Z7562 u110 110),(R u65 Z30 65)⟩,⟨Z1023,(R Z5082 u90 90),Z1023,Z1023⟩,⟨(R Z2056 u38 38),Z5851,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R Z2880 u64 64),(R Z6928 u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),(R Z4128 u90 90),(R (R Z7751 u47 47) u94 94),(R (R Z253 u14 14) u38 38)⟩,⟨Z1182,(R (R Z5211 u91 91) u103 103),Z1182,Z1182⟩,⟨(R u106 Z2269 106),Z6146,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z3037 121),(R Z7079 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4301 u90 90),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5391 u90 90),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6402,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3326,(R (R Z7248 u31 31) u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z797 78),Z4611,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1815,Z5559,Z1815,Z1815⟩,⟨Z2714,(R Z6658 u110 110),Z2714,Z2714⟩,⟨Z3568,(R Z7430 u110 110),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3801,(R Z7633 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1065 117),Z5107,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 Z2123 121),Z5970,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2916 57),(R Z6962 u31 31),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z334,Z4168,(R (R Z7783 u31 31) u110 110),Z334⟩,⟨(R u96 Z1222 96),(R Z5261 u103 103),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2313,Z6202,Z2313,Z2313⟩,⟨(R u128 Z3089 128),(R Z7124 u110 110),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4343 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5412 u90 90),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2608,Z6466,Z2608,Z2608⟩,⟨Z3375,(R Z7274 u110 110),Z3375,Z3375⟩⟩,⟨⟨Z869,Z4652,Z869,Z869⟩,⟨(R u68 Z1853 68),Z5578,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2737 117),(R Z6728 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3601,(R Z7454 u31 31),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3859,(R Z7658 u31 31),(R u4 Z158 4)⟩,⟨Z1114,Z5161,Z1114,Z1114⟩,⟨(R (R u106 Z2188 106) u110 110),Z6030,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u121 Z2938 121),(R Z7003 u31 31),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4212 u103 103),Z7835,(R u68 Z372 68)⟩,⟨Z1300,Z5298,Z1300,Z1300⟩,⟨Z2433,Z6274,Z2433,Z2433⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7179 u31 31),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z612 15),Z4401,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u1 Z1663 1),(R Z5475 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,Z6526,Z2663,Z2663⟩,⟨Z3460,(R Z7333 u94 94),Z3460,Z3460⟩⟩,⟨⟨Z938,Z4682,Z938,Z938⟩,⟨(R u117 Z1914 117),(R Z5743 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z6826 u47 47),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,⟨Z3651,(R Z7480 u47 47),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3733,(R (R Z7527 u94 94) u110 110),(R u1 Z17 1)⟩,⟨(R u4 Z990 4),Z5065,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2002 u47 47),Z5832,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2821 53),(R Z6907 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3885,(R Z7720 u47 47),(R u65 Z202 65)⟩,⟨Z1163,Z5189,Z1163,Z1163⟩,⟨Z2240,Z6102,Z2240,Z2240⟩,⟨(R u57 Z3002 57),Z7047,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z440,(R (R Z4272 u90 90) u103 103),Z440,Z440⟩,⟨Z1410,(R Z5337 u90 90),Z1410,Z1410⟩,⟨(R u128 Z2488 128),Z6350,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z7218 u31 31),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4540 u103 103),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1771,(R Z5505 u91 91),Z1771,Z1771⟩,⟨Z2691,(R (R Z6592 u31 31) u47 47),Z2691,Z2691⟩,⟨Z3534,Z7409,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,Z7576,(R u65 Z34 65)⟩,⟨(R u53 Z1033 53),(R Z5087 u90 90),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u102 Z2071 102),Z5857,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2885 u64 64),(R Z6936 u94 94),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z4136,(R (R Z7756 u47 47) u94 94),(R u102 (R u78 Z269 78) 102)⟩,⟨Z1192,(R Z5219 u91 91),Z1192,Z1192⟩,⟨Z2276,Z6162,Z2276,Z2276⟩,⟨Z3061,Z7087,Z3061,Z3061⟩⟩,⟨⟨Z523,(R Z4309 u90 90),Z523,Z523⟩,⟨Z1485,(R Z5397 u90 90),Z1485,Z1485⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6414 u31 31),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3335,(R Z7252 u94 94),Z3335,Z3335⟩⟩,⟨⟨Z811,Z4624,Z811,Z811⟩,⟨(R u4 Z1822 4),Z5563,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2718,(R Z6674 u110 110),Z2718,Z2718⟩,⟨Z3579,(R Z7435 u31 31),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3823,(R (R Z7643 u31 31) u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1076,Z5111,Z1076,Z1076⟩,⟨(R u106 Z2164 106),Z5986,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2921 57),(R Z6972 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4175,(R (R Z7788 u31 31) u47 47),(R u4 Z341 4)⟩,⟨Z1231,Z5281,Z1231,Z1231⟩,⟨(R Z2320 u61 61),(R Z6218 u110 110),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3093,(R Z7131 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u68 Z574 68),(R Z4352 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1594,(R Z5423 u91 91),Z1594,Z1594⟩,⟨Z2623,(R Z6481 u47 47),Z2623,Z2623⟩,⟨Z3382,(R Z7280 u47 47),Z3382,Z3382⟩⟩,⟨⟨Z887,Z4659,Z887,Z887⟩,⟨(R u68 Z1860 68),Z5585,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2741 117),Z6779,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3620,(R (R Z7458 u31 31) u47 47),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3863,(R Z7674 u110 110),(R u68 Z163 68)⟩,⟨(R Z1124 u94 94),Z5166,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2210 u47 47),Z6050,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2943 121),(R Z7007 u31 31),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4230,(R Z7844 u110 110),(R u68 Z379 68)⟩,⟨Z1311,Z5309,Z1311,Z1311⟩,⟨(R Z2450 u79 79),Z6294,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7185 u47 47),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u78 Z632 78),Z4406,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1706,(R Z5482 u91 91),Z1706,Z1706⟩,⟨Z2668,(R Z6541 u94 94),Z2668,Z2668⟩,⟨Z3467,(R Z7344 u31 31),Z3467,Z3467⟩⟩,⟨⟨Z956,Z4695,Z956,Z956⟩,⟨(R u102 Z1957 102),Z5792,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z6843 u94 94),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩,⟨Z3684,(R Z7486 u47 47),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R Z7534 u31 31),(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),Z5070,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2036,Z5839,Z2036,Z2036⟩,⟨(R u117 Z2836 117),Z6912,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z3930 u103 103),(R Z7728 u110 110),(R u65 Z213 65)⟩,⟨Z1173,(R (R Z5197 u90 90) u103 103),Z1173,Z1173⟩,⟨Z2250,Z6118,Z2250,Z2250⟩,⟨(R u57 Z3012 57),Z7070,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4284 u90 90),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R Z1419 u32 32),(R (R Z5367 u90 90) u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2498,(R Z6362 u94 94),Z2498,Z2498⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z7229 u31 31),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z4592,(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨Z1787,(R Z5536 u103 103),Z1787,Z1787⟩,⟨Z2697,Z6610,Z2697,Z2697⟩,⟨Z3540,Z7418,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3789,(R Z7595 u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1041 53),(R Z5094 u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u57 Z2095 57),Z5865,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z2899 128),Z6941,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u15 Z289 15),Z4158,(R Z7761 u94 94),(R u15 Z289 15)⟩,⟨(R Z1207 u32 32),Z5227,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2281 106),Z6178,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3074 u64 64),Z7093,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4316 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1496 u94 94),(R Z5402 u90 90),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2582,(R Z6434 u110 110),Z2582,Z2582⟩,⟨Z3351,(R Z7259 u31 31),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z840 65),Z4632,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1831 4),Z5568,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2725 53),(R (R Z6690 u47 47) u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3586,Z7442,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3829,(R Z7647 u94 94),(R u4 Z147 4)⟩,⟨Z1081,(R Z5141 u103 103),Z1081,Z1081⟩,⟨(R u106 Z2177 106),Z5998,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2928 57),(R Z6983 u31 31),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4180,Z7801,(R u4 Z351 4)⟩,⟨(R u57 Z1248 57),Z5288,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2344 u110 110),Z6234,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u128 Z3097 128),(R Z7135 u94 94),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4366 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1640 96),(R Z5427 u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2645,(R Z6493 u94 94),Z2645,Z2645⟩,⟨Z3412,(R Z7290 u47 47),Z3412,Z3412⟩⟩,⟨⟨Z913,Z4669,Z913,Z913⟩,⟨Z1865,(R Z5729 u103 103),Z1865,Z1865⟩,⟨(R u117 Z2745 117),Z6791,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3637,Z7466,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3873,(R (R Z7682 u47 47) u110 110),(R u68 Z168 68)⟩,⟨(R Z1128 u94 94),Z5172,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2220,(R Z6062 u94 94),Z2220,Z2220⟩,⟨(R u62 (R u57 Z2947 57) 62),Z7020,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4240,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1349,(R (R Z5320 u90 90) u91 91),Z1349,Z1349⟩,⟨Z2454,Z6306,Z2454,Z2454⟩,⟨(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),Z7195,(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z651 u79 79),Z4420,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5488 u91 91),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2672,(R Z6549 u94 94),Z2672,Z2672⟩,⟨Z3475,(R Z7364 u31 31),Z3475,Z3475⟩⟩,⟨⟨(R Z968 u91 91),Z4708,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u102 Z1969 102),Z5801,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R (R Z6853 u31 31) u47 47),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,⟨Z3694,Z7507,Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3722,Z7516,(R u1 Z8 1)⟩,⟨(R u4 Z978 4),Z4720,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5819,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u53 Z2808 53),Z6895,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3878,(R Z7695 u94 94),(R u68 Z173 68)⟩,⟨(R Z1153 u31 31),Z5178,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2225,Z6078,Z2225,Z2225⟩,⟨(R u57 Z2955 57),(R Z7028 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4252,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1394,(R (R Z5329 u90 90) u103 103),Z1394,Z1394⟩,⟨(R (R Z2475 u47 47) u64 64),Z6322,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R u128 Z3245 128),Z7200,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4526 u103 103),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u106 Z1746 106),(R Z5495 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2679,(R (R Z6560 u47 47) u94 94),Z2679,Z2679⟩,⟨Z3495,(R (R Z7392 u47 47) u110 110),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3759,Z7555,(R u65 Z27 65)⟩,⟨(R u68 Z1015 68),(R Z5079 u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2052 u38 38),Z5846,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2859,(R Z6923 u31 31),Z2859,Z2859⟩⟩,⟨⟨Z228,(R Z4125 u90 90),(R (R (R Z7738 u31 31) u47 47) u94 94),Z228⟩,⟨Z1179,(R Z5205 u90 90),Z1179,Z1179⟩,⟨(R Z2266 u42 42),(R Z6134 u31 31),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3027 121),Z7075,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4296 u90 90),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1447,(R Z5386 u90 90),Z1447,Z1447⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6386 u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3321,Z7243,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z767 15),Z4606,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1805,Z5554,Z1805,Z1805⟩,⟨Z2706,(R Z6642 u47 47),Z2706,Z2706⟩,⟨Z3550,(R Z7425 u31 31),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z88,Z3797,Z7618,Z88⟩,⟨(R u117 Z1059 117),(R Z5101 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5958,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u128 Z2905 128),Z6953,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4165,(R (R Z7778 u31 31) u110 110),(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 Z1216 96),Z5232,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2300,(R Z6194 u94 94),Z2300,Z2300⟩,⟨Z3086,(R Z7119 u31 31),Z3086,Z3086⟩⟩,⟨⟨(R u4 Z555 4),(R Z4338 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u62 Z1507 62),(R Z5408 u90 90),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2601,(R Z6454 u94 94),Z2601,Z2601⟩,⟨Z3359,(R Z7269 u47 47),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z854 65),Z4646,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1838 4),Z5574,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2732 53),Z6719,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3595,(R (R Z7449 u94 94) u110 110),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3840,(R Z7655 u31 31),(R u4 Z155 4)⟩,⟨Z1098,(R Z5147 u103 103),Z1098,Z1098⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z6018 u47 47),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u121 Z2934 121),(R (R Z6997 u94 94) u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4192 u90 90),Z7825,(R u68 Z366 68)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5294,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R (R Z2370 u14 14) u38 38) u42 42),Z6262,(R (R (R Z2370 u14 14) u38 38) u42 42),(R (R (R Z2370 u14 14) u38 38) u42 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7161,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4392,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5460 u91 91) u103 103),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2660,Z6514,Z2660,Z2660⟩,⟨Z3420,(R Z7304 u47 47),Z3420,Z3420⟩⟩,⟨⟨Z922,Z4678,Z922,Z922⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z5738 u103 103),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2752 117),(R Z6815 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3645,(R Z7475 u110 110),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,(R (R Z7522 u31 31) u94 94),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R Z5058 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1990,Z5824,Z1990,Z1990⟩,⟨(R u53 Z2818 53),Z6902,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3882,(R Z7703 u31 31),(R u1 Z180 1)⟩,⟨Z1158,Z5183,Z1158,Z1158⟩,⟨Z2237,(R Z6090 u47 47),Z2237,Z2237⟩,⟨Z2999,Z7042,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z430 65),(R Z4259 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1403,(R Z5334 u90 90),Z1403,Z1403⟩,⟨Z2485,(R Z6338 u47 47),Z2485,Z2485⟩,⟨(R u128 Z3295 128),Z7209,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R Z4534 u103 103),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5500 u91 91),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2684,(R Z6578 u31 31),Z2684,Z2684⟩,⟨Z3505,Z7404,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,Z7567,(R u65 Z31 65)⟩,⟨(R u53 Z1027 53),(R Z5083 u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u102 Z2067 102),Z5853,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R Z2881 u64 64),(R Z6929 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R Z4132 u91 91),(R Z7752 u94 94),(R (R Z254 u14 14) u38 38)⟩,⟨Z1183,(R Z5214 u91 91),Z1183,Z1183⟩,⟨(R u106 Z2270 106),Z6150,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z3039 121),Z7080,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z505 15),(R Z4302 u90 90),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R Z1472 u61 61),(R Z5393 u90 90),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6406,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3327,(R Z7249 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4612,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R Z1816 u103 103),Z5560,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2715,(R Z6662 u47 47),Z2715,Z2715⟩,⟨Z3570,(R Z7431 u47 47),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3803,Z7637,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),Z5108,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2125 121),Z5974,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2917 57),Z6965,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4170,(R (R Z7784 u31 31) u47 47),(R u4 Z335 4)⟩,⟨(R u96 Z1223 96),(R Z5263 u103 103),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R Z2316 u47 47) u61 61),Z6206,(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨(R u128 Z3090 128),(R Z7125 u47 47),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4344 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1581 96),(R Z5414 u90 90),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2610,Z6470,Z2610,Z2610⟩,⟨Z3376,(R Z7275 u47 47),Z3376,Z3376⟩⟩,⟨⟨Z875,Z4654,Z875,Z875⟩,⟨(R u68 Z1854 68),Z5580,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2738 117),(R Z6738 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3602,(R Z7455 u31 31),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3860,(R Z7664 u47 47),(R u68 Z160 68)⟩,⟨Z1115,Z5162,Z1115,Z1115⟩,⟨Z2189,Z6034,Z2189,Z2189⟩,⟨(R u121 Z2939 121),(R Z7004 u31 31),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4220,(R (R Z7837 u47 47) u110 110),(R u68 Z373 68)⟩,⟨Z1302,Z5302,Z1302,Z1302⟩,⟨Z2439,(R Z6278 u110 110),Z2439,Z2439⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7180,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z614 15),Z4402,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u65 Z1689 65),(R Z5477 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,(R (R Z6533 u31 31) u94 94),Z2665,Z2665⟩,⟨Z3462,(R Z7334 u31 31),Z3462,Z3462⟩⟩,⟨⟨Z940,Z4684,Z940,Z940⟩,⟨(R u117 Z1917 117),(R Z5744 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2757 53),(R Z6836 u47 47),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3680,Z7481,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R (R Z7528 u47 47) u94 94),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),Z5066,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2003 u47 47),Z5834,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2822 53),(R Z6908 u31 31),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3886,Z7721,(R u65 Z206 65)⟩,⟨Z1166,Z5191,Z1166,Z1166⟩,⟨Z2241,Z6106,Z2241,Z2241⟩,⟨(R u57 Z3003 57),(R Z7050 u47 47),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4280 u90 90),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1415 u32 32),(R Z5339 u90 90),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2489,Z6354,Z2489,Z2489⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7221,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4542 u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1773,(R Z5507 u91 91),Z1773,Z1773⟩,⟨Z2693,(R Z6594 u31 31),Z2693,Z2693⟩,⟨Z3536,Z7411,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3784,Z7586,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1036 53),(R Z5088 u91 91),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u102 Z2072 102),Z5859,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u128 Z2890 128),(R Z6937 u31 31),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u102 Z270 102),(R Z4146 u103 103),(R Z7757 u94 94),(R u102 Z270 102)⟩,⟨Z1195,(R Z5221 u91 91),Z1195,Z1195⟩,⟨Z2278,Z6170,Z2278,Z2278⟩,⟨Z3067,Z7089,Z3067,Z3067⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4310 u90 90),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1487,(R Z5398 u90 90),Z1487,Z1487⟩,⟨Z2560,Z6422,Z2560,Z2560⟩,⟨Z3337,(R (R Z7253 u94 94) u110 110),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z814 1),Z4626,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1825 4),Z5565,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2721 53),(R Z6678 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3582,Z7438,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3826,(R Z7644 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1077,Z5112,Z1077,Z1077⟩,⟨(R u106 Z2166 106),(R Z5989 u94 94),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2922 57),(R Z6973 u31 31),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4176,(R Z7789 u31 31),(R u4 Z345 4)⟩,⟨Z1235,Z5282,Z1235,Z1235⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6222 u47 47),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3094,(R Z7132 u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u68 Z577 68),(R Z4354 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5424 u91 91),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2634,(R Z6482 u47 47),Z2634,Z2634⟩,⟨Z3384,(R Z7283 u110 110),Z3384,Z3384⟩⟩,⟨⟨Z888,Z4660,Z888,Z888⟩,⟨(R u68 Z1862 68),(R Z5725 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2742 117),Z6781,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3632,(R Z7459 u31 31),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3864,(R Z7675 u47 47),(R u68 Z164 68)⟩,⟨Z1125,Z5168,Z1125,Z1125⟩,⟨(R Z2212 u47 47),Z6054,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2944 121),(R Z7013 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z384,Z4232,Z384,Z384⟩,⟨Z1312,Z5311,Z1312,Z1312⟩,⟨(R (R Z2451 u79 79) u103 103),Z6298,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3211,Z7190,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z633 78),Z4408,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1712,(R Z5484 u91 91),Z1712,Z1712⟩,⟨Z2669,(R Z6542 u94 94),Z2669,Z2669⟩,⟨Z3470,(R Z7350 u47 47),Z3470,Z3470⟩⟩,⟨⟨(R Z964 u91 91),Z4696,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u102 Z1962 102),Z5793,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u117 Z2780 117),(R (R Z6845 u47 47) u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3686,Z7499,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,(R (R Z7536 u31 31) u47 47),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),Z5072,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2038,Z5840,Z2038,Z2038⟩,⟨(R u117 Z2843 117),(R Z6913 u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3938,(R Z7730 u47 47),(R u65 Z214 65)⟩,⟨Z1174,(R Z5200 u90 90),Z1174,Z1174⟩,⟨Z2252,Z6122,Z2252,Z2252⟩,⟨(R u57 Z3013 57),Z7071,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4286 u90 90),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1420 u32 32),(R (R Z5369 u90 90) u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u128 Z2499 128),(R Z6366 u31 31),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨(R u128 (R Z3311 u126 126) 128),Z7232,(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z4594,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨Z1788,(R Z5537 u103 103),Z1788,Z1788⟩,⟨Z2699,(R Z6618 u47 47),Z2699,Z2699⟩,⟨Z3543,(R Z7420 u47 47),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3791,(R Z7599 u31 31),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1043 53),(R Z5095 u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u57 Z2100 57),Z5867,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u128 Z2900 128),(R Z6942 u110 110),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u15 Z290 15),Z4161,(R (R (R Z7763 u47 47) u94 94) u110 110),(R u15 Z290 15)⟩,⟨(R Z1208 u32 32),Z5228,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2282 106),Z6182,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3075 u64 64),(R Z7098 u31 31),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z546,(R (R Z4326 u91 91) u103 103),Z546,Z546⟩,⟨(R Z1497 u94 94),(R Z5403 u90 90),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2585,(R Z6438 u47 47),Z2585,Z2585⟩,⟨Z3352,(R Z7260 u31 31),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z843 65),Z4636,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1833 4),Z5569,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2726 53),(R (R Z6692 u47 47) u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3589,(R (R Z7444 u31 31) u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3830,(R (R Z7648 u94 94) u110 110),(R u4 Z151 4)⟩,⟨Z1087,(R Z5142 u103 103),Z1087,Z1087⟩,⟨(R u106 Z2178 106),Z6002,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z6989 u47 47),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u4 Z352 4),Z4186,Z7806,(R u4 Z352 4)⟩,⟨(R u57 Z1250 57),Z5289,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2345 u110 110),Z6238,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3098,(R (R Z7142 u31 31) u47 47),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z586 68),(R Z4368 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5428 u91 91),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2647,(R Z6494 u94 94),Z2647,Z2647⟩,⟨Z3413,Z7295,Z3413,Z3413⟩⟩,⟨⟨(R Z914 u90 90),Z4670,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1871,(R Z5731 u103 103),Z1871,Z1871⟩,⟨(R u117 Z2747 117),(R Z6796 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3639,Z7468,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3874,(R (R Z7688 u31 31) u94 94),(R u68 Z169 68)⟩,⟨Z1129,Z5173,Z1129,Z1129⟩,⟨Z2221,(R Z6066 u31 31),Z2221,Z2221⟩,⟨(R u57 Z2948 57),Z7022,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4244,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1363 u31 31),(R (R Z5321 u90 90) u91 91),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2465,(R Z6309 u94 94),Z2465,Z2465⟩,⟨(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),Z7196,(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4520 u103 103),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z5490 u91 91),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2673,(R (R Z6553 u94 94) u110 110),Z2673,Z2673⟩,⟨Z3488,(R Z7365 u31 31),Z3488,Z3488⟩⟩,⟨⟨(R Z969 u91 91),Z4709,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5807,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u117 Z2786 117),(R Z6875 u47 47),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3696,(R Z7509 u47 47),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3725,(R Z7518 u110 110),(R u1 Z9 1)⟩,⟨(R u4 Z980 4),Z4726,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5820,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u53 Z2809 53),(R Z6897 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3879,(R Z7699 u31 31),(R u68 Z174 68)⟩,⟨(R Z1154 u31 31),Z5179,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2233,Z6082,Z2233,Z2233⟩,⟨(R u121 Z2974 121),(R (R Z7031 u47 47) u110 110),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4256 u90 90) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1396,(R Z5331 u90 90),Z1396,Z1396⟩,⟨(R (R Z2477 u47 47) u64 64),Z6326,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R u128 Z3246 128),Z7204,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4528 u103 103),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5496 u91 91),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2680,(R Z6561 u94 94),Z2680,Z2680⟩,⟨Z3498,Z7400,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3760,(R Z7558 u47 47),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),(R Z5080 u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2053 u38 38),Z5847,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2875,Z6924,Z2875,Z2875⟩⟩,⟨⟨(R Z249 u14 14),(R Z4126 u90 90),(R (R Z7739 u31 31) u94 94),(R Z249 u14 14)⟩,⟨Z1180,(R Z5207 u90 90),Z1180,Z1180⟩,⟨Z2267,Z6138,Z2267,Z2267⟩,⟨(R u121 Z3028 121),Z7076,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z493,(R Z4298 u90 90),Z493,Z493⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5387 u90 90),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6390 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3323,(R Z7245 u47 47),Z3323,Z3323⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4608,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1813 u103 103),Z5555,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2707,Z6646,Z2707,Z2707⟩,⟨Z3551,Z7428,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3799,(R Z7620 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5104 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5962,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2908,(R Z6955 u110 110),Z2908,Z2908⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4166,(R (R Z7779 u31 31) u47 47),(R (R Z332 u79 79) u103 103)⟩,⟨(R u96 Z1217 96),Z5234,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2302,(R Z6196 u94 94),Z2302,Z2302⟩,⟨Z3087,Z7122,Z3087,Z3087⟩⟩,⟨⟨(R u4 Z557 4),(R Z4340 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u62 Z1509 62),(R Z5409 u90 90),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2602,(R Z6456 u94 94),Z2602,Z2602⟩,⟨Z3372,Z7272,Z3372,Z3372⟩⟩,⟨⟨Z859,Z4648,Z859,Z859⟩,⟨(R u68 Z1848 68),Z5576,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2735 53),(R Z6721 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3596,(R (R Z7450 u47 47) u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3854,(R (R Z7656 u31 31) u110 110),(R u4 Z156 4)⟩,⟨Z1099,Z5158,Z1099,Z1099⟩,⟨(R u106 Z2186 106),(R Z6020 u47 47),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2936 121),(R (R Z6998 u47 47) u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4196 u91 91),(R (R Z7827 u47 47) u110 110),(R u68 Z367 68)⟩,⟨Z1289,Z5295,Z1289,Z1289⟩,⟨Z2428,Z6266,Z2428,Z2428⟩,⟨(R u62 Z3175 62),Z7176,(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨Z595,Z4396,Z595,Z595⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5461 u91 91) u103 103),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2661,(R Z6518 u110 110),Z2661,Z2661⟩,⟨Z3422,(R Z7323 u31 31),Z3422,Z3422⟩⟩,⟨⟨Z928,Z4679,Z928,Z928⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z5740 u103 103),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2753,(R Z6819 u94 94),Z2753,Z2753⟩,⟨Z3647,(R Z7476 u47 47),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3730,(R Z7525 u94 94),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),Z5059,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1998 u47 47),Z5825,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2819 53),Z6904,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3883,(R Z7715 u47 47),(R u1 Z182 1)⟩,⟨Z1160,Z5186,Z1160,Z1160⟩,⟨Z2238,(R Z6092 u47 47),Z2238,Z2238⟩,⟨(R u57 Z3000 57),(R Z7043 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4260 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1404,(R Z5335 u90 90),Z1404,Z1404⟩,⟨(R u128 Z2486 128),(R Z6340 u47 47),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨(R u128 Z3296 128),(R Z7212 u47 47),(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R Z4536 u103 103),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨Z1765,(R Z5502 u91 91),Z1765,Z1765⟩,⟨Z2689,(R Z6582 u31 31),Z2689,Z2689⟩,⟨Z3506,Z7405,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,(R Z7568 u94 94),(R u65 Z32 65)⟩,⟨(R u53 Z1030 53),(R Z5084 u90 90),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u102 Z2068 102),Z5854,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R Z2883 u64 64),Z6933,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z4133,(R Z7754 u94 94),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1186,(R Z5215 u91 91),Z1186,Z1186⟩,⟨(R u106 Z2271 106),(R Z6154 u110 110),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3050 u91 91),(R Z7085 u94 94),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4303 u90 90),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5394 u90 90),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6409 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3331,(R Z7250 u94 94),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z799 78),Z4618,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1817 u103 103),Z5561,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2716,(R Z6664 u47 47),Z2716,Z2716⟩,⟨Z3574,Z7432,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3806,(R Z7640 u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),Z5109,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2126 121),Z5978,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2918 57),(R Z6967 u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4172,(R Z7785 u31 31),(R u4 Z339 4)⟩,⟨(R u96 Z1226 96),(R Z5265 u103 103),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R Z2318 u47 47) u61 61),Z6210,(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨(R u128 Z3091 128),Z7126,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4346 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1583 96),(R Z5416 u90 90),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2611,Z6474,Z2611,Z2611⟩,⟨Z3378,Z7278,Z3378,Z3378⟩⟩,⟨⟨Z882,Z4656,Z882,Z882⟩,⟨(R u68 Z1857 68),Z5581,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2739 117),(R Z6754 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3603,(R Z7456 u31 31),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3861,(R Z7670 u47 47),(R u68 Z161 68)⟩,⟨Z1118,Z5164,Z1118,Z1118⟩,⟨Z2198,Z6042,Z2198,Z2198⟩,⟨(R u121 Z2941 121),(R (R Z7005 u31 31) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4224,(R Z7838 u110 110),(R u68 Z377 68)⟩,⟨Z1305,Z5306,Z1305,Z1305⟩,⟨(R Z2448 u103 103),(R Z6284 u47 47),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7181,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z615 15),Z4403,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u65 Z1698 65),(R Z5478 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,(R (R Z6534 u31 31) u94 94),Z2666,Z2666⟩,⟨Z3463,Z7337,Z3463,Z3463⟩⟩,⟨⟨Z941,Z4690,Z941,Z941⟩,⟨(R u102 Z1951 102),(R Z5747 u103 103),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R (R Z6839 u31 31) u94 94),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,⟨Z3682,(R (R Z7483 u47 47) u110 110),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R Z7529 u94 94),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),Z5067,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2030,Z5836,Z2030,Z2030⟩,⟨(R u117 Z2833 117),Z6910,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3902,(R Z7724 u47 47),(R u65 Z207 65)⟩,⟨Z1169,(R (R Z5193 u90 90) u91 91),Z1169,Z1169⟩,⟨Z2242,Z6110,Z2242,Z2242⟩,⟨(R u57 Z3010 57),(R Z7065 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4282 u90 90),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1417 u32 32),(R (R Z5365 u90 90) u103 103),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u128 Z2490 128),Z6358,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨(R u128 (R u96 Z3308 96) 128),(R Z7224 u47 47),(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4544 u103 103),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1776,(R Z5534 u103 103),Z1776,Z1776⟩,⟨Z2694,Z6602,Z2694,Z2694⟩,⟨Z3538,Z7416,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3786,(R (R Z7588 u31 31) u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5091 u91 91) u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2081 u103 103),Z5861,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u128 Z2893 128),Z6939,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),(R Z4148 u103 103),(R (R Z7759 u94 94) u110 110),(R u102 (R u78 Z274 78) 102)⟩,⟨Z1198,(R Z5224 u103 103),Z1198,Z1198⟩,⟨(R u106 Z2279 106),Z6173,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3072,(R Z7091 u110 110),Z3072,Z3072⟩⟩,⟨⟨(R Z543 u91 91),(R Z4311 u90 90),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1490,(R Z5399 u90 90),Z1490,Z1490⟩,⟨Z2576,Z6426,Z2576,Z2576⟩,⟨Z3339,(R (R Z7254 u47 47) u94 94),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z817 1),Z4628,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1827 4),Z5566,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2722 53),(R Z6680 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3583,Z7439,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3827,(R Z7645 u94 94),(R u4 Z144 4)⟩,⟨Z1078,Z5114,Z1078,Z1078⟩,⟨(R u106 Z2171 106),(R Z5990 u94 94),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2926 57),Z6976,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4177,(R (R (R Z7791 u31 31) u47 47) u110 110),(R u4 Z346 4)⟩,⟨(R u57 Z1239 57),Z5285,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2336,(R Z6224 u47 47),Z2336,Z2336⟩,⟨(R u128 Z3095 128),(R (R Z7133 u94 94) u110 110),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4356 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1638 96),(R Z5425 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2635,(R Z6484 u47 47),Z2635,Z2635⟩,⟨Z3385,(R Z7284 u47 47),Z3385,Z3385⟩⟩,⟨⟨Z897,Z4662,Z897,Z897⟩,⟨(R u68 Z1863 68),(R Z5726 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2743 117),(R Z6784 u31 31),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3633,Z7462,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3866,(R Z7678 u110 110),(R u68 Z165 68)⟩,⟨(R Z1126 u94 94),Z5169,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2215 u47 47),Z6058,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2945 121),Z7014,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z387,Z4236,Z387,Z387⟩,⟨Z1313,(R (R Z5313 u90 90) u91 91),Z1313,Z1313⟩,⟨(R (R Z2452 u79 79) u103 103),Z6301,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7191,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z634 78),Z4412,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5485 u91 91),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2670,(R Z6545 u94 94),Z2670,Z2670⟩,⟨Z3471,(R (R Z7353 u31 31) u94 94),Z3471,Z3471⟩⟩,⟨⟨Z966,Z4700,Z966,Z966⟩,⟨(R u102 Z1963 102),Z5798,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u117 (R u102 Z2782 102) 117),(R Z6846 u94 94),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩,⟨Z3688,Z7501,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3746,(R Z7537 u31 31),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),(R (R Z5073 u90 90) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2039,Z5842,Z2039,Z2039⟩,⟨(R u117 Z2845 117),(R Z6914 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3942,(R (R Z7735 u31 31) u94 94),(R u65 Z218 65)⟩,⟨Z1176,(R Z5201 u90 90),Z1176,Z1176⟩,⟨Z2259,Z6126,Z2259,Z2259⟩,⟨(R u57 Z3014 57),(R Z7072 u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4288 u90 90),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u96 Z1438 96),(R (R Z5370 u90 90) u103 103),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u128 Z2500 128),Z6374,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3317,(R Z7235 u47 47),Z3317,Z3317⟩⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),Z4596,(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨Z1789,(R Z5538 u103 103),Z1789,Z1789⟩,⟨Z2703,Z6630,Z2703,Z2703⟩,⟨Z3546,Z7421,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3793,(R (R Z7601 u31 31) u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5096 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u57 Z2102 57),Z5870,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u128 Z2902 128),(R Z6943 u47 47),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u15 Z301 15),Z4162,(R (R Z7764 u94 94) u110 110),(R u15 Z301 15)⟩,⟨(R u96 Z1210 96),Z5229,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u106 Z2284 106),Z6186,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u128 Z3083 128),(R Z7108 u94 94),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4328 u91 91) u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1498 u94 94),(R Z5404 u90 90),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2598,Z6442,Z2598,Z2598⟩,⟨Z3353,(R (R Z7261 u31 31) u110 110),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z845 65),Z4638,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1834 4),Z5571,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2728 53),(R Z6694 u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3591,(R Z7446 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3835,(R (R Z7649 u47 47) u94 94),(R u4 Z152 4)⟩,⟨Z1088,(R Z5143 u103 103),Z1088,Z1088⟩,⟨(R u106 Z2182 106),Z6006,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2930 121),Z6990,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4188,(R (R Z7812 u47 47) u110 110),(R u4 Z353 4)⟩,⟨(R u57 Z1251 57),Z5291,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2346 u110 110),Z6246,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3102,(R Z7143 u31 31),Z3102,Z3102⟩⟩,⟨⟨(R u68 Z587 68),(R Z4380 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5430 u91 91),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2648,(R Z6498 u31 31),Z2648,Z2648⟩,⟨Z3415,(R Z7298 u31 31),Z3415,Z3415⟩⟩,⟨⟨(R Z915 u90 90),Z4671,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u53 Z1885 53),(R Z5734 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2748 117),Z6800,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3641,(R Z7470 u110 110),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3875,(R Z7691 u94 94),(R u68 Z170 68)⟩,⟨Z1132,Z5174,Z1132,Z1132⟩,⟨Z2222,(R Z6068 u31 31),Z2222,Z2222⟩,⟨(R u57 Z2950 57),(R Z7023 u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4249,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1364 u31 31),(R (R Z5323 u90 90) u91 91),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2467,(R Z6310 u94 94),Z2467,Z2467⟩,⟨(R (R (R Z3237 u31 31) u47 47) u61 61),Z7197,(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R (R Z3237 u31 31) u47 47) u61 61)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4522 u103 103),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u106 Z1740 106),(R Z5491 u91 91),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2674,(R (R Z6554 u94 94) u110 110),Z2674,Z2674⟩,⟨Z3489,(R (R Z7367 u31 31) u47 47),Z3489,Z3489⟩⟩,⟨⟨Z970,Z4710,Z970,Z970⟩,⟨(R (R u102 Z1972 102) u110 110),Z5811,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u117 (R u102 Z2789 102) 117),Z6886,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩,⟨Z3718,Z7510,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3726,(R Z7519 u47 47),(R u1 Z10 1)⟩,⟨(R u4 Z982 4),Z4728,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1981,Z5822,Z1981,Z1981⟩,⟨(R u53 Z2810 53),(R Z6898 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z175,Z3880,(R (R Z7701 u31 31) u110 110),Z175⟩,⟨(R Z1155 u31 31),Z5180,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2234,(R Z6086 u110 110),Z2234,Z2234⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7034 u47 47),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4257 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1397,(R Z5332 u90 90),Z1397,Z1397⟩,⟨(R (R Z2478 u47 47) u64 64),Z6330,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨(R u128 Z3247 128),(R Z7205 u94 94),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R Z4530 u103 103),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R u102 Z1750 102),(R Z5498 u91 91),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2681,(R Z6562 u94 94),Z2681,Z2681⟩,⟨Z3500,(R Z7401 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,(R (R Z7561 u47 47) u110 110),(R u65 Z29 65)⟩,⟨Z1018,(R Z5081 u90 90),Z1018,Z1018⟩,⟨Z2055,Z5849,Z2055,Z2055⟩,⟨Z2878,Z6925,Z2878,Z2878⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R Z4127 u90 90),(R Z7748 u94 94),(R (R Z250 u14 14) u38 38)⟩,⟨Z1181,(R Z5208 u91 91),Z1181,Z1181⟩,⟨(R Z2268 u42 42),Z6142,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z3036 121),Z7077,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z499 15),(R Z4300 u90 90),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5390 u90 90),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6394,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3325,Z7246,Z3325,Z3325⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4609,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R Z1814 u103 103),Z5556,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2713,Z6654,Z2713,Z2713⟩,⟨Z3566,Z7429,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3800,(R (R Z7627 u47 47) u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),Z5106,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2121 121),Z5966,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2914 57),(R Z6956 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4167,(R Z7782 u31 31),(R (R Z333 u79 79) u103 103)⟩,⟨(R u96 Z1219 96),(R Z5260 u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2304,(R Z6198 u31 31),Z2304,Z2304⟩,⟨Z3088,Z7123,Z3088,Z3088⟩⟩,⟨⟨(R u4 Z560 4),(R Z4342 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u62 Z1518 62),(R Z5411 u90 90),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2607,(R Z6458 u31 31),Z2607,Z2607⟩,⟨Z3373,Z7273,Z3373,Z3373⟩⟩,⟨⟨Z864,Z4650,Z864,Z864⟩,⟨(R u68 Z1851 68),Z5577,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6722 u31 31),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3599,(R Z7451 u94 94),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3858,(R (R Z7657 u31 31) u47 47),(R u4 Z157 4)⟩,⟨Z1101,Z5159,Z1101,Z1101⟩,⟨(R (R u106 Z2187 106) u110 110),Z6022,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u121 Z2937 121),(R Z6999 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4210 u103 103),(R Z7834 u47 47),(R u68 Z371 68)⟩,⟨Z1299,Z5297,Z1299,Z1299⟩,⟨Z2430,Z6270,Z2430,Z2430⟩,⟨(R u62 Z3178 62),(R Z7178 u94 94),(R u62 Z3178 62),(R u62 Z3178 62)⟩⟩,⟨⟨Z599,Z4400,Z599,Z599⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5474 u91 91),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2662,(R Z6524 u47 47),Z2662,Z2662⟩,⟨Z3427,(R Z7329 u47 47),Z3427,Z3427⟩⟩,⟨⟨Z935,Z4680,Z935,Z935⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z5742 u103 103),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u53 Z2754 53),Z6824,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3649,Z7477,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3732,(R Z7526 u94 94),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),Z5064,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2001 u47 47),Z5829,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2820 53),Z6905,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3884,Z7716,(R u1 Z186 1)⟩,⟨Z1161,Z5187,Z1161,Z1161⟩,⟨Z2239,Z6094,Z2239,Z2239⟩,⟨(R u57 Z3001 57),(R Z7044 u31 31),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z436,(R (R Z4270 u90 90) u103 103),Z436,Z436⟩,⟨Z1409,(R Z5336 u90 90),Z1409,Z1409⟩,⟨Z2487,Z6342,Z2487,Z2487⟩,⟨(R u128 (R u96 Z3297 96) 128),(R Z7217 u94 94),(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4538 u103 103),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1770,(R Z5503 u91 91),Z1770,Z1770⟩,⟨Z2690,(R (R Z6589 u31 31) u47 47),Z2690,Z2690⟩,⟨Z3531,(R Z7408 u47 47),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,(R Z7575 u47 47),(R u65 Z33 65)⟩,⟨(R u53 Z1032 53),(R Z5085 u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u102 Z2070 102),Z5856,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z2884 u64 64),Z6934,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u102 Z264 102),Z4135,(R (R Z7755 u94 94) u110 110),(R u102 Z264 102)⟩,⟨Z1189,(R Z5216 u91 91),Z1189,Z1189⟩,⟨(R u106 Z2272 106),(R Z6158 u47 47),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3052,(R Z7086 u31 31),Z3052,Z3052⟩⟩,⟨⟨Z517,(R Z4304 u90 90),Z517,Z517⟩,⟨Z1484,(R Z5396 u90 90),Z1484,Z1484⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6410 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3333,(R Z7251 u94 94),Z3333,Z3333⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4620,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1818,Z5562,Z1818,Z1818⟩,⟨Z2717,Z6666,Z2717,Z2717⟩,⟨Z3575,(R Z7434 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3809,Z7641,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1070,Z5110,Z1070,Z1070⟩,⟨(R u121 Z2128 121),Z5982,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2920 57),(R Z6968 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4174,(R (R Z7787 u31 31) u110 110),(R u4 Z340 4)⟩,⟨(R u96 Z1228 96),(R Z5267 u103 103),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2319 u47 47) u61 61),Z6214,(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨Z3092,(R (R Z7128 u31 31) u94 94),Z3092,Z3092⟩⟩,⟨⟨(R u4 Z566 4),(R Z4348 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1588 96),(R (R Z5420 u91 91) u103 103),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2613,(R Z6478 u110 110),Z2613,Z2613⟩,⟨Z3380,(R Z7279 u110 110),Z3380,Z3380⟩⟩,⟨⟨Z885,Z4658,Z885,Z885⟩,⟨(R u68 Z1859 68),Z5583,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2740 117),(R Z6761 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3613,(R (R Z7457 u31 31) u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3862,Z7673,(R u68 Z162 68)⟩,⟨(R Z1123 u94 94),Z5165,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2204,Z6046,Z2204,Z2204⟩,⟨(R u121 Z2942 121),(R (R Z7006 u31 31) u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4228,(R (R Z7843 u47 47) u110 110),(R u68 Z378 68)⟩,⟨Z1310,Z5307,Z1310,Z1310⟩,⟨(R (R Z2449 u79 79) u103 103),Z6286,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7184 u110 110),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4404,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u65 Z1700 65),(R Z5481 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,(R Z6537 u94 94),Z2667,Z2667⟩,⟨Z3465,(R Z7340 u47 47),Z3465,Z3465⟩⟩,⟨⟨Z950,Z4692,Z950,Z950⟩,⟨(R u102 Z1954 102),(R Z5749 u103 103),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u53 Z2760 53),(R Z6842 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3683,(R Z7484 u110 110),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R Z7533 u31 31),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),Z5069,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2035,Z5838,Z2035,Z2035⟩,⟨(R u117 Z2834 117),Z6911,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z3910 u90 90),(R (R Z7727 u47 47) u110 110),(R u65 Z212 65)⟩,⟨Z1172,(R Z5194 u90 90),Z1172,Z1172⟩,⟨Z2248,Z6114,Z2248,Z2248⟩,⟨(R u57 Z3011 57),Z7068,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4283 u90 90),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1418,(R (R Z5366 u90 90) u103 103),Z1418,Z1418⟩,⟨(R u128 Z2497 128),(R Z6361 u94 94),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨(R u128 (R u96 Z3309 96) 128),(R Z7228 u94 94),(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R Z4552 u103 103),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨Z1782,(R Z5535 u103 103),Z1782,Z1782⟩,⟨Z2695,Z6606,Z2695,Z2695⟩,⟨Z3539,Z7417,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3787,(R (R Z7594 u47 47) u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1039 53),(R Z5093 u91 91),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2083,Z5863,Z2083,Z2083⟩,⟨(R u128 Z2894 128),Z6940,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z281,Z4156,(R (R Z7760 u47 47) u94 94),Z281⟩,⟨(R Z1203 u32 32),Z5226,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2280 106),Z6174,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3073 u64 64),(R Z7092 u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4312 u90 90),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1495 u94 94),(R Z5400 u90 90),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2581,Z6430,Z2581,Z2581⟩,⟨Z3341,(R Z7255 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z825 1),Z4630,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u4 Z1828 4),Z5567,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2724 53),Z6682,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3585,(R Z7441 u47 47),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3828,(R Z7646 u94 94),(R u4 Z146 4)⟩,⟨Z1079,(R Z5140 u103 103),Z1079,Z1079⟩,⟨(R u106 Z2176 106),(R Z5994 u31 31),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2927 57),(R Z6979 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4179,(R (R Z7794 u31 31) u47 47),(R u4 Z347 4)⟩,⟨(R u57 Z1242 57),Z5287,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2342 u110 110),Z6226,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u128 Z3096 128),(R (R Z7134 u47 47) u94 94),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4360 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5426 u91 91),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2639,Z6486,Z2639,Z2639⟩,⟨Z3388,(R (R Z7287 u47 47) u110 110),Z3388,Z3388⟩⟩,⟨⟨(R Z911 u90 90),Z4664,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u68 Z1864 68),(R Z5727 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2744 117),(R Z6790 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3635,(R Z7465 u47 47),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3868,(R Z7679 u47 47),(R u68 Z167 68)⟩,⟨(R Z1127 u94 94),Z5171,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2216,(R Z6061 u94 94),Z2216,Z2216⟩,⟨Z2946,(R Z7019 u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z389 1),Z4238,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1343,(R (R (R Z5316 u90 90) u91 91) u103 103),Z1343,Z1343⟩,⟨(R (R Z2453 u79 79) u103 103),Z6302,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z7193 u31 31),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4419,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1736 u42 42),(R Z5487 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2671,(R Z6546 u94 94),Z2671,Z2671⟩,⟨Z3472,(R (R Z7359 u47 47) u94 94),Z3472,Z3472⟩⟩,⟨⟨(R Z967 u91 91),Z4706,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u102 Z1966 102),Z5799,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u117 Z2783 117),(R Z6851 u31 31),(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3691,(R Z7502 u94 94),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,Z7540,(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),(R Z5074 u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2040,Z5843,Z2040,Z2040⟩,⟨(R u117 Z2847 117),Z6915,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3958,(R (R Z7736 u31 31) u94 94),(R u65 Z219 65)⟩,⟨Z1177,(R Z5202 u90 90),Z1177,Z1177⟩,⟨(R Z2264 u42 42),(R Z6129 u94 94),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3015 57),(R Z7073 u31 31),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4290 u90 90),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u96 Z1439 96),(R (R Z5372 u90 90) u103 103),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2502 u110 110),Z6378,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3318,(R Z7238 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z758,Z4600,Z758,Z758⟩,⟨Z1790,(R Z5539 u103 103),Z1790,Z1790⟩,⟨Z2704,Z6634,Z2704,Z2704⟩,⟨Z3547,Z7423,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3794,(R (R Z7602 u31 31) u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5098 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5914 u94 94),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u128 Z2903 128),Z6944,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z304,Z4163,(R Z7770 u31 31),Z304⟩,⟨Z1212,Z5230,Z1212,Z1212⟩,⟨Z2293,Z6190,Z2293,Z2293⟩,⟨(R u128 Z3084 128),Z7112,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4334 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1499,(R Z5405 u90 90),Z1499,Z1499⟩,⟨Z2599,Z6450,Z2599,Z2599⟩,⟨Z3355,(R (R Z7262 u31 31) u47 47),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z849 65),Z4639,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1836 4),Z5572,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2729 53),(R Z6702 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3593,(R Z7447 u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3837,(R Z7650 u94 94),(R u4 Z153 4)⟩,⟨Z1090,(R Z5144 u103 103),Z1090,Z1090⟩,⟨(R (R u106 Z2183 106) u110 110),Z6010,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 Z2932 121),(R (R Z6992 u31 31) u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4189 u90 90),Z7821,(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),Z5292,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2347,(R Z6253 u94 94),Z2347,Z2347⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7155 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4385,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1649 96),(R (R Z5457 u91 91) u103 103),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2649,Z6506,Z2649,Z2649⟩,⟨Z3417,Z7300,Z3417,Z3417⟩⟩,⟨⟨(R Z916 u90 90),Z4672,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u53 Z1888 53),(R Z5735 u103 103),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2749 117),Z6801,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3642,(R Z7471 u47 47),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3876,(R (R Z7693 u94 94) u110 110),(R u68 Z171 68)⟩,⟨Z1135,Z5175,Z1135,Z1135⟩,⟨Z2223,Z6070,Z2223,Z2223⟩,⟨(R u62 (R u57 Z2951 57) 62),(R Z7024 u47 47),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4250,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1366 u31 31),(R (R Z5324 u90 90) u91 91),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2469,(R Z6314 u31 31),Z2469,Z2469⟩,⟨(R u128 Z3243 128),(R Z7198 u110 110),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4524 u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5493 u91 91),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2677,(R (R Z6557 u47 47) u94 94),Z2677,Z2677⟩,⟨Z3491,(R Z7368 u31 31),Z3491,Z3491⟩⟩,⟨⟨(R u4 Z973 4),Z4711,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u102 Z1973 102),Z5813,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2806,(R Z6892 u31 31),Z2806,Z2806⟩,⟨Z3719,(R Z7512 u94 94),Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33708 ok33708)
