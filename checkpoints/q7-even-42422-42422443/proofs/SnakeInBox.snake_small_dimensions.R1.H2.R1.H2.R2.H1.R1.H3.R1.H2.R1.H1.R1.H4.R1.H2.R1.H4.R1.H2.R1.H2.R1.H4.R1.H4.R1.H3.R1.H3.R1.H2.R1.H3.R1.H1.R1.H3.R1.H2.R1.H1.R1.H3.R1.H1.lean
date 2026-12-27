import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s33661 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375445) (lf 10335223834) (lf 90117)) (node (lf 127005875298467) (lf 1035945571099918422) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698504387) (lf 1135007169977679926) (lf 14698504387) (lf 14698504387)) (node (lf 893003) (lf 1022435873809694758) (lf 893003) (lf 893003))) (node (node (lf 1646725) (lf 3539325) (lf 7674638258362913259556) (lf 1646725)) (node (lf 105015105904783) (lf 819754091852234796) (lf 105015105904783) (lf 105015105904783)) (node (lf 51132995625029) (lf 16643981396) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507057660081) (lf 15235481688) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013707411) (lf 1035923578652311559) (lf 114361021104176) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 1135039055815114796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52233044189211) (lf 8486529214475047567450) (lf 52233044189211) (lf 52233044189211)) (node (lf 136905708437720) (lf 6493929531958414721038) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 120956615032972) (lf 1080976069681348684) (lf 8560262135479863541828) (lf 120956615032972)) (node (lf 5033730115) (lf 8855256909476329340980) (lf 5033730115) (lf 5033730115)) (node (lf 13134568226422340206628) (lf 16845537300) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3277089) (lf 96766955749396) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335431) (lf 3490139) (lf 999889283538255904) (lf 1335431)) (node (lf 7046832169) (lf 125359358771205) (lf 7046832169) (lf 7046832169)) (node (lf 121510062301381) (lf 8855473083357955145782) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958091) (lf 124807320944696) (lf 1958091) (lf 1958091))) (node (node (lf 10403045515) (lf 95666437472300) (lf 8117423166527531106340) (lf 10403045515)) (node (lf 11215841098488869093392) (lf 1026920777309929516) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232641470535) (lf 16107962480) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056437) (lf 7231790286609372577804) (lf 2056437) (lf 2056437))) (node (node (lf 10256632912558071889926) (lf 1035926877187244037) (lf 13153894456) (lf 10256632912558071889926)) (node (lf 66524279119897) (lf 8855256906177794457646) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224362949183415074970) (lf 9298276031209849946212) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1139548161054572732) (lf 7305658328797149446158) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 122056126677134) (lf 1835013) (lf 8191345279398627213400) (lf 122056126677134)) (node (lf 97926681115943860034904068) (lf 131953475846196) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214782563297027211302) (lf 124804904779802) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522861) (lf 8117459186528457113620) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1351813) (lf 3228009) (lf 114354578456608) (lf 1351813)) (node (lf 95668988559498) (lf 1080989263955099748) (lf 95668988559498) (lf 95668988559498)) (node (lf 1513271052884082760) (lf 1080976068271833164) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 8389501005) (lf 1022435875286089788) (lf 8389501005) (lf 8389501005))) (node (node (lf 9961448974183116652550) (lf 15033491500) (lf 8560081975002093977638) (lf 9961448974183116652550)) (node (lf 12282388643) (lf 16643981356) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415255) (lf 1080983764853276756) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712114357) (lf 8191093036038052151308) (lf 16712114357) (lf 16712114357))) (node (node (lf 2214797333) (lf 981884780365135877) (lf 8191237177614407335996) (lf 2214797333)) (node (lf 1414164371881738266) (lf 125356003328046) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 16980353229) (lf 1022431474018287628) (lf 16980353229) (lf 16980353229)) (node (lf 3383707) (lf 8117459183229922230286) (lf 3383707) (lf 3383707))) (node (node (lf 11476967587) (lf 16912523388) (lf 11476967587) (lf 11476967587)) (node (lf 1035937878814244998) (lf 1026943872423198772) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66528037642341) (lf 124808529051680) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227961) (lf 6936714444521079078934) (lf 3227961) (lf 3227961)))) (node (node (node (lf 204805) (lf 3506547) (lf 13153894432) (lf 204805)) (node (lf 26941189316623) (lf 1135039056419192944) (lf 26941189316623) (lf 26941189316623)) (node (lf 1080987069898653840) (lf 8486529206778466173004) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 909359) (lf 1022431477910601798) (lf 909359) (lf 909359))) (node (node (lf 9731956877) (lf 819750798753185838) (lf 8191345251910836518950) (lf 9731956877)) (node (lf 103915996995733) (lf 1026940568519524396) (lf 103915996995733) (lf 103915996995733)) (node (lf 12691900403601495359512) (lf 1135043453861691476) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712130775) (lf 8560172032700990390284) (lf 16712130775) (lf 16712130775))) (node (node (lf 1794203) (lf 13691314252) (lf 114361960628286) (lf 1794203)) (node (lf 516151) (lf 9298140893534214635566) (lf 516151) (lf 516151)) (node (lf 123709958095064) (lf 15234875406) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195157) (lf 81367618813972) (lf 3195157) (lf 3195157))) (node (node (lf 1026913085091496068) (lf 131948912214021) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14027399367) (lf 1008918478931460150) (lf 14027399367) (lf 14027399367)) (node (lf 132506789404841) (lf 1022425978070679588) (lf 132506789404841) (lf 132506789404841)) (node (lf 3342661) (lf 108861718052886) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155655) (lf 3490133) (lf 108861986488346) (lf 155655)) (node (lf 8486322021408760414342) (lf 123159933132890) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132727140421) (lf 8855401025763917086774) (lf 51132727140421) (lf 51132727140421)) (node (lf 909355) (lf 1044959919260631078) (lf 909355) (lf 909355))) (node (node (lf 1384601) (lf 3441023) (lf 846766893926121508) (lf 1384601)) (node (lf 7010555477762724118670) (lf 963869282075574316) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933972254741) (lf 125358687682646) (lf 48933972254741) (lf 48933972254741)) (node (lf 8892402629997261095088) (lf 16846127196) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14161207443) (lf 1135002771930857477) (lf 122057602613296) (lf 14161207443)) (node (lf 135801968320663) (lf 810743596075876398) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909840411) (lf 9298194960918998990938) (lf 52232909840411) (lf 52232909840411)) (node (lf 2072827) (lf 8117261024846317568014) (lf 2072827) (lf 2072827))) (node (node (lf 120958896734348) (lf 1135019265209892940) (lf 127556503011396) (lf 120958896734348)) (node (lf 14161584323) (lf 8043699249423435006004) (lf 14161584323) (lf 14161584323)) (node (lf 134705812644005) (lf 1022408384944848918) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195173) (lf 990873288056438804) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597579) (lf 3514795) (lf 855775192826560544) (lf 1597579)) (node (lf 15637749927) (lf 126458870415365) (lf 15637749927) (lf 15637749927)) (node (lf 130306155323533) (lf 9298276005921082507318) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056395) (lf 124808529051704) (lf 2056395) (lf 2056395))) (node (node (lf 13624369291) (lf 112159112134700) (lf 7674737337554715590692) (lf 13624369291)) (node (lf 11879702673) (lf 13690830892) (lf 11879702673) (lf 11879702673)) (node (lf 103367511432038939215151174) (lf 138553766936676) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056439) (lf 6493929530858903093260) (lf 2056439) (lf 2056439))) (node (node (lf 10268893331) (lf 1116991672560844852) (lf 990906273405468728) (lf 10268893331)) (node (lf 94300641405253634983526424) (lf 918829987132964910) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 68725718605909) (lf 1022395190134030348) (lf 68725718605909) (lf 68725718605909)) (node (lf 210014640652382) (lf 7231916388498450808846) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 999903581216882830) (lf 15301640197) (lf 122060555403356) (lf 999903581216882830)) (node (lf 8412634141899923931268) (lf 123157382594612) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805189808295) (lf 1022431474957811738) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260721) (lf 8191345242015231868948) (lf 3260721) (lf 3260721)))) (node (node (node (lf 188423) (lf 3457387) (lf 127550328602656) (lf 188423)) (node (lf 33538393350181) (lf 1117018060974129252) (lf 33538393350181) (lf 33538393350181)) (node (lf 1513271052884049936) (lf 8855401037858544992332) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16980517101) (lf 15235252284) (lf 16980517101) (lf 16980517101))) (node (node (lf 783705509597364358) (lf 125353386082348) (lf 1044926379994841126) (lf 783705509597364358)) (node (lf 31339638579237) (lf 15033073708) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061571270) (lf 126458870415444) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 7674638245168773726220) (lf 2023543) (lf 2023543))) (node (node (lf 5972959257) (lf 123157516566533) (lf 108864268189756) (lf 5972959257)) (node (lf 1548349) (lf 981880382318870574) (lf 1548349) (lf 1548349)) (node (lf 192420910940246) (lf 1044959917515800588) (lf 192420910940246) (lf 192420910940246)) (node (lf 3260681) (lf 8191345238716696985614) (lf 3260681) (lf 3260681))) (node (node (lf 8338730055520019054755) (lf 117656804573268) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 8486529193584326639668) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 124809468690464) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391803) (lf 91269531746326) (lf 3391803) (lf 3391803)))) (node (node (node (lf 335889) (lf 3408249) (lf 1044949469739221024) (lf 335889)) (node (lf 91277957943850287122169870) (lf 1135043454599921784) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839167571) (lf 8855473095452583051340) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 1044959921408114758) (lf 1974385) (lf 1974385))) (node (node (lf 14026940557) (lf 11678048302) (lf 936845484885475376) (lf 14026940557)) (node (lf 846776247694688404) (lf 1135026961187029036) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 123709622509721) (lf 9150566962934502342742) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577650871) (lf 114358605185036) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111115) (lf 963882479503720524) (lf 8191345265104976052286) (lf 14698111115)) (node (lf 1564855) (lf 8486529190285791756334) (lf 1564855) (lf 1564855)) (node (lf 1859683) (lf 1022408384810631188) (lf 1859683) (lf 1859683)) (node (lf 3326229) (lf 972858889278324756) (lf 3326229) (lf 3326229))) (node (node (lf 1368103) (lf 136347495596039) (lf 1368103) (lf 1368103)) (node (lf 14564270277) (lf 117659958689846) (lf 14564270277) (lf 14564270277)) (node (lf 132506789388489) (lf 1022438072698765348) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342663) (lf 127553416003606) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548875) (lf 3211609) (lf 120956614574106) (lf 548875)) (node (lf 2751782949) (lf 1035947767908483077) (lf 2751782949) (lf 2751782949)) (node (lf 100344827939109294114947140) (lf 8486484158687564480566) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13355938164704931299370) (lf 1130512369932877872) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 1138699) (lf 95666437472263) (lf 990882084149461028) (lf 1138699)) (node (lf 8781505959233624260750) (lf 1080962874132037676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544182333624451366932) (lf 138552827412566) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 974947) (lf 6493893502061884063756) (lf 974947) (lf 974947))) (node (node (lf 10182836929063844724740) (lf 12080685108) (lf 882809985133166648) (lf 10182836929063844724740)) (node (lf 1107986125593821334) (lf 8855247898978539700270) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12765570287955624935450) (lf 1080989269927788644) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 208915598770236) (lf 936826793187606542) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 12819062927) (lf 1106004) (lf 120959567364166) (lf 12819062927)) (node (lf 1613893) (lf 8855355988668131672116) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 1022425977131155478) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162407) (lf 7231979442191768993812) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 96760781733920) (lf 7158066364012550996100)) (node (lf 1400875) (lf 138553498501125) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 15034056780) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 138003608223800) (lf 1941613) (lf 1941613))) (node (node (lf 9887797105876965343236) (lf 5637505029) (lf 8191291207615796346916) (lf 9887797105876965343236)) (node (lf 1080961229026295952) (lf 1026932871938015276) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 103367511432038389123694614) (lf 138554572243056) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056419) (lf 84671790792716) (lf 2056419) (lf 2056419))) (node (node (lf 14429642899) (lf 918834388467810358) (lf 14496235576) (lf 14429642899)) (node (lf 4228358187) (lf 8486421103894734667822) (lf 4228358187) (lf 4228358187)) (node (lf 139103322218715) (lf 124803965255692) (lf 139103322218715) (lf 139103322218715)) (node (lf 1720439936224313406) (lf 96766553096206) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 19327623184) (lf 15436144742) (lf 19327623184) (lf 19327623184)) (node (lf 1630279) (lf 1008923976355463220) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 124805575901216) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473717) (lf 7674539171474529533974) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1237127) (lf 3441009) (lf 12616957984) (lf 1237127)) (node (lf 90671650296583557193433100) (lf 1135032459483644004) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 132506252353741) (lf 8412697194487219961932) (lf 132506252353741) (lf 132506252353741)) (node (lf 16980484301) (lf 990896378270679102) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288473615) (lf 136347495268357) (lf 8117423167627042734118) (lf 3288473615)) (node (lf 33538930286613) (lf 136347495596076) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061472918) (lf 1080989262411497556) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147447) (lf 936825693676175372) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563877013) (lf 1026920779524898870) (lf 8191345264005464424508) (lf 14563877013)) (node (lf 68723570810925) (lf 1116988373153251374) (lf 68723570810925) (lf 68723570810925)) (node (lf 14967070935) (lf 124804099473422) (lf 14967070935) (lf 14967070935)) (node (lf 3195149) (lf 675621310113693716) (lf 3195149) (lf 3195149))) (node (node (lf 55528357437477) (lf 15033073671) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047028807) (lf 8855473082258443518004) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205487591464) (lf 1859616) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3522875) (lf 999881586957025302) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79791760605869320014184452) (lf 3187075) (lf 14764703776) (lf 79791760605869320014184452)) (node (lf 105015240155307) (lf 11677319212) (lf 105015240155307) (lf 105015240155307)) (node (lf 14698602707) (lf 9298239989218691383372) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488510992464) (lf 1044959922079203408) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1543675923) (lf 963865986695086126) (lf 103365904662576) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 136354475212844) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136904298930329) (lf 1135030265761988694) (lf 136904298930329) (lf 136904298930329)) (node (lf 1693419988264484952) (lf 127552744914956) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12684845197) (lf 123158993625164) (lf 7674737355146901635140) (lf 12684845197)) (node (lf 12752224432) (lf 9298194936729743179822) (lf 12752224432) (lf 12752224432)) (node (lf 811043) (lf 1130511268542185492) (lf 811043) (lf 811043)) (node (lf 3277079) (lf 6936714443421567451156) (lf 3277079) (lf 3277079))) (node (node (lf 88858040197222780681601030) (lf 138546787287047) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638143177) (lf 126456051843126) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803241) (lf 16845668388) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457357) (lf 7305649328194964455450) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 855774093314916384) (lf 1335429)) (node (lf 3288670245) (lf 1117012562409111557) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939109294114897932) (lf 1080987068085960758) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941707) (lf 11811971120) (lf 1941707) (lf 1941707))) (node (node (lf 9597722763) (lf 1105925) (lf 7969840206738331500580) (lf 9597722763)) (node (lf 62125695688745) (lf 12214255660) (lf 62125695688745) (lf 62125695688745)) (node (lf 48934106587159) (lf 136354072559706) (lf 48934106587159) (lf 48934106587159)) (node (lf 811059) (lf 5682263784414951669772) (lf 811059) (lf 811059))) (node (node (lf 12147925139) (lf 981883683739484212) (lf 12751192120) (lf 12147925139)) (node (lf 66524279136309) (lf 819750795330633774) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610245001371) (lf 1135039062526099568) (lf 122610245001371) (lf 122610245001371)) (node (lf 1711436585126035516) (lf 7305649321597894688782) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 14966513807) (lf 14362402902) (lf 8191345275000580702288) (lf 14966513807)) (node (lf 55531042054213) (lf 117659824472116) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 1022439171270885398) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 8560145015501272629268) (lf 3309863) (lf 3309863)))) (node (node (node (lf 303109) (lf 3408231) (lf 1044931877552914464) (lf 303109)) (node (lf 385067) (lf 1035953265466703877) (lf 385067) (lf 385067)) (node (lf 8707854109071898083468) (lf 138552156323916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194605) (lf 855787289937690684) (lf 7584194605) (lf 7584194605))) (node (node (lf 13758505101) (lf 117656670355500) (lf 120957285662756) (lf 13758505101)) (node (lf 450611) (lf 688172) (lf 450611) (lf 450611)) (node (lf 122610110881991) (lf 1135024762163740756) (lf 122610110881991) (lf 122610110881991)) (node (lf 1728691) (lf 990868890009731084) (lf 1728691) (lf 1728691))) (node (node (lf 1677910037) (lf 100061195714565) (lf 14898937912) (lf 1677910037)) (node (lf 4228276267) (lf 11677630510) (lf 4228276267) (lf 4228276267)) (node (lf 16980353243) (lf 1022420478901846028) (lf 16980353243) (lf 16980353243)) (node (lf 3293443) (lf 9529917454) (lf 3293443) (lf 3293443))) (node (node (lf 3422855203) (lf 16643981317) (lf 3422855203) (lf 3422855203)) (node (lf 12027736550504451858438) (lf 8412697181293080428596) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 66527500755045) (lf 124807186710560) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424567) (lf 82467130441750) (lf 3424567) (lf 3424567)))) (node (node (node (lf 204807) (lf 3359091) (lf 936856480001851424) (lf 204807)) (node (lf 90673421238057828838834188) (lf 1117019160485757030) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132506252353681) (lf 1026943874033811532) (lf 132506252353681) (lf 132506252353681)) (node (lf 925807) (lf 1022431477776384068) (lf 925807) (lf 925807))) (node (node (lf 5435957261) (lf 138546786959367) (lf 8117459196424061763622) (lf 5435957261)) (node (lf 11363464596172608782356) (lf 1026938369496236076) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 66526426882133) (lf 1117019159478976596) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798679) (lf 103363488743436) (lf 7986798679) (lf 7986798679))) (node (node (lf 6107127819) (lf 1135007170581987382) (lf 7969876249829001691198) (lf 6107127819)) (node (lf 2072765) (lf 9298122879135705120814) (lf 2072765) (lf 2072765)) (node (lf 123710025179345) (lf 1022431474152505358) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244303) (lf 7674539170375017906196) (lf 3244303) (lf 3244303))) (node (node (lf 88255274414891845003001860) (lf 125353386082388) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973352521) (lf 9298239976024551850036) (lf 5973352521) (lf 5973352521)) (node (lf 128108608659657) (lf 124805576065060) (lf 128108608659657) (lf 128108608659657)) (node (lf 3195205) (lf 8191210135125922136086) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1646727) (lf 3416479) (lf 8560036937906308562980) (lf 1646727)) (node (lf 131403519221927) (lf 123156979630124) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698569875) (lf 1835092) (lf 14698569875) (lf 14698569875)) (node (lf 132507192074417) (lf 1022438076188426328) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1812127763) (lf 123156980359214) (lf 8117459201921619902512) (lf 1812127763)) (node (lf 34638441930791) (lf 1117018059967332396) (lf 34638441930791) (lf 34638441930791)) (node (lf 1117012018962432152) (lf 9298276023513268551766) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905775456473) (lf 8191020979543525720078) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14832279693) (lf 1035940071326973957) (lf 8191291225207982391364) (lf 14832279693)) (node (lf 1556656) (lf 100067638165556) (lf 1556656) (lf 1556656)) (node (lf 1859747) (lf 1022438071625023508) (lf 1859747) (lf 1859747)) (node (lf 3244315) (lf 90169885884436) (lf 3244315) (lf 3244315))) (node (node (lf 127005338443943) (lf 123159664713814) (lf 127005338443943) (lf 127005338443943)) (node (lf 12175256454401242972170) (lf 963870381587464246) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 9150634525732254580904) (lf 1022421580158320678) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3244369) (lf 8117360110635189665818) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 103364428267546) (lf 155653)) (node (lf 127005875364007) (lf 1080981567373705302) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698504331) (lf 8043744286519220420662) (lf 14698504331) (lf 14698504331)) (node (lf 892971) (lf 1022438072832983078) (lf 892971) (lf 892971))) (node (node (lf 1253521) (lf 3359103) (lf 8117360116132747804708) (lf 1253521)) (node (lf 105015105872015) (lf 918833285130780716) (lf 105015105872015) (lf 105015105872015)) (node (lf 46734814781461) (lf 16912449620) (lf 46734814781461) (lf 46734814781461)) (node (lf 132506789224625) (lf 1044959922884509788) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14161191059) (lf 1080959577006932014) (lf 118759067680816) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 1135043453861691436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278171) (lf 9150612001129799385178) (lf 51133398278171) (lf 51133398278171)) (node (lf 1121531563521933528) (lf 7305586271203111387150) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 120958896783508) (lf 1117004865827602437) (lf 8191345268403510935620) (lf 120958896783508)) (node (lf 5570601027) (lf 9297978767246163886132) (lf 5570601027) (lf 5570601027)) (node (lf 13134550210374361710628) (lf 1022401787874983958) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3293473) (lf 882786895388934164) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1597575) (lf 3539291) (lf 1044925280483049504) (lf 1597575)) (node (lf 7046897705) (lf 125359359041636) (lf 7046897705) (lf 7046897705)) (node (lf 130306155323589) (lf 9150620988537844842550) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958059) (lf 124807723647032) (lf 1958059) (lf 1958059))) (node (node (lf 11476787339) (lf 98959536521221) (lf 8560145024297365651492) (lf 11476787339)) (node (lf 11216124826914795094032) (lf 1080963973643681836) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232641470487) (lf 16644833400) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007267) (lf 8117234002149041668108) (lf 2007267) (lf 2007267))) (node (node (lf 10256777027746147745798) (lf 1035926879268028468) (lf 936857579513495608) (lf 10256777027746147745798)) (node (lf 11511025036863824265240) (lf 9150404811357684154414) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956382669815962) (lf 9298240003512342544486) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1139548160517701820) (lf 8117315068041846112270) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 122058542629014) (lf 1835141) (lf 120960775323736) (lf 122058542629014)) (node (lf 125907840311491) (lf 136351522422836) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805324288167) (lf 1022408385213284378) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457327) (lf 8117504222524730900500) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1613957) (lf 3309929) (lf 118753161838624) (lf 1613957)) (node (lf 33538393350187) (lf 1117018059967332357) (lf 33538393350187) (lf 33538393350187)) (node (lf 1513254010118275088) (lf 1117004865827668044) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 8389500973) (lf 1022439173821022268) (lf 8389500973) (lf 8389500973))) (node (node (lf 1215997189231337478) (lf 125351036813317) (lf 96768163708966) (lf 1215997189231337478)) (node (lf 12282388627) (lf 16912449580) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 1117012562409111636) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549861) (lf 90169349013516) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825410069) (lf 981884783251111990) (lf 8560172059089269456956) (lf 3825410069)) (node (lf 1414164371881672730) (lf 136351119769646) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 1135030266232520908) (lf 1022435872064864268) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3178761) (lf 108861181181966) (lf 3178761) (lf 3178761))) (node (node (lf 12013838499) (lf 16912449543) (lf 12013838499) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 1035951071677956148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227529) (lf 124809065988128) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277113) (lf 90170020102166) (lf 3277113) (lf 3277113)))) (node (node (node (lf 335877) (lf 3539315) (lf 1044943972181000224) (lf 335877)) (node (lf 34637904994319) (lf 1135039055815114759) (lf 34637904994319) (lf 34637904994319)) (node (lf 1080987069898621072) (lf 8855464088253328293964) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16175194343) (lf 1022435875957178438) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879456911) (lf 918829990421299246) (lf 120957419880486) (lf 11879456911)) (node (lf 99517816152213) (lf 1035947767908483116) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691900403601361141784) (lf 1008926177660452950) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 16712130743) (lf 107761535320076) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111123) (lf 112155823800325) (lf 8117540274411494113342) (lf 14698111123)) (node (lf 516143) (lf 1026943872020545582) (lf 516143) (lf 516143)) (node (lf 123709958095056) (lf 16845488142) (lf 123709958095056) (lf 123709958095056)) (node (lf 3227925) (lf 855765297221861396) (lf 3227925) (lf 3227925))) (node (node (lf 8412526037914533249156) (lf 131950321729620) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270279) (lf 8855355989767643299894) (lf 14564270279) (lf 14564270279)) (node (lf 136904835915977) (lf 1022431475628900388) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162439) (lf 114359276273686) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548871) (lf 3539285) (lf 114359544709146) (lf 548871)) (node (lf 8486322024707362447494) (lf 123159933149274) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 44535388872717) (lf 9298122883533751631926) (lf 44535388872717) (lf 44535388872717)) (node (lf 811083) (lf 15235072038) (lf 811083) (lf 811083))) (node (node (lf 1646745) (lf 3473791) (lf 855774093315080228) (lf 1646745)) (node (lf 8781505959783715651750) (lf 981883680853491756) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51132995510293) (lf 126458199326806) (lf 51132995510293) (lf 51132995510293)) (node (lf 1085498367919390896) (lf 16846143582) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7748434236364146507923) (lf 819754097153851444) (lf 127555160834096) (lf 7748434236364146507923)) (node (lf 855784546461073558) (lf 7896017207143898185774) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 50033349713947) (lf 9298239996915272777818) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056411) (lf 84671925010446) (lf 2056411) (lf 2056411))) (node (node (lf 10403111055) (lf 1135019264605519879) (lf 8560226107782356140102) (lf 10403111055)) (node (lf 13624729795) (lf 1008918478797242420) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 1130494776001740822) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227941) (lf 9932570644) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 3375461) (lf 891803990382395424) (lf 1335443)) (node (lf 11879653541) (lf 126458870685798) (lf 11879653541) (lf 11879653541)) (node (lf 121509793800333) (lf 13690896460) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056363) (lf 124809065988152) (lf 2056363) (lf 2056363))) (node (node (lf 7453250302387237781643) (lf 360453) (lf 8117459195324550135844) (lf 7453250302387237781643)) (node (lf 16174686383) (lf 112155823800364) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038939215151126) (lf 136354877866086) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023651) (lf 7674521151578461880332) (lf 2023651) (lf 2023651))) (node (node (lf 12282175639) (lf 1116991671687872519) (lf 999913472794427448) (lf 12282175639)) (node (lf 11511308765289750265880) (lf 7896125293534955274286) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725718605901) (lf 1022398488668962828) (lf 68725718605901) (lf 68725718605901)) (node (lf 210014640652350) (lf 7674638246268285353998) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 158331889188880) (lf 15301910628) (lf 127558113624156) (lf 158331889188880)) (node (lf 1026930679425286276) (lf 1026919677798547508) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394310) (lf 1022435873004388378) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309873) (lf 120956211920916) (lf 3309873) (lf 3309873)))) (node (node (node (lf 319495) (lf 3285391) (lf 458784) (lf 319495)) (node (lf 26941055082509) (lf 1135032458745249797) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716465226405969936) (lf 9150548943038434689100) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175177933) (lf 16845865020) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187857) (lf 126450682658821) (lf 11140530214) (lf 1187857)) (node (lf 31339638579221) (lf 125351037141036) (lf 31339638579221) (lf 31339638579221)) (node (lf 8191327264458147414166) (lf 131956428636244) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 991351) (lf 8117360102938608271372) (lf 991351) (lf 991351))) (node (node (lf 5973155865) (lf 123157517213750) (lf 8191291220809935880252) (lf 5973155865)) (node (lf 4094074925) (lf 123156979941422) (lf 4094074925) (lf 4094074925)) (node (lf 123710025195735) (lf 15234859020) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293449) (lf 120955809267726) (lf 3293449) (lf 3293449))) (node (node (lf 1351717) (lf 119852807913477) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 8855464075059188760628) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642281) (lf 138003608223776) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440955) (lf 96767089967126) (lf 3440955) (lf 3440955)))) (node (node (node (lf 598033) (lf 3424633) (lf 13959299104) (lf 598033)) (node (lf 91277957943850287122137102) (lf 810743593928343596) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6107603027) (lf 9150621000632472748108) (lf 6107603027) (lf 6107603027)) (node (lf 62129856913489) (lf 15235334214) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14027202705) (lf 95663149137925) (lf 990888681219227696) (lf 14027202705)) (node (lf 1098981675319574692) (lf 125359358771244) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 136903762043081) (lf 9298140915524447191126) (lf 136903762043081) (lf 136903762043081)) (node (lf 2039929) (lf 8191345237617185357836) (lf 2039929) (lf 2039929))) (node (node (lf 10403094669) (lf 981896874993221637) (lf 120959030493246) (lf 10403094669)) (node (lf 1564847) (lf 8855464071760653877294) (lf 1564847) (lf 1564847)) (node (lf 827491) (lf 124804502323220) (lf 827491) (lf 827491)) (node (lf 3162391) (lf 990873288056242196) (lf 3162391) (lf 3162391))) (node (node (lf 30239321546787) (lf 136348502523988) (lf 30239321546787) (lf 30239321546787)) (node (lf 15638012101) (lf 119858981978166) (lf 15638012101) (lf 15638012101)) (node (lf 132506789388457) (lf 1022439172210409508) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162443) (lf 792718200034033690) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286739) (lf 3227993) (lf 127553684439066) (lf 286739)) (node (lf 3288670247) (lf 1035947769988956250) (lf 3288670247) (lf 3288670247)) (node (lf 100344237589254090412032012) (lf 8855419040162426601526) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958125) (lf 1022439173015715888) (lf 1958125) (lf 1958125))) (node (node (lf 1006739467) (lf 98965106622469) (lf 1044925280483213348) (lf 1006739467)) (node (lf 1450033) (lf 1116991671687872556) (lf 1450033) (lf 1450033)) (node (lf 12544200348022960848916) (lf 15034171482) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 974931) (lf 7674485122781442850828) (lf 974931) (lf 974931))) (node (node (lf 10182981044251920580612) (lf 12080701492) (lf 990896377800671288) (lf 10182981044251920580612)) (node (lf 1107989974220062870) (lf 9297969756748374245422) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12765561280206010400794) (lf 1135032465456332900) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 208915598639164) (lf 990869989521358862) (lf 208915598639164) (lf 208915598639164))) (node (node (lf 14966546575) (lf 14362001413) (lf 122059079008326) (lf 14966546575)) (node (lf 46734412128323) (lf 9150503893848021368884) (lf 46734412128323) (lf 46734412128323)) (node (lf 8707908163813707907236) (lf 1022431474689376278) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211559) (lf 7969849205141493235732) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3506533) (lf 882802288551657504) (lf 1089541)) (node (lf 3154485291) (lf 138553498574972) (lf 3154485291) (lf 3154485291)) (node (lf 8707800064226900869260) (lf 125358016593996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194661) (lf 127558583386168) (lf 7584194661) (lf 7584194661))) (node (node (lf 81000834017446539126980612) (lf 8926167084) (lf 114360215797796) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 1080976068271767596) (lf 1466419) (lf 1466419)) (node (lf 122610110882003) (lf 138555109113976) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056371) (lf 792710503452639244) (lf 2056371) (lf 2056371))) (node (node (lf 14429905047) (lf 12214255621) (lf 999920069864292408) (lf 14429905047)) (node (lf 4228358171) (lf 8855355985369596788782) (lf 4228358171) (lf 4228358171)) (node (lf 15101305051) (lf 1022407284762116108) (lf 15101305051) (lf 15101305051)) (node (lf 3162371) (lf 936826793187803150) (lf 3162371) (lf 3162371))) (node (node (lf 158331889188880) (lf 16107044869) (lf 158331889188880) (lf 158331889188880)) (node (lf 12027664485213765386246) (lf 8855401024664405458996) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9076870067985174806694) (lf 124805710135328) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506485) (lf 8117261029244364079126) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1368199) (lf 3457393) (lf 972881979022753824) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 1080990361923141637) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 123709085556881) (lf 8486484170782192386124) (lf 123709085556881) (lf 123709085556881)) (node (lf 1135039063399366860) (lf 1130524465500487742) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 5435957263) (lf 136348368306220) (lf 8191210143922015158310) (lf 5435957263)) (node (lf 31339638464533) (lf 138546787287084) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 1117018059967332436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974951) (lf 990868890009927692) (lf 974951) (lf 974951))) (node (node (lf 118757524684948) (lf 1035927978779656246) (lf 120958896275516) (lf 118757524684948)) (node (lf 1423205656064065580) (lf 1135002771931168814) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 123160269373654) (lf 1022408384407977998) (lf 123160269373654) (lf 123160269373654)) (node (lf 3244301) (lf 675621311724306452) (lf 3244301) (lf 3244301))) (node (node (lf 55528894341157) (lf 15033491540) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416069) (lf 9150620987438333214772) (lf 5436416069) (lf 5436416069)) (node (lf 108807751488355205353373736) (lf 2056224) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3309885) (lf 10066788374) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1187975) (lf 3219847) (lf 14898937888) (lf 1187975)) (node (lf 97318524510351) (lf 95663149137964) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430134467) (lf 9298276018015710412876) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510992432) (lf 13959454800) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812111379) (lf 963865983540641799) (lf 104465416306736) (lf 1812111379)) (node (lf 1098981675319459988) (lf 138553498501164) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1117015867454570696) (lf 9298185951520720978006) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1693419988264484920) (lf 6493920524759159963662) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 14832328845) (lf 1026932871938015237) (lf 8117459212916736180292) (lf 14832328845)) (node (lf 12752224432) (lf 9298239972726016966702) (lf 12752224432) (lf 12752224432)) (node (lf 1876195) (lf 1022425976996937748) (lf 1876195) (lf 1876195)) (node (lf 3293463) (lf 7231862348601457147924) (lf 3293463) (lf 3293463))) (node (node (lf 88859811084653856798556166) (lf 981902372551442437) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 131953610063926) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063176) (lf 1022413883576811558) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3490125) (lf 90170288537626) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 891802890870751264) (lf 1597573)) (node (lf 3825541157) (lf 1117012563281772634) (lf 3825541157) (lf 3825541157)) (node (lf 114912724082885) (lf 1135030263614505014) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941675) (lf 15235153968) (lf 1941675) (lf 1941675))) (node (node (lf 10403029131) (lf 9060384773) (lf 8117414159328276348964) (lf 10403029131)) (node (lf 62125695688721) (lf 100061195714604) (lf 62125695688721) (lf 62125695688721)) (node (lf 52232775721031) (lf 138553095848026) (lf 52232775721031) (lf 52232775721031)) (node (lf 679987) (lf 666609712812425228) (lf 679987) (lf 679987))) (node (node (lf 12147957909) (lf 123157382996020) (lf 936856480001851448) (lf 12147957909)) (node (lf 66524279136297) (lf 8043600166933097791534) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675210) (lf 8855473108646722584676) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664395965) (lf 8117306060842591354894) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14966841495) (lf 14630469637) (lf 120960238452816) (lf 14966841495)) (node (lf 55531042086981) (lf 119858847760436) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 1044959918186889238) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375405) (lf 104463537258516) (lf 3375405) (lf 3375405)))) (node (node (node (lf 565253) (lf 3424615) (lf 11811553312) (lf 565253)) (node (lf 3154468875) (lf 1035953267547095140) (lf 3154468875) (lf 3154468875)) (node (lf 1712209) (lf 123158993207372) (lf 1712209) (lf 1712209)) (node (lf 8389501029) (lf 1022424880169648188) (lf 8389501029) (lf 8389501029))) (node (node (lf 918813498284261508) (lf 119855693643820) (lf 122056797306916) (lf 918813498284261508)) (node (lf 12282405043) (lf 14630469676) (lf 12282405043) (lf 12282405043)) (node (lf 135804653084887) (lf 123159932780628) (lf 135804653084887) (lf 135804653084887)) (node (lf 9224480056518695862450) (lf 9395503116) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214797335) (lf 100064484294710) (lf 15570108472) (lf 2214797335)) (node (lf 4228276251) (lf 117659421818926) (lf 4228276251) (lf 4228276251)) (node (lf 139103322218701) (lf 1022421578413490188) (lf 139103322218701) (lf 139103322218701)) (node (lf 3326211) (lf 8117414147233648443406) (lf 3326211) (lf 3326211))) (node (node (lf 3422871587) (lf 16644087928) (lf 3422871587) (lf 3422871587)) (node (lf 127008023060679) (lf 8855419039062914973748) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642343) (lf 104460248924192) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473719) (lf 855766396733489174) (lf 3473719) (lf 3473719)))) (node (node (node (lf 335879) (lf 3391859) (lf 972885277557686304) (lf 335879)) (node (lf 90673421238059478307602444) (lf 1135033558256893957) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1080987069898653896) (lf 1035951073288568908) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7584210991) (lf 1044959921273897028) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288604689) (lf 138547525812268) (lf 108862791794726) (lf 3288604689)) (node (lf 11363446580124630417428) (lf 1080981565829988396) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 66526426865737) (lf 1135033558256894036) (lf 66526426865737) (lf 66526426865737)) (node (lf 7986798647) (lf 7674701295563557027852) (lf 7986798647) (lf 7986798647))) (node (node (lf 1270064574753816586) (lf 1135007170716205110) (lf 8117450202418946539582) (lf 1270064574753816586)) (node (lf 16980091061) (lf 1008926174976098350) (lf 16980091061) (lf 16980091061)) (node (lf 123709890961617) (lf 1022435872199081998) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260687) (lf 84672327663636) (lf 3260687) (lf 3260687))) (node (node (lf 125906229436579) (lf 126450682986501) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047094345) (lf 112162400469046) (lf 7047094345) (lf 7047094345)) (node (lf 128108608659625) (lf 1022420480512458788) (lf 128108608659625) (lf 128108608659625)) (node (lf 3227973) (lf 104463671476246) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1187973) (lf 3441021) (lf 91270471270436) (lf 1187973)) (node (lf 105015240155279) (lf 1026916379263352876) (lf 105015240155279) (lf 105015240155279)) (node (lf 981902380672499858) (lf 15301640276) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507191877809) (lf 1022439175700070488) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3422773267) (lf 1026916381478387758) (lf 8560181059691454447664) (lf 3422773267)) (node (lf 34638441930775) (lf 1135032458745249836) (lf 34638441930775) (lf 34638441930775)) (node (lf 9150593986187843141784) (lf 1026943874973335642) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905641238745) (lf 81373390077966) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14832607381) (lf 1035940073407561804) (lf 8560226106682844512324) (lf 14832607381)) (node (lf 1540272) (lf 8043600170231632674868) (lf 1540272) (lf 1540272)) (node (lf 1876069) (lf 1022439171136667668) (lf 1876069) (lf 1876069)) (node (lf 3178785) (lf 7674593213570546450452) (lf 3178785) (lf 3178785))) (node (node (lf 127005875314855) (lf 1026938371710943318) (lf 127005875314855) (lf 127005875314855)) (node (lf 13758980291) (lf 981884780365381686) (lf 13758980291) (lf 13758980291)) (node (lf 9150666052578913616040) (lf 1022425978204897318) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3260753) (lf 96767358402586) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 548869) (lf 3424597) (lf 7969849208440028119066) (lf 548869)) (node (lf 6715398561535624495238) (lf 1135024762163740677) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1679437) (lf 1008923976489680950) (lf 1679437) (lf 1679437)) (node (lf 909411) (lf 1022439172344627238) (lf 909411) (lf 909411))) (node (node (lf 1384593) (lf 3383707) (lf 8560081973902582349860) (lf 1384593)) (node (lf 131403384938639) (lf 12080021548) (lf 131403384938639) (lf 131403384938639)) (node (lf 51133264076869) (lf 119861129461846) (lf 51133264076869) (lf 51133264076869)) (node (lf 1085498367919587536) (lf 14764761180) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10403111059) (lf 1080959577141149742) (lf 8191345257408394657840) (lf 10403111059)) (node (lf 93696104730988573316399126) (lf 7527082325669036064814) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133398212635) (lf 9298185953719744233562) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905708339416) (lf 8117243010447808053262) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 120958896783500) (lf 1117004866700378188) (lf 120959433146436) (lf 120958896783500)) (node (lf 13356277955) (lf 112162266251316) (lf 13356277955) (lf 13356277955)) (node (lf 13134568224772871192612) (lf 124804636344342) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3326241) (lf 936830091722686484) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1204363) (lf 3162463) (lf 11006148640) (lf 1204363)) (node (lf 11342766245) (lf 125359358771207) (lf 11342766245) (lf 11342766245)) (node (lf 114912724033677) (lf 9298194941127789690934) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859787) (lf 124807857881144) (lf 1859787) (lf 1859787))) (node (node (lf 13624270987) (lf 98964972404780) (lf 104464611000356) (lf 13624270987)) (node (lf 11216124826914660876304) (lf 1116992771199516716) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232641372183) (lf 16913268860) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007251) (lf 8191020978444014092300) (lf 2007251) (lf 2007251))) (node (node (lf 84023517546404981246148614) (lf 1080962875541815348) (lf 990900775847247928) (lf 84023517546404981246148614)) (node (lf 11511308765289750364200) (lf 9297978763947629002798) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1810525) (lf 9298276032309361573990) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 91268994875406) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 122058542629006) (lf 1835015) (lf 122060286967896) (lf 122058542629006)) (node (lf 125907840344261) (lf 138550545711156) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608413863) (lf 1022420479841370138) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211569) (lf 8191291198819703324692) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1105927) (lf 3359083) (lf 120952453529632) (lf 1105927)) (node (lf 26941055131661) (lf 1117018060839911524) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716465226405969936) (lf 1135019264605585484) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7315497005) (lf 1044959920737026108) (lf 7315497005) (lf 7315497005))) (node (node (lf 11745239183) (lf 125353251864620) (lf 936839987327336486) (lf 11745239183)) (node (lf 819754100241744018) (lf 117653516222508) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 122609976533143) (lf 1135026961187029076) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549813) (lf 8117315066942334484492) (lf 16980549813) (lf 16980549813))) (node (node (lf 5972893717) (lf 981884780365135879) (lf 107764756545596) (lf 5972893717)) (node (lf 1414163271698956314) (lf 138550143057966) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 1826911) (lf 1022439170599796748) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 114358739402766) (lf 3211529) (lf 3211529))) (node (node (lf 11476983971) (lf 16912539772) (lf 11476983971) (lf 11476983971)) (node (lf 1035945575462789254) (lf 1080987067951743028) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66527500738633) (lf 120952923586592) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309881) (lf 7305658333195195957270) (lf 3309881) (lf 3309881)))) (node (node (node (lf 598021) (lf 3252619) (lf 13288128544) (lf 598021)) (node (lf 91276186993368266130636814) (lf 1135043453861691397) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8855446076609772716176) (lf 9150611993433217990732) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175194287) (lf 1022438074980466758) (lf 16175194287) (lf 16175194287))) (node (node (lf 14026940559) (lf 11677319173) (lf 122056931524646) (lf 14026940559)) (node (lf 103915996881045) (lf 1080983764853276716) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622509769) (lf 8412697199984778100822) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577781975) (lf 108861046964236) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111115) (lf 112159112200268) (lf 8191327250706466537534) (lf 14698111115)) (node (lf 4228309039) (lf 1080987067549089838) (lf 4228309039) (lf 4228309039)) (node (lf 123709958062288) (lf 124804502126612) (lf 123709958062288) (lf 123709958062288)) (node (lf 3277077) (lf 891794094777696276) (lf 3277077) (lf 3277077))) (node (node (lf 1026919682161262724) (lf 136347495596037) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638012103) (lf 9298077847537477845046) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915945) (lf 1022435873675477028) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227975) (lf 8191345243114743496726) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3424599) (lf 118757591285786) (lf 155659)) (node (lf 8486322024707295297670) (lf 1026940570734198874) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132727140365) (lf 1008926175512969270) (lf 51132727140365) (lf 51132727140365)) (node (lf 811051) (lf 16845684774) (lf 811051) (lf 811051))) (node (node (lf 1646761) (lf 3506559) (lf 882795691481956388) (lf 1646761)) (node (lf 8781442908838841073806) (lf 123157382332460) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544200349672429731908) (lf 131955757547606) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1085498367650955440) (lf 15571116136) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1220629) (lf 918833288956182580) (lf 999902477677985848) (lf 1220629)) (node (lf 1107989974220161190) (lf 8043591159733843034158) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12765570287955625001034) (lf 9298276025712291807322) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2072701) (lf 792711602964267022) (lf 2072701) (lf 2072701))) (node (node (lf 12819062935) (lf 688133) (lf 114362497499206) (lf 12819062935)) (node (lf 14161600707) (lf 8412634130898297126964) (lf 14161600707) (lf 14161600707)) (node (lf 134705543946405) (lf 1130500273559961622) (lf 134705543946405) (lf 134705543946405)) (node (lf 3260709) (lf 8191201126827155750932) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597587) (lf 3391845) (lf 990883183660941344) (lf 1597587)) (node (lf 15637749925) (lf 131956428636165) (lf 15637749925) (lf 15637749925)) (node (lf 130305886822541) (lf 117661435084876) (lf 130305886822541) (lf 130305886822541)) (node (lf 1663147) (lf 124809334456376) (lf 1663147) (lf 1663147))) (node (node (lf 1155085) (lf 1089580) (lf 108862657576996) (lf 1155085)) (node (lf 16174686377) (lf 981896874993221676) (lf 16174686377) (lf 16174686377)) (node (lf 103367511405016791359471638) (lf 138553901154406) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023635) (lf 82472767504396) (lf 2023635) (lf 2023635))) (node (node (lf 14429659287) (lf 1135006070465789957) (lf 13959299128) (lf 14429659287)) (node (lf 11511308765289616048152) (lf 8043699246124900122670) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 68725718556749) (lf 1022399588180606988) (lf 68725718556749) (lf 68725718556749)) (node (lf 210014640521278) (lf 8117360104038119899150) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 158331889188880) (lf 15301927012) (lf 127558247841886) (lf 158331889188880)) (node (lf 1026932878448541828) (lf 1080962874132299828) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266394278) (lf 15234973722) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375413) (lf 122055723565076) (lf 3375413) (lf 3375413)))) (node (node (node (lf 581639) (lf 3375473) (lf 990895278289027104) (lf 581639)) (node (lf 33538393350157) (lf 1135032459349426276) (lf 33538393350157) (lf 33538393350157)) (node (lf 123709085556937) (lf 9298122895628379537484) (lf 123709085556937) (lf 123709085556937)) (node (lf 16980484325) (lf 1022431477373730878) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140973581) (lf 126452763508780) (lf 8191201136722760400934) (lf 1140973581)) (node (lf 29140480991253) (lf 126450682986540) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571222) (lf 138553498501204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147495) (lf 96766418878476) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268893333) (lf 123157516566535) (lf 114361826410556) (lf 10268893333)) (node (lf 8389107765) (lf 1026916379263664174) (lf 8389107765) (lf 8389107765)) (node (lf 15101321435) (lf 16845471756) (lf 15101321435) (lf 15101321435)) (node (lf 3326217) (lf 122055320911886) (lf 3326217) (lf 3326217))) (node (node (lf 24741763391523) (lf 119855693643860) (lf 24741763391523) (lf 24741763391523)) (node (lf 5436416071) (lf 9150611980239078457396) (lf 5436416071) (lf 5436416071)) (node (lf 108807456308923179341512744) (lf 127558583386144) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473723) (lf 936831191234314262) (lf 3473723) (lf 3473723)))) (node (node (node (lf 598041) (lf 3449251) (lf 14496235552) (lf 598041)) (node (lf 91277957943849737030778894) (lf 819750793317302316) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6107619411) (lf 9298194953222417596492) (lf 6107619411) (lf 6107619411)) (node (lf 62129856716849) (lf 16845946950) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 936845489248256140) (lf 95666437783598) (lf 1044931877552980016) (lf 936845489248256140)) (node (lf 1098981675319574676) (lf 126458870415404) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 136903762043033) (lf 1026943874704900182) (lf 136903762043033) (lf 136903762043033)) (node (lf 66528440295481) (lf 120955675049996) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12684845205) (lf 981896877879017548) (lf 122058542137406) (lf 12684845205)) (node (lf 12819292335) (lf 9298185929530488422446) (lf 12819292335) (lf 12819292335)) (node (lf 843875) (lf 1022420479438716948) (lf 843875) (lf 843875)) (node (lf 3211543) (lf 999880487445200916) (lf 3211543) (lf 3211543))) (node (node (lf 56628540153895) (lf 138546787287045) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564335817) (lf 15033876534) (lf 14564335817) (lf 14564335817)) (node (lf 136904835899561) (lf 1044959919126413348) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375437) (lf 84666153697306) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 792723697592205344) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 1035947770123173978) (lf 3825541159) (lf 3825541159)) (node (lf 100344827939109294114947084) (lf 9298140897932261146678) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941731) (lf 1130525564072607792) (lf 1941731) (lf 1941731))) (node (node (lf 1812045835) (lf 100064618266629) (lf 11006312484) (lf 1812045835)) (node (lf 26941189365777) (lf 1135006070465789996) (lf 26941189365777) (lf 26941189365777)) (node (lf 12544200349672429617172) (lf 126458467762266) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 974899) (lf 8117206980551277395980) (lf 974899) (lf 974899))) (node (node (lf 83418980840614172431630340) (lf 98964972666932) (lf 999903577189630008) (lf 83418980840614172431630340)) (node (lf 9076653868811560468630) (lf 7527091332868290822190) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765570287405265141786) (lf 1080990369439416422) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1711436585126035516) (lf 9529720846) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 14966841499) (lf 14362386518) (lf 127556637229126) (lf 14966841499)) (node (lf 55531042021443) (lf 9298077846437966217268) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003056068993060733092) (lf 1022435872735952918) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227943) (lf 8117423157731438084116) (lf 3227943) (lf 3227943)))) (node (node (node (lf 106501) (lf 3539301) (lf 936845484885409824) (lf 106501)) (node (lf 368683) (lf 138553498501127) (lf 368683) (lf 368683)) (node (lf 8707854109071898132620) (lf 126457528238156) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389533805) (lf 1859640) (lf 8389533805) (lf 8389533805))) (node (node (lf 9887797121270329483268) (lf 5637505031) (lf 8191345250811324891172) (lf 9887797121270329483268)) (node (lf 3691421747) (lf 1117004865827602476) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 123159664312404) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859795) (lf 882782497342226444) (lf 1859795) (lf 1859795))) (node (node (lf 7896026202252887867526) (lf 12214902838) (lf 1044956066809086008) (lf 7896026202252887867526)) (node (lf 4094058523) (lf 9150503890549486485550) (lf 4094058523) (lf 4094058523)) (node (lf 139103053766861) (lf 1022408384273760268) (lf 139103053766861) (lf 139103053766861)) (node (lf 3195139) (lf 990869989521555470) (lf 3195139) (lf 3195139))) (node (node (lf 158331889188880) (lf 16107217008) (lf 158331889188880) (lf 158331889188880)) (node (lf 12027736542807803314182) (lf 9298122882434240004148) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 124806381305888) (lf 1908841) (lf 1908841)) (node (lf 3522869) (lf 84672461881366) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1630343) (lf 3482023) (lf 12751192096) (lf 1630343)) (node (lf 90673421184014633310388236) (lf 1080990363466727526) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 132505178579089) (lf 9150566957436944203852) (lf 132505178579089) (lf 132505178579089)) (node (lf 1957999) (lf 1130525565012131902) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 138546786959365) (lf 104464745218086) (lf 2214731789)) (node (lf 33538661720085) (lf 981902372551442476) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777753) (lf 1135032458745249876) (lf 1777753) (lf 1777753)) (node (lf 974935) (lf 999876089398886412) (lf 974935) (lf 974935))) (node (node (lf 1269787) (lf 1080963975053443126) (lf 122058407919676) (lf 1269787)) (node (lf 1548469) (lf 8043744282121173909550) (lf 1548469) (lf 1548469)) (node (lf 123710025212121) (lf 1022425976594284558) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162383) (lf 82473304375316) (lf 3162383) (lf 3162383))) (node (node (lf 88253503491431971867082756) (lf 125353251864660) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286981) (lf 9298194940028278063156) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404901) (lf 1022408385884373028) (lf 132506789404901) (lf 132506789404901)) (node (lf 3350935) (lf 103364159832086) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1253511) (lf 3375485) (lf 15570108448) (lf 1253511)) (node (lf 105015240155303) (lf 963865983540641836) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134419) (lf 14362001492) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510795824) (lf 15235416144) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3422724115) (lf 981880385204600878) (lf 7969876242132420296752) (lf 3422724115)) (node (lf 1499191) (lf 1035953265466703916) (lf 1499191) (lf 1499191)) (node (lf 1008925627905540248) (lf 9298194958719975735382) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1693419988264353848) (lf 666610813934665742) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 14832607387) (lf 1026932874152804428) (lf 8560181070686570725444) (lf 14832607387)) (node (lf 1556668) (lf 9298276001523035996206) (lf 1556668) (lf 1556668)) (node (lf 1892579) (lf 1022431474555158548) (lf 1892579) (lf 1892579)) (node (lf 3326231) (lf 8117306064141126238228) (lf 3326231) (lf 3326231))) (node (node (lf 88859811120682653817520134) (lf 981902375437156438) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107537483) (lf 136351656640566) (lf 6107537483) (lf 6107537483)) (node (lf 9150666052579048063144) (lf 124805710282790) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178833) (lf 8117315074638915878938) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 936838887815544864) (lf 1138823)) (node (lf 7046766629) (lf 1135026961187028997) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082829) (lf 8486529194683838267446) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958115) (lf 16845766704) (lf 1958115) (lf 1958115))) (node (node (lf 11476770955) (lf 131950455947269) (lf 8191201135623248773156) (lf 11476770955)) (node (lf 62125695672361) (lf 981884780365135916) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775720983) (lf 15302656100) (lf 52232775720983) (lf 52232775720983)) (node (lf 1666396739890462770) (lf 6051198665889813790732) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 810731505810817156) (lf 1026919680013271092) (lf 972885277557686328) (lf 810731505810817156)) (node (lf 66524279136281) (lf 1008906383766503470) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675162) (lf 9298194966416557129828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1139548161054703836) (lf 8191093037137563779086) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14966841487) (lf 14630821978) (lf 122059750096976) (lf 14966841487)) (node (lf 97926090784102505085681668) (lf 15033860148) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798918) (lf 15234940950) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440941) (lf 107762072190996) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1155205) (lf 3457383) (lf 104457765847072) (lf 1155205)) (node (lf 352267) (lf 1035953267681312868) (lf 352267) (lf 352267)) (node (lf 62127843418185) (lf 1026932871938080844) (lf 62127843418185) (lf 62127843418185)) (node (lf 7315693645) (lf 1022425979681292348) (lf 7315693645) (lf 7315693645))) (node (node (lf 1171471) (lf 119855827861548) (lf 127554355527716) (lf 1171471)) (node (lf 12148170915) (lf 1835052) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881943) (lf 1026940568519524436) (lf 122610110881943) (lf 122610110881943)) (node (lf 16980582645) (lf 7231862344203410636812) (lf 16980582645) (lf 16980582645))) (node (node (lf 3825410071) (lf 100061195714567) (lf 104466221613116) (lf 3825410071)) (node (lf 4228210715) (lf 119858445107246) (lf 4228210715) (lf 4228210715)) (node (lf 15101305037) (lf 1130511268005314572) (lf 15101305037) (lf 15101305037)) (node (lf 3416479) (lf 103363622961166) (lf 3416479) (lf 3416479))) (node (node (lf 87650737709102135901454371) (lf 16644104312) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 127008023044291) (lf 9150566944242804670516) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243913) (lf 124807723647008) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178809) (lf 990874387567869974) (lf 3178809) (lf 3178809)))) (node (node (node (lf 598023) (lf 3424627) (lf 990899676335603744) (lf 598023)) (node (lf 1433647) (lf 1135033558861054054) (lf 1433647) (lf 1433647)) (node (lf 1008921229187940496) (lf 1080987069562355788) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 909415) (lf 15235317828) (lf 909415) (lf 909415))) (node (node (lf 5436088337) (lf 810743599364210734) (lf 114360350015526) (lf 5436088337)) (node (lf 11363464594523139899412) (lf 1135024762163740716) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 66526426865689) (lf 1117024657037197396) (lf 66526426865689) (lf 66526426865689)) (node (lf 7986667575) (lf 104463000387596) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269907) (lf 13690830853) (lf 107764890763326) (lf 1269907)) (node (lf 1564735) (lf 8412697177994545545262) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764496) (lf 1022439170734014478) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326223) (lf 738671705165398036) (lf 3326223) (lf 3326223))) (node (node (lf 125906229469349) (lf 126452763508820) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047159881) (lf 918834385179476022) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803303) (lf 1022424878559035428) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260741) (lf 107762206408726) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1253509) (lf 3473789) (lf 792723698129174564) (lf 1253509)) (node (lf 131403519221903) (lf 1116988373152940076) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933972369477) (lf 15435874388) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507057856721) (lf 1044959922616074328) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10134659219) (lf 1026916381612605486) (lf 108863462883376) (lf 10134659219)) (node (lf 31339772698647) (lf 1117019159478976556) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117015867454455960) (lf 1035951074228093018) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1121531563521933528) (lf 675618011578810382) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14832607373) (lf 1035940073541779532) (lf 114362363281476) (lf 14832607373)) (node (lf 1597507) (lf 1008906384169156660) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 1130525562193559572) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211553) (lf 91269397528596) (lf 3211553) (lf 3211553))) (node (node (lf 100617059360931) (lf 1026938369496236039) (lf 100617059360931) (lf 100617059360931)) (node (lf 14698520779) (lf 123157516812342) (lf 14698520779) (lf 14698520779)) (node (lf 909421) (lf 1130512369261789222) (lf 909421) (lf 909421)) (node (lf 3293521) (lf 936833390257569818) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 90119) (lf 3473749) (lf 104463939911706) (lf 90119)) (node (lf 8486285992611741450374) (lf 1135024762768031830) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 42336231399437) (lf 8486466144289054965814) (lf 42336231399437) (lf 42336231399437)) (node (lf 909387) (lf 1130525563401519142) (lf 909387) (lf 909387))) (node (node (lf 1646737) (lf 3408255) (lf 96768029491236) (lf 1646737)) (node (lf 131404458745999) (lf 98961684070444) (lf 131404458745999) (lf 131404458745999)) (node (lf 51133264076821) (lf 15034138710) (lf 51133264076821) (lf 51133264076821)) (node (lf 1085498367919587504) (lf 15235514460) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013723795) (lf 1116988374025961518) (lf 120958090969136) (lf 12013723795)) (node (lf 100617327796375) (lf 98967723868206) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909905947) (lf 9150621008329054142554) (lf 52232909905947) (lf 52232909905947)) (node (lf 136905574121688) (lf 82472901722126) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 990895282450497676) (lf 1117004866834595916) (lf 122058944790596) (lf 990895282450497676)) (node (lf 13624713411) (lf 918833285667848244) (lf 13624713411) (lf 13624713411)) (node (lf 134705812644037) (lf 1022407285433204758) (lf 134705812644037) (lf 134705812644037)) (node (lf 3506467) (lf 972858889278521364) (lf 3506467) (lf 3506467)))) (node (node (node (lf 1335435) (lf 3318163) (lf 91263223513120) (lf 1335435)) (node (lf 11879653543) (lf 125359359058020) (lf 11879653543) (lf 11879653543)) (node (lf 121510062301325) (lf 9298239977124063477814) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859755) (lf 138001997414456) (lf 1859755) (lf 1859755))) (node (node (lf 11476885643) (lf 100064484048940) (lf 107763145932836) (lf 11476885643)) (node (lf 11879702697) (lf 1135007169977434156) (lf 11879702697) (lf 11879702697)) (node (lf 65427317907479) (lf 136354743648356) (lf 65427317907479) (lf 65427317907479)) (node (lf 2007219) (lf 81373255860236) (lf 2007219) (lf 2007219))) (node (node (lf 10256777044238889312262) (lf 1116991671687872517) (lf 13288128568) (lf 10256777044238889312262)) (node (lf 11511308765289750364184) (lf 112161863598126) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 51133398294605) (lf 9298276037806919712880) (lf 51133398294605) (lf 51133398294605)) (node (lf 7449862207) (lf 792711603501269006) (lf 7449862207) (lf 7449862207))) (node (node (lf 122058542596238) (lf 1835143) (lf 8560289170271767347292) (lf 122058542596238)) (node (lf 918844288368394372) (lf 963869282075836468) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407143297191) (lf 1022425977399590938) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244337) (lf 114359142055956) (lf 3244337) (lf 3244337)))) (node (node (node (lf 122887) (lf 3391851) (lf 122052099375136) (lf 122887)) (node (lf 24741897609229) (lf 1117018059967332359) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513271052884082704) (lf 1008923977966075980) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 16175177957) (lf 12617277500) (lf 16175177957) (lf 16175177957))) (node (node (lf 11745222795) (lf 125351036813319) (lf 990883183661088806) (lf 11745222795)) (node (lf 1482805) (lf 119852807913516) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 125359358771284) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547829) (lf 91268860657676) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825475609) (lf 981884783385329718) (lf 8191246184813662093372) (lf 3825475609)) (node (lf 1414164371210584090) (lf 963865983540953134) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 6376087639) (lf 1130525561656688652) (lf 6376087639) (lf 6376087639)) (node (lf 3227913) (lf 118756785979406) (lf 3227913) (lf 3227913))) (node (node (lf 12013854883) (lf 117653516222469) (lf 12013854883) (lf 12013854883)) (node (lf 1035945575395639430) (lf 1135030263480287284) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500738601) (lf 124809334456352) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359035) (lf 8117315072439892623382) (lf 3359035) (lf 3359035)))) (node (node (node (lf 204817) (lf 3375481) (lf 990906273405468704) (lf 204817)) (node (lf 91277957943850287122169894) (lf 1135043454465704056) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728595) (lf 9298185946023162839116) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 1022439174492110918) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456909) (lf 11678031918) (lf 127554489745446) (lf 11879456909)) (node (lf 134702322458773) (lf 1117012562409111596) (lf 134702322458773) (lf 134702322458773)) (node (lf 136904298930391) (lf 8855419057754612645974) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577781943) (lf 8191291194421656813580) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111123) (lf 963882479369502796) (lf 118760007204926) (lf 14698111123)) (node (lf 12819292335) (lf 1135030263077634094) (lf 12819292335) (lf 12819292335)) (node (lf 123709823844560) (lf 1022407285298987028) (lf 123709823844560) (lf 123709823844560)) (node (lf 3293461) (lf 936830091722489876) (lf 3293461) (lf 3293461))) (node (node (lf 1026919682362613892) (lf 136348368306260) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14027399365) (lf 12214501430) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803301) (lf 990882084619517988) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260743) (lf 120956346138646) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286731) (lf 3178841) (lf 8191345245313766752282) (lf 286731)) (node (lf 1384489) (lf 1026940570868416602) (lf 1384489) (lf 1384489)) (node (lf 51132458639373) (lf 8412697182392592056374) (lf 51132458639373) (lf 51132458639373)) (node (lf 614443) (lf 124806381371440) (lf 614443) (lf 614443))) (node (node (lf 7379454317793767374980) (lf 3539327) (lf 936838887815708708) (lf 7379454317793767374980)) (node (lf 8781505959783715618958) (lf 1026919677798285356) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544200349672429731860) (lf 136353804124246) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1085497268139327664) (lf 639588115048153100) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 46732801155093) (lf 12080021509) (lf 12616958008) (lf 46732801155093)) (node (lf 1107989974220161174) (lf 1008905284254859310) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12765570287955625000986) (lf 1035953273654001764) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 208915598770268) (lf 78069083930638) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 14966546583) (lf 1089620) (lf 8191345269503022563398) (lf 14966546583)) (node (lf 8338874188302428700867) (lf 8486421107193269551156) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229124) (lf 124804636540950) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309861) (lf 103364025614356) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597603) (lf 3424613) (lf 11140382752) (lf 1597603)) (node (lf 15637815465) (lf 131956428636167) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898132676) (lf 119860458373196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023323630321834) (lf 124809468690488) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9887652990688889487364) (lf 1105964) (lf 8117504231320823922724) (lf 9887652990688889487364)) (node (lf 16174686353) (lf 123158993141804) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215052822) (lf 136355548954736) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023603) (lf 7674539165976971395084) (lf 2023603) (lf 2023603))) (node (node (lf 12282159251) (lf 1135006071070359604) (lf 990910671452045368) (lf 12282159251)) (node (lf 4228358195) (lf 1008918478394589230) (lf 4228358195) (lf 4228358195)) (node (lf 123709890977997) (lf 1022401787203895308) (lf 123709890977997) (lf 123709890977997)) (node (lf 210014103650366) (lf 8560081961807954444302) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 19327623192) (lf 15436128358) (lf 19327623192) (lf 19327623192)) (node (lf 1026932878649892996) (lf 1135006070466052148) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8781695141208057757862) (lf 16845586458) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424565) (lf 127553281785876) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1171591) (lf 3408241) (lf 999902477677985824) (lf 1171591)) (node (lf 33538124849165) (lf 1135032458745249799) (lf 33538124849165) (lf 33538124849165)) (node (lf 132505178579145) (lf 1008926176989364300) (lf 132505178579145) (lf 132505178579145)) (node (lf 15906676941) (lf 972881979761164350) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731791) (lf 131950321729580) (lf 103365233573926) (lf 2214731791)) (node (lf 33538930286629) (lf 131948912214060) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076770979996205891734) (lf 1035953265466703956) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147479) (lf 882782497342423052) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563877015) (lf 123157517230134) (lf 118759872987196) (lf 14563877015)) (node (lf 8389107757) (lf 1080959575597416494) (lf 8389107757) (lf 8389107757)) (node (lf 15101321431) (lf 1130485979371716622) (lf 15101321431) (lf 15101321431)) (node (lf 3178765) (lf 127552879132686) (lf 3178765) (lf 3178765))) (node (node (lf 29140078370853) (lf 119855827861588) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973286983) (lf 9298185932829023305780) (lf 5973286983) (lf 5973286983)) (node (lf 108807751456828358694338600) (lf 811040) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506491) (lf 990874387568066582) (lf 3506491) (lf 3506491)))) (node (node (node (lf 598057) (lf 3473785) (lf 999920069864292384) (lf 598057)) (node (lf 97318524510375) (lf 918829986595848236) (lf 97318524510375) (lf 97318524510375)) (node (lf 5839151171) (lf 9150666036628746534988) (lf 5839151171) (lf 5839151171)) (node (lf 62129454063665) (lf 1022435876628267088) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1204243) (lf 963865983540641797) (lf 11811618864) (lf 1204243)) (node (lf 1098977826827436180) (lf 131956428636204) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136904298930377) (lf 1080987070233444438) (lf 136904298930377) (lf 136904298930377)) (node (lf 66527500640313) (lf 122055186694156) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14832328853) (lf 123158993608780) (lf 127556100358206) (lf 14832328853)) (node (lf 12819341489) (lf 8855473078959908634670) (lf 12819341489) (lf 12819341489)) (node (lf 811075) (lf 855765299705135124) (lf 811075) (lf 811075)) (node (lf 3227927) (lf 9932374036) (lf 3227927) (lf 3227927))) (node (node (lf 56628540203047) (lf 138547391594580) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638077641) (lf 125356540198966) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803273) (lf 15235055652) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440973) (lf 10335027226) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1204357) (lf 3342681) (lf 90163711868960) (lf 1204357)) (node (lf 7046766631) (lf 1080983766262743130) (lf 7046766631) (lf 7046766631)) (node (lf 100344827939107644646129676) (lf 1026943872557416502) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056429) (lf 1044959919931719728) (lf 2056429) (lf 2056429))) (node (node (lf 1812062219) (lf 100064484048903) (lf 7231970443788607258660) (lf 1812062219)) (node (lf 62125695688749) (lf 918834384642424876) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 131956025983066) (lf 1761367) (lf 1761367)) (node (lf 811091) (lf 78074720927756) (lf 811091) (lf 811091))) (node (node (lf 10182981059645284720644) (lf 98961684070407) (lf 1044939574134423608) (lf 10182981059645284720644)) (node (lf 31339772813353) (lf 100067235512366) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610379350219) (lf 1135033564967960678) (lf 122610379350219) (lf 122610379350219)) (node (lf 1711436585126035516) (lf 6493992582353198022670) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 12819030159) (lf 14362001415) (lf 118761215164496) (lf 12819030159)) (node (lf 46734412161093) (lf 12080283700) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074083391570215076) (lf 1022438071759241238) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260711) (lf 8191210134026410508308) (lf 3260711) (lf 3260711)))) (node (node (node (lf 172037) (lf 3359079) (lf 990888681219162144) (lf 172037)) (node (lf 3154468899) (lf 138553498591356) (lf 3154468899) (lf 3154468899)) (node (lf 8707854107422429315212) (lf 136353133035596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194637) (lf 2056248) (lf 7584194637) (lf 7584194637))) (node (node (lf 13758472331) (lf 9060384812) (lf 8560280132286187012132) (lf 13758472331)) (node (lf 434227) (lf 1135019264605519916) (lf 434227) (lf 434227)) (node (lf 119311441748119) (lf 1080981565829988436) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859763) (lf 936825693675978764) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 12214919222) (lf 14764703800) (lf 1253401)) (node (lf 4093992987) (lf 9298077843139431333934) (lf 4093992987) (lf 4093992987)) (node (lf 14832853197) (lf 124803965452300) (lf 14832853197) (lf 14832853197)) (node (lf 3260675) (lf 999877188910514190) (lf 3260675) (lf 3260675))) (node (node (lf 2617548835) (lf 16107233392) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 1008926175378751540) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243941) (lf 15234170912) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408183) (lf 792716001010778134) (lf 3408183) (lf 3408183)))) (node (node (node (lf 139271) (lf 3539313) (lf 891820483057057824) (lf 139271)) (node (lf 90673421238059478307651596) (lf 1117019159478976517) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 132506252353737) (lf 9298140910026889052236) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584211047) (lf 16845881406) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288473613) (lf 138547391594540) (lf 107763280150566) (lf 3288473613)) (node (lf 11363464596172608782372) (lf 123159664312364) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 48934106603593) (lf 1080990361923141716) (lf 48934106603593) (lf 48934106603593)) (node (lf 974903) (lf 9395699724) (lf 974903) (lf 974903))) (node (node (lf 6107127827) (lf 1135007169977434117) (lf 127555966140476) (lf 6107127827)) (node (lf 16980091061) (lf 1008923975952810030) (lf 16980091061) (lf 16980091061)) (node (lf 123710025212113) (lf 1130512367651176462) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211535) (lf 693635710233821204) (lf 3211535) (lf 3211535))) (node (node (lf 88255274378863047984037892) (lf 125351037140999) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047028805) (lf 9150666023434607001652) (lf 7047028805) (lf 7047028805)) (node (lf 136904835916005) (lf 1022413883442593828) (lf 136904835916005) (lf 136904835916005)) (node (lf 3547567) (lf 8117423158830949711894) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384583) (lf 3391869) (lf 7305658340891777351716) (lf 1384583)) (node (lf 97318524477583) (lf 981880382318559276) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698569923) (lf 14630469716) (lf 14698569923) (lf 14698569923)) (node (lf 132507192074449) (lf 16846028880) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5570207763) (lf 981880385338818606) (lf 107763951239216) (lf 5570207763)) (node (lf 34638441930803) (lf 1080989262411497516) (lf 34638441930803) (lf 34638441930803)) (node (lf 1117015867454570648) (lf 9298239994716249522262) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1693419987324829752) (lf 7674512145478718750734) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 12684796045) (lf 1026932871938015239) (lf 108864805060676) (lf 12684796045)) (node (lf 12752224432) (lf 7527091336166825705524) (lf 12752224432) (lf 12752224432)) (node (lf 1859779) (lf 1022435872601735188) (lf 1859779) (lf 1859779)) (node (lf 3162395) (lf 8560027921910960783380) (lf 3162395) (lf 3162395))) (node (node (lf 100617059377319) (lf 123159664312327) (lf 100617059377319) (lf 100617059377319)) (node (lf 6107521035) (lf 138550679928886) (lf 6107521035) (lf 6107521035)) (node (lf 8855486620552901755048) (lf 1022420480646676518) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3211601) (lf 91269800181786) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204359) (lf 3473755) (lf 990882084149297184) (lf 1204359)) (node (lf 3825606697) (lf 1135026961791287386) (lf 3825606697) (lf 3825606697)) (node (lf 112713566560397) (lf 9298185933928534933558) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056431) (lf 124807186710584) (lf 2056431) (lf 2056431))) (node (node (lf 13624254603) (lf 138547391594503) (lf 103365099356196) (lf 13624254603)) (node (lf 62125695672337) (lf 123157516566572) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106488855) (lf 15436873830) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023669) (lf 6493920523659648335884) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 1026919677798285319) (lf 990899676335603768) (lf 1237015)) (node (lf 66524279119913) (lf 8486322024702932336686) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956933029609626) (lf 9298240002412830916708) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1139548161054703804) (lf 90169483231246) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 104463940632718) (lf 14630838362) (lf 127557308317776) (lf 104463940632718)) (node (lf 97926681079912863791333380) (lf 126455917625396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 16845553686) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457325) (lf 7674737328758622568468) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1220741) (lf 3178857) (lf 108856349229088) (lf 1220741)) (node (lf 11745452171) (lf 1080989263820882020) (lf 11745452171) (lf 11745452171)) (node (lf 62127843418129) (lf 1035940071327039564) (lf 62127843418129) (lf 62127843418129)) (node (lf 7315693613) (lf 1022431477239513148) (lf 7315693613) (lf 7315693613))) (node (node (lf 1215980696489771014) (lf 15033475116) (lf 792724797640802342) (lf 1215980696489771014)) (node (lf 12148170899) (lf 15301640236) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 1035947767908483156) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114405) (lf 8117306059743079727116) (lf 16712114405) (lf 16712114405))) (node (node (lf 5972893719) (lf 100064618512438) (lf 8117450201319434911804) (lf 5972893719)) (node (lf 1414164371881738282) (lf 15033810990) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 16980386013) (lf 1022425976460066828) (lf 16980386013) (lf 16980386013)) (node (lf 3514795) (lf 107761669537806) (lf 3514795) (lf 3514795))) (node (node (lf 11208532131) (lf 16912449541) (lf 11208532131) (lf 11208532131)) (node (lf 963880284776317062) (lf 9298140896832749518900) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129454243881) (lf 124807857881120) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211577) (lf 10066591766) (lf 3211577) (lf 3211577)))) (node (node (node (lf 139269) (lf 3473779) (lf 1044942872669356064) (lf 139269)) (node (lf 26941189349415) (lf 1135039055815114757) (lf 26941189349415) (lf 26941189349415)) (node (lf 1080978823225868432) (lf 1135030265090900044) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7449927727) (lf 16845930564) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436219409) (lf 819750798618968110) (lf 118758396592166) (lf 5436219409)) (node (lf 103915996995749) (lf 123159932780588) (lf 103915996995749) (lf 103915996995749)) (node (lf 12691760790363645214744) (lf 1135039055815114836) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16712130791) (lf 8191237151226128269324) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269899) (lf 13691297868) (lf 108864402407486) (lf 1269899)) (node (lf 4228309039) (lf 8486484154289517969454) (lf 4228309039) (lf 4228309039)) (node (lf 1013431976714764496) (lf 1130525561790906382) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178773) (lf 792714901499150356) (lf 3178773) (lf 3178773))) (node (node (lf 810740302977712260) (lf 126452897726548) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13490512069) (lf 8043699250522946633782) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404873) (lf 1130511269615927332) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293509) (lf 8117459187627968741398) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1384581) (lf 3506557) (lf 7305703376888051138596) (lf 1384581)) (node (lf 96218744414351) (lf 1135002771930857516) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972369429) (lf 16107044948) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507057856689) (lf 14496325720) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10403094675) (lf 1035923578652311557) (lf 8117504237917893689392) (lf 10403094675)) (node (lf 34638307581975) (lf 1135033558256893996) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 1135030266030424154) (lf 1794139) (lf 1794139)) (node (lf 136905708437736) (lf 6124994650483552600078) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 103364428988556) (lf 1080976068271767557) (lf 8117540277710028996676) (lf 103364428988556)) (node (lf 4765294659) (lf 8486322028001467220020) (lf 4765294659) (lf 4765294659)) (node (lf 13134568226422340206660) (lf 15234924564) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3244321) (lf 7674638249566820237332) (lf 3244321) (lf 3244321))) (node (node (lf 127005338427555) (lf 1026938371845161046) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980235) (lf 1080963973643927606) (lf 13758980235) (lf 13758980235)) (node (lf 893027) (lf 1022431475763118118) (lf 893027) (lf 893027)) (node (lf 3342673) (lf 990876586591322138) (lf 3342673) (lf 3342673)))))))
set_option maxRecDepth 524288 in
private def p33661 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b0e432877ea56f1c2c95c4e778d521a843808ce50d0617c447e857b1b021c2c3148669256e13c427392b9138a023c06580e701c63a2c2aa8435075e3a2473b8d4d1ac6397c01a840d01260f4c22580b125831fdc95fc8730ea14ae664d854719214ade3858cff19ca17746c08d17256e13b40a78cf10a8e1b4c32e82930d661aa41558af316ce08d41b1923303d207bc1888c1aa56f28dc9574e6d86c20d8c5924e53869e0d3445248fd8d521a8495b88fc9b031aa430f86a10bde1a141f686fc91fb360447e86a90d421bfc2f78e4b1ca60d2c1a68afa9ca71acc3508e5305da00fc95c8a511cd94ae61a7803f119239b6957837a9b0323f435986a90d4233942f38e4b0e0238dc0a882ed1b020b44729cbcf069e2a3a672c6a90d421bfa47ec6a10d521bfc38092b91952187c6728e530d161aa435087010dfe17c42f785dd11f939563a888730ed9394e2f785f11ca63a242ad8e549ca71c2c72992be9cab4b044fd4e538e1614a49608e5299cb1a8435486ff0bba17bc38092b900ea13c4276814f1b3e1c2c2a983c51d1639b451184a519c9394e5078a0d011d288e2a38c8891fb0d2438586b30d520dbc15588fd09e213b40a78d0f19f62d8c676830f198e1b4c1b18469182e14a415c91ea91fb0abc47e89fb9446289c04748fd8e164b0c47e836309ce39542948e530a8e27fc4fd92aea587283c50692ae9cab27644ea92ae91fb0aac47e88fb255d394e72a85551ca51e0e3d581b5104e1e0a960c45919391d263a4811310961d92915c0712456205295fccbd198e14ac2288c3ca57b01c422592bb8e8e21943fc478b90ca1e2a95cc6a90d424ade2f386fea56b039404752b38a4e3352958c2ab06f14abe15782ad011d4ab693f91b8a55711c41c683bea4a71f443eb8822908b0d84940480d90da2032308c6110ce2494c42252a981d6023a953c7d70fa11eee3dd883d90aa20f291fc611247e1f3291ec3612479220e44187c7254b1cac951c695067d4a863fc8448a53f479443a529d8da61974394529b8c4a1ad429052998c921c7a94bc3eb011d4a563bd877790e21dda949c781252348ac038528f8efe1f0643287c08f8b209c3e2528d88da12aa945c5a50bf14a2632c8728a50f1994345484990921842942c5310e421a9428d4877890e459239ec73d10ed493e320924e8e831d0443a8710a4f749ec406481990321d0443a870ea507221440c52818dae1cb2916c071245a0cb293fc6010e1d13de149837089e713cc04584f689a31ba409983148997134435684caa4fb198436b83650e5549ee4368888a4f31c3c93bd24924eb1b4c32e872a8b4315b42d047198c821c62939c229044a1642938c5750af2081a937c741108a1842936c54f0ac949ae38b861110ea2214422482185560dda39fc73f104149a6230850c903721e440d526788061004018526587fe0fec01852638e521186230881aa4c315dc2bc8030a4bf11c42a885228fe321543f8525d8a761944391525b8ce6496643b8879109d495e111821d211549568da884ca4a72214426525188d6149c286524f91061d0443a852b0e1d493632c872aa4971ba4099830ea49348d444152478d72134a41dc86d10754916119829704cd490e4448728908f211c30852338e6248cc13352418c22207c91fc855109148f615c833ea47708e415c8346a47311a4254483f8fc620fa91bc819246b221443a47a390aa1e8a919c7a310aa222a918c0fd023948be1958071245b1f0c915c84b0e9148a61c283c085e7010411281bf03c50ba617486a705e5489e029822704ea0812912c14101e604440d792238ec24886439877ca43f11c428e521d81aa06aa90dc10302021aea90cc2bb061d46c637391b0a42f0f8422f5215a42a40c41119038a42b087c1109048a40f16941f292068b4f15d42d3862ea4271b1c1765069837e0782831c0552429417e909905f07a641a282bd05720c60f2c82f505787a20f5c82b521587160efa909c3db07ae41628d7d1af078a48461ef83e1085d481e0299206a41f087c191520d801e000410d81d48a331464317520b87fa18ba904c8730f49481e104802f078548161f08462a40701541f2808ea40341d4337906a8f1321cc3c451fb80a647ea8ffc22500a606fc10451fd84ea47e28fdc2090032023a8fcc053044e082a3f1c8710fc547de226808ea3eb1c2432686c30e3d47ce384853f06b21af439051f186ce0dd28f7c3ef011d47b636a846923d747ac38b88750e821f1c42c833f0c1a1a728f5c5ff0c0647a634e833f23cf217443687ca82d3020c27a416782ce05a401851e5910a1f1a8f1c2b90dae0d1c8f0d1c50e55477e09581a688c31cf4443445b88b6021c23051b3a366148a8eec3630cc208e439791c5068547062b5863f2381476e09984cc817b02f40d251d9834609ec0d051d78ae6163a8eac76f10ca1d628e9c29304a5474638583fd0a41473e09981a2a39b1c2432883fd0e4a1a9429051cb874600c28e4c64306a21c428e3c72f0bfa1c428e2c8870f9321e43e451c3856e0cfa8e0c1d30b0946fe40c881b0e821cf443a88870e1e17f439451bd8cc208cc39591bb8c22221c423c879108d46e623585290a1946de1c283df0d7e0eaa8dac885110546ce23b8479006146c62ba8667040616ca8d7c38b078d17d611c823514f917ce2f9808d0be9) (ReplayFast.packedGroup 6 0x1cce3998014a643037c6c0531f86aa0dea6c0c3cd1b014c76052862ea637442c88186ef21dd4c661e18577071a1aea98bc6bb02164c5223ac47308ea00c298ac6270c4a02ac9305313861a066c18853118312060c04d80baa61f19742cf530d87160f02985c6a30d561bf2138c27104de0c32984c04f00a60a32971c57504064b8a983c63f03a6094a982c05509954c0e3698730a5fb1b4c36a8cf4a3b7153c8ed52fba34e42d42be9182a5bb4b748c452f98dc2133435287008e0f04b427686e1099613341f0838d07811c16382869f0e0d4bae6c58566a5870f8c1f4838e9b1713bc6c55047829e1c02810c4ed099d3db68108f6d05a6411a95dc0770042078a93bc05100a60c528fdc6e312a704ac1874295808200fc4e082950fa30d241748e52852b00fc02092bb05291f1e3e887d725850a5630f82951a7a17744e080430b1e49dc32193030f8e254451d823506c24bea3e3c07b00fe01f469e85dd010247ec15586650b6a0dac14582310c5a1f1c485836125f91f1e2b5864303a60adc97c858125d60d84417888512a621b43e388590da621ec1a2869d0e2e055428184670a4a14844a15303852a4c0615592f6a5fb190c11a92f912464bee32e8882a5f308d40e982b71bbe4baa93bc295055634f42ee89c1119a4bdc453836124ee010c2c792ef11894bde1b38378852b00fc02092bb0529474e2b6865f0db64bea14ac9c10086163c729829511ba247431d8e2784721e7a44bc6e31c4d0a564e08e530086163c97b8643052a23ec119879f86c6225a14ac9c11ca60a5497b81d3046a190c388887d10aa1e7c8e98378a5ef22841b192f6852b2444021858f13562704729829525f20ad41ae81d325fa270472992f903a615ac321835d007a010c11991c30f8e2214415879b10ea4bac2c282590e2e1884292840f086e257a97dc1ef0b3d0a561ae92fb0c860a5446e8233112f198444142958c860d74021858f00661bac1b48951112e237c11c82b7238615ac0e987c7110a20ac3cd87ad0b02161412982d705ba08841eb829525ff050c91752fd846a0cfc3e3888525e223b297dc8a525f30d7497bc0430b1e228446291c30c761d0297ac6a5096e1c02979c56b105616042da86fea5e318ec2b5882b0f5a21d42c282dd09161c5a977c63b0e214bb62ba92e2a5d715ac415879b0b02094c2da82930d0d4ba642a879ea5cf427c7c782d3221d4b9601e804308a210e28e1c23923854b8e2ee86df1ae14b8691a81e90526099a91ac5dd0cc61a1a441c711246a220a96fc5470e511d063a087c6a5bb435c2cd9176a5b70b1435d4e778d8239da962c23906be0cfa961c88f24e920c601f804125751ec641888550f614aee1aa82e8a4d720bc436879ca4131eb416b51e78f461f32745d1e70d3939de01f804105760bba704c2111c11313e62780709cbf043c9174e318d4e1a7c713c369061937c61b483789bbf22143e3833e9ae3198c2d64d3d8cca0aac3434ce58dc61bfa2c7c5730b1d273644387c9067d163e35f85e70b1d18ae8b7915d0afa429230fc62b19ca187c34188ad007a010447e496590aa20c247ece1d1be2092c6a6461f8c5600f40218ce50bba16d447e856b0e1618a430f868b0866270431d82ab1a7a22cc4b289dd139a0d3c11a865d07ea14ac9354d3d807e010438586b30d4234f44bd88a912da238c369834f0a5211ac1b191eb056e0bbc4864d3d8c7600fc01e8041008615ac35986a1073614b42bf8d3d1ae2377c417886d10f61c5c1a4824f05aa0bc44524755808e21c43aa80be9c2b1e040d94e118cba16723a3c8650e8e01c23c2c7ff035a1f543c24d8188924aec0384d5f905e21b443d462b8c56357c30f868b1b021c2c35486a1255e1c0427684f11ced381e13a82069bfb06cc96284e09b1b203c3b5c8710ed5362e278808e90b721e442d869c9abf014c02886b30d520c4449b8d9f1abe0bf471b4d5f80a638326a3cd9f05fa3832315c8fd1a8e33946c086a90d4218ac38047498e9201c26abc1ad1a9f4b0c3b7476190e61d823a8c75124120a92271c3d509c5313e95f874491c31dfc0da462b8af61c2c31580e908b211541d785431d12397c6a6840f25aa313a315c6830be218ac30f8e8b09e2156427392d1240601440278053051a362c4708d8d1a9e098447448e1809e23846ab92db1abd23866c580510d521acc02983110c3e18ac027828d1bfa4b6c71888e11c2937f602886a90d66014c188861f0c56013c1468e1111c2389a6c5c05300a2362c6fe8e0725b712944cc52d9997614b462752d58a5614a461d4e8b9d16187c027862b00a60a3402886a90d660c4471b8e1d1b3e358c70688e185fa098447052d381e2048a745c70b011e13b473bc5531d1639dc95bc547190d39de3858c929a8f33942ee85f11b02187c73b8d470d15395e67f8c5f0a4e33326a3ce5706d6351a6e5c2a306561f043d34d478d521a8438089c525a24b5496980e5011e04dc2768151256e351a6beccff0a8e33c26a3c0e50e16032422e8553012202642028e151b9635f46a380db006e02c496bc1ab244348843a852d5a5a22d9a969ce57138a4b4c7068d6304c23872969c36904154b4627892cf88b2023a72bce5706ba0de2966c2b705722e0a3dcc86d0f712176436885d0d39204e4328812a5971dec964c8710ea94b1e0d692c59026)) (q (ReplayFast.packedGroup 6 0x48ce3309232a7d3074c2c053e7856a21729f2c60f068d484e15d9212a7c70d348e147d385764d0a1a9c3530fa61ce29f0c6bd0e014f7e366885ca7bb1b141ab871ea7b70b0410353d985760baa05ac0d501694f5e31d864315ed4f56235850ea7a70e6c2c253d18e1e49243964803891e200c44353cf8f561ff29e6c4e7277d4f2e36391d6a6f71afc9bd53c98c1614329d9c64327654f1e321870ea78b1b7c2d9537d8d7e4df29e1c66116dd4f0636f93b6a77f1b849db53918d7e4e429dec4d909554eee26c848ca77319049a553b78d821c023ddc7bb06014ed636b9388a7670d4438b53b18ada1b6c42e53af8e9621d29d6c3db27570374949d29303554ea61aa8374a74f023404484fca74b11b42358cb6a747181439453a18ec21d0a9cfc08309f94e76234848ca7370ff429b852085972014413885d091e0b2c37a51bf8d9646fa9ccc8870e7a1c3a9cbc63b0e1d4e262359388a61f0ff498753958a5e158a9c9c5330ac14dee36f937aa723175c37e538f8d764e361c483a6a37f46fc28686010c0e1c3c9248728a71314a495691bf0a1a221c9c4538ba36a14349c4c6070e514e1e2da83b10b554dee2eb937aa70b0d64391537b8b5616c4309866724e64dec1025383a4921c429c0c1c303bd4dfe404887ea6fb1b7c2eb86fea6f706fc2c85379870a0efa9bbc39b091a10443f88806a6eb14ec99e53738fb20e7a9b8c22904094dbe2448faca6db0e743ea8070a6d71934361871ca6d311342b353678de24d964148866874b193c1d291d6a6c7221c40d9326a6c3216c44353418c9a4d02942c39b25094d7e35e92d307e21c029aec73d10d14ca635e9328a6b71d143cc81f0a6b31eac3a25357842e1d1a288d34b0a210d0615b8340a6ab41d483686ef20954d4e3a287ab05454d462dc91df8c7a477a942c527250a381a9a7c8871036381a8d7d1af23594d363ec839ca69748dc38b53498c861c5a9a3c53d0acd4d161cd9184a55b206c39e92aca6871b0417653418d86475a99fc53f0e414cf6328871ca677186438e533986b21c8299bc35924b94cd615482a7011d4cce15b8346a6632024419532f8c821c3a40cc6410a562064993532d8ca21c7a995c5410ca21c8a994c6510a821c72993c46d0a564c861fa850ca61f14bc28d52f58456079a969c6bd0dfd4b4611785f6a50b1234402881ca4a31d143d582a4a48b152c91dc4710a35478e1ac871ea3bf0e6c2bf51db84720d1a8d9c80d095146be89c86ef234940861c283c29c2313643784e0787ea49426c0c04d264122160268d8090f314f42b0470780ea1c1a439c45725a121c638591b290db1c2c942486b80aa46ba432c36123c5218e2b6930e90c31ba48ed485f8d5a4bd242cc04925a521562b68e1090a7014c703484b8dc24082424c65b248921061af923a906f0da48ef457f8ad615fa088c037022116762b6859c83af00e40eb41d9807207620eac03903a90e7e01d839e873b00ec1ce40b3806a02ca057c035015d02c601a80b0816b00d405a412580920492091c0490245049e0248126824301240904115806e0452060c047018102fe02380be8187011c06141f3809607ca0fac04b03e907c602581f0822f00dc08b43a180760e82089c03702250ed602683b4876f01341db43b3809a0eca1dcc04d0771167e2b6859e900721e4401482d90f220b23a5c8850e9520a644288368e6f212c39b47dd90961f723cbc84b0f2d1e36425878c8f53212c3d4475b90961d6a3fdc84b0ff51f9e42587e68fcb219442047db90ca1f6a3cac8650f291dbe432876e8ec721943b147d790ca1f923dac7d70f691e863eb87a0901320a440447f390521fca421c855109120be42a8852904f21b443547af90da1eba402c86d10091f86436882e8fab1f543f048178faa205a3ffc7d50ffd1fa63ea87e8904b209c42147d3904e1f4a3d5c8270f551e6641387988f1f209c3c7473590e61cd23ecc8730fb10fe643883f88e6721c439947eb90e220923c8c8710f211a76431869c8f0f218434e474d90be1a723a5c8590d390fe63f583f8837b1e1c0de40718e9a01c23a2c74b00e11d0e3a280708e771d0c03840158e76005239bc73700291ce639c80148e6b1cd400a45818ad616022c1c56b0b0516162b58584a61b015498652c38aee4b0a6b8c5751ae14b9632592e48c3f1c2430f52ab80aa4aaa94cc709253149ce2b99272a46300fc918522980aa48a292ec70924b9497e385925ea43f1c2c90f5069844a41a2903c229240d08160298204840f014c103420980a60822106c05304190f0e02a83c2878f01541e343c180aa0f021dfc055077d0f1602a83c48417014c10541e18082078228fc70b0a3d1476385851c8a471c2c291451b8e16146a290c70b0a41473629a91cc8e431c2439041c98af207221c7c577071d032602780c88b6715d42d9413580a204d205dc03d0175047601f811c8b2315cc2c845958ae616522d8c5750b6116be2ba85ae8b5b15d42d645ab8aea16aa0efc04103bd079e02081e683c701040f141e5808207921d4c04307510e9e02183a6875b010c1d643ab80860eaa1d7c043075d164e2b985928b2f15cc2cb47258e121c92391c7090e451c7e384871e8e3b1c2438e52bb80824aea2c7c6470b1d4a6e385929aa4e3014c93851b7808646da992c24d04923b0a991c34906f5) (q (ReplayFast.packedGroup 6 0x20964128744897315d42bb84b907854c6695f80aea51710841f383a8a45715cc2ba807900ee17da3e3c3630f8e470a810c0e928f939ee074845c9ccf17bc3424a47a56e324a4f4cdb71b620b4c6b2492b9cce39ec24f8d98923f15cc2ba808b011217da2e7c3ef0d0616a607584628b1b1b0c39245898cb21b2c3954059809201647834587a456137a261c7450f8a483a02dc14f097e04d202cc04d1e86016479c805b0d821b1c0e38f470b0e0f941ef8f4f09863cfa2c3c6c70d82012c792804d1e860c2479f858d1e9e130e37784c313d23c7c24482e71df5071e0a784bf07c613e202dc04b1e4a3ce402c804d1e8648c477d81c71e8e053c25f83e309f246dc35f86fb1e7e0bcc02d8f4e838f48c477d8f3900b201347a1858709123cfc1ef81c68b0f012c792891705a63c7c17985890d7e3d3c37789e8838f48c477d8059009a3d0c8db83850612161c0e38f4e8b1b08a494544c38dde15f45234309870a0eaa183c7dd1029071e02c8f390dde27a4495848905a63cfc78f858d0755016e78f82d30afa247a02cc04b1e4a01347a18d631ac201640a784bf07c613e402d8135005a524c2d483c280b7014418483070dfe169498c40599e2a012c792804d1e86358c6b0805b0986131c35d8307038e0164104820d044e16661b5837880b301347a184971e8e012c79285a51e9e01643778f38871b06cc3be87610221016602b805900ba37f202dcf4700963c940268f4300ae016402d838d0b3216942d495031e9e173c17a8f390dde27f619589d78f8223822e7cd611ac6524c0268f4300ae016402e805b1e721bbc4f481350116053477d81b309121dfc79f87e5070a173c2bd83aa871b3d1c0258f25009a3d0c6b18d6120423cfca82838d23fe481c78f85951e9e15f44eb89fd09b2291a1c6c309060e1aec1c683c6aa0b54141848700aa0b481c38255038b4a16a437e5231829a48c2a80c1bf03bd53fe113822f0b614dc62d993710b5553f62cb822d23ad53ee07380eb086553e6340867b0c5d06a6028804f035114be1fe852f0a3d53de2368514a9eb023c2f88704a9e70e6ca6054f18dae1caaa77c3fd0a3553b633185dd0d094ee6993852b277153ae9c18728a9d353a438284ef09e21a3e957868d8d1e184c34654e98ab21c12a73c64b08a21a12a72c6bd2531538e91b8512a9c31c3c9ae86f0a9bf20a443a54dd90fa20bc33854db88e2132296fc6d525bd4dbe2e086f0a34b461c9b791a4a95b52b42c054d98a964c3a3d2c0d7054202bc95f87a4a9af1cac304833e85b31ebc413885d05b211fc37a54d58dca16aaa69c5d50cc61a12a68c4e90ac9533e0e9874d12ca1602a66d26f0f35532e421874ca993502439554c789ce1c02a62c965103d530ea5f8416a98315fc20894bf8fe620caa5ec22d03cd52ee1f583aea9730ad43a554b7846a0cfaa5ac1bf0409527e32c86cb0b82527c39554b3911625942c081cb05d552c635782eaa94f529c445482d905a213aa14d429111152be2e0857ea95b20b443454aba36a1caa42bc7a110ad52a615f811905d9529e4178672a94b1ab438154a3869a1c4292ad2550e5152862cd91aaa93f4954338549d8be20a54047410995922b7c2948af2820f041c084949b8df61be435d5499819e06aaa4bc2d303a9525609a94938212041c35d54918fd21d729e2c6130c4210ca21cc5f7278a17ea218c4390c3210c23c2c0dd0f0a110aa47c11106461d9e3e28766a8df0f2c1bf811328de0e720f9c59b03e5523606e88e0a9171dac09054898c3618b421a54878cfa19dc31754858ab61a2aa41c6c70b2d52063f48774a8ff03ac232547d884e1192a3dc0e908c551e6090801303e151de1178704a8eb058428e547387ca0f12a38c6130c4210d2a37c7d50ed151b6046808508c551ae2db839ea8d3025c3aa54338c6a50caa33c3d10e8d519615d9430a48f1ba4099924709a1518e3738667040616b2a30c6c50e49517e20e84290c5d0c4e10d8039009204f4948430b86261abc185545d828a03c424f8124a8b706dc03380690f321f143c781f5065216e40ec5459907a1d32a16c0e12859515e2c583aaa8ab03c408954538386078aa28c55b09e9513e3c58753015d51360798112898b13141df544b8eda1d840895449801a02c2a23c0f102261d7c3b58858a88b1e3c3b3544385fa06dc0fa5441870a40842eb83aaa877024ca1d543fa57e1d5a9ffc11127fe048aa1dc0bf28761d5aa1ec0f902b6048c3b78778a8774afc05854398d6e1aac18852a5a86e210c3e6888b254950de3488699139b273439554358456078aa19d25b0e1d50c6371830ca52f010c94b542f8b160ebaa16c099017550ae664852919f950a641386f2a84f151c8df54258bfa1caaa11c6f528431d2c433541f81f20482a0ec0d1019e40d2a0dc097017d506606e80d31e1943d61ec83d321e9111e01b803b00723dca220c44100d6111aa0bc6610472220aa0ac3d91ce138067318e010b3639f2a09c4870225174e3a288250ba550463218710a81f11d4266540d8d721332a05c23904d140861ef9020a813209c4445407836e0752a02c5b50e09500e2b59360a80304449ffc7610ed94ff63308730a7f71ebc16c53f9843a4a429fbc6d50e614fd631e93d2a7e70fd420b53f1978a34440e98aeea7df1b2c39653ed8dc64eda9f5c2030629) (ReplayFast.packedGroup 6 0x4c1aa8cc5c12a31585618c86d10de520e62b68838a93b17bca4e53998c6a4e62affc6352bfd57360a095cc860f0f54183555181b25542a9ac04d2a69488e0a09222a91f050ca4751e18dae4782afbc64f2bed575e1ee95d6aad303e4ab456138d9653aaaa9c0d52aa5584609d81aca86f1814a1b5225806e4892b00c2b92c0153c632c94f0abb708bcaed55d18286574212dc14304b5583e069941aac1b034c05f52d987ae4b62aa0c13f2a81543609d950caa5b038ca96560b8282044aa1dc0cd287507ce10b81f2a92f086ca4b54d18a9e5342a20c3eb28814ab629492ac837b15c40de560987d213e2abec22d2af9078e11681e2ab770d6cadd554b87d6552aa03c211280d52be31994aea9a7191ca6944c587c21312b03c22b03c15076069941ca833037ca0c53d78c6a4f5a431c6d310c5216609c885890ab1b4c42a4853844e214aa5ac225296954be071952e80b3011c02c430987be0c22a88c0e12a2158161f4947cac070f84986461f8c2e187a914c3df245141a60209068a3c30d848f0923cac0308d41b0833ea37715b48dd9274a7334e64a7855c1857e5702affd38329e10e962f483a4abfb14e42c655fb87fa14dc28f55f9aaea16aaafbc5d529a610848eb55f5abee331c56486430c72333466586c32be957de31f8ac8a4a7494c1a255f586b24a622fec5fd0c062732af9c5e70d7e3392af8c3f109f90ea61d48029017557be11581deabdb08bc2fd55eb90b61edc18055e987b2037c39d55e787da13e2af2c3e1078955f61f5957cabc7023404381e1004e02eaaf0c6e50b61577e024813f0e8d4f2e0ef93cb03c1577635f8590a63b038c064952f2639576e33f82b0abb3139c265542f87d650ba0f1c58b03c5504e07981452825575e111814b0e8d575601d87db0e8e002c1ce55d38002000c0ad55d185a6045a3aac77b001a1d52ae7c2612a4d57362459222ab97101422e55c980460eaaacfc0e5019147be074959e815308bc8f740a78152029c31755c7880a55d2ae2c0eb045e1a0c15855c3884a55d2ae0c2bd006156fe01781e0ab7b039422e4307860e0e72addc54128c14e76296939cab731af49ba55b78d4a1ab4380485f89961b8442f84c8ab6b0f841e0428fa5921dac05f800d02410a261478623051156ce32d8268a4df15b432b926eab63175ca3155af8e421af43628ba28b1b19342c655ad8dc60c3aad5c88f0e5d56a62ee8704ab4f1a9c1874f978c9608bc3419297085d21de43b8f96ab4b08e4432523b8aa248ea637c0f118dd555e1e9837f2aad515609c9454aaa35544aa755a3a57e55b2ad0c6470b21567e21280baab3b1034acdc093019a02c2accc64f0b21565e1bf956aab2b00ec1e99290ab274b5c058559187c6023aac7c03501ba563609d944cab17013494955898fc60ee2ac1c02d2b05561e04a956eab0b025406c8c4f2add560e25f83beab0352041db557f8dce17e2abec58b0bf10c1e18384deaaf70fac1d5557987c20efaabbc3e5077d55d61c283df074d55ce212845caae30fa427a556f81b2102c058556d812a02c2aacc1412ab155463fc87f70fae4afcaa8956b879a0ecaab4c13b1aae048aab3c121065655963e2877298df04e4a258c6eaac70334205943aaac3024c06680beaabf179c3238686a51f4a3c195555b8ec2556aaaec3e3077d556e3be81b4aab303c49115557894a0ecaaaac22d2405554e95f87d9081e0e74aa8c0110161519e0269466802f005c00f808e858b070c162554f879a110a3b3c767022d553620780b0a89b0124949483990b620e42d0409f8282513204ec09d013e18baaa5c58b0751515e1f59456aa930894a805547810a023405d8029074d1d2601b8748a5b30dfc2cd83b4a5ab0e241d64e57a5aa4b6472b52d5a5aa395aaa2c27304fa18baaa1c0f3091651baaa0c49f024554fe074841d013e02ea12dc0f305a60442128c2510c06096aa9ec7452a771f141915539827603e46ab8120878f0f141e38087005203220b4c08702d154de10881b703b1511e09c9446aa6b1f9c9488005076554ce06d9292aa63192c21b552f814609cc0645223835a488c089537987be4de28f7c0eb23dd54b613b8207004e0322a95c03b07aa4a42a94c3e708420e9aa93c0970181549624f8d9a864f051c193552381424982a90c05100a650e270fc15f24c1359e6b38dd91c3e0b546b54d59819e3562a8fc66f1b8154766b281451b85546e351871eaa3316ec6674e5b85a2050c0884cd9827231be0788120979b15d45e68cd9073631bc72cc5b718d52f362e085b918d20e6c66b4bc98ae615d45e48bcd0b762f2a704ce591cb60f4c7384dd59baa38246f65517829205046bb5515a5221bbc3e1832ca86b02540574d6d8ae615e4a1a4bd782a213f25e9cbd717a5359ea8a8d6d059e359aa8ac2d105a6376a6eac21d042e375272cc3db07ae39626a0c0d501ba3502a89c42b0759354e02580471aa5544604c80c889730f8c25c549f8c66527a66cc5730aea3374669ccd30b6e336261fcc43187e16e461e550f8246363426f4bd78b6e2f5aa86c0d5012a4b5c0574e299c52343c2e08d149c5316e42dd8d109c4738a4711840b1a6d542e09d8122aa1301340248d90aa0f3a3474086ef1c6954163078512aa0715cc2bc822d03c5524e72e84891d0136f66de84891b8551f62b985770755)))) (q (q (ReplayFast.packedGroup 6 0x5ce62a29739192611ac8df57398a52324a9c3c11f061d130e10f84c289531b3c26c8469101a209c25493871c215cde0d2952d06e15cd61a79410ae670adc9d794a2ae63046c174572f8c66210aa96c2272a595cb611382b0ae571a8c2b9906905d5133637484710266154426642c38a5a4cba160c2c105854b560b0921e870f0e1c96a8522ae53453c8ab86ef221d487e2a8921ea9075944a41572785be1aeab92c51b02ea148ab91c041007e0bc2b90c2d90f955c7e9a7872cabf321fc99754cd8cc657e2931d2631c0d4a9611c8661299a4a9419a94caabf31754afc91d6a6630e6c31e933127a55c767d591a309124612b8dcbb7057211acb86571990ba206c9e457178a8e4e22b8ac6610e5535c63738d70ae27198459f57118b8252bc24286f0a95752ac43a570f86da4862b85c7cb2e155c36a1b869d10ba4a9cb85c88929ad59de93a9677110d50de3069436ae1358ec44357078a521c3ab82c1a703460284064570382ea05c421a5701a29e45142448f8e8167024c06680b2adff0fa427e56fd819e54e2b7dc1612bf55be608f9218adef0f9c1d756f58c823162b56c0f102725ab2b79d6bf19f95a16af883f12d0952e636894b8ade30aec08d82ecad3f0fa41d75695ad2a048ab37c46b2cdd594602180410b2d520eb289482a50b11ac942567388d259ca0d4c5330a9a147435686b92daa0db40d4969f06195bbe23493bcaddb1bc4242857eadd71754a3153df8ada4f7ab74c7130f6a2202b73c4d509195b96aba91d6889b10d42268436ad87189435d567f85725b0a15fc2bd057d14be0b085330a9a14bcb3f56e3ab821aeab70c4690db15b0e23496c2adbf10ec2af56dd8e661d3ab6dc1cb27a55b6637186c10e055b5e2be839eadab00f401f8180a7ab14a49ea56d389e2139c09a56458a525912b68c6bf29f9529635294a4ad9f0f6c3a356cd8d4a1482b65c5b50722475ab64c6df0b555b1e0a1848ead8b5a84249478b8f161d4ca1a56c38dba47aab60c6f108fa52bab5fc5b528c55af602980550b651e5e0f887970ee1599e32b9666ad77023410356b982aa5a3216cc6d105b15ade1fa841485b30ad416c56b5837e081ab59c6570b761b342cf56b1817e5abe96581acab27025406a9592ad5b500409056ab81e60e360a0838cad5300dc01d8492ad4f1fe43ed839ead4b16ec36686f2ad47193c2c946d98ada1b6296dc02d005e4b6a3d9c8090f655a8608680ad02fd19ae1cd856b07ea149c31b89650fe2210c8ef866b08214f6636093d8ad3f07f4b18569d8d8e0e92b4dc0c501d95a6631f857ead2f046417456958e6e1dc2a5fd4bf27e55a4e24688090f0d5a460b0854d0a395a3e23494212c954fce29393f2ad1b153c8e742c3858600c2268c2c109a116c637385b0a77711a49dd568b8c1e0d12b44c39b295d5a1e1d58430ab77080c1864ed18ca256ea708c6cf1c213b3e76884091d9d5a1604485faa9870e6ca6194aead070e6ca579331a662124ab40c54d02c214ba929d253225d59fe2a6816103460694918967da85a0602b3dc60b10b959beb37912e8db31b6442e567983d20c32b3bc56d0d9a58eab3ac78f0e7159ce26c848eace303fc08e566f903a208c42e92a70c1a0d1aa46c3e9074d44be2939660a23b1d1ca464f83a23a3e0c89752418a4e0fd49205483a90659b42c853bd8d9e4ef2226c44d075559b61f583a6905b0e6c416566ba252102c769520b8c96482a9f3c6d127cd59a607380baa4834904b30511da25e121c245911c9f073e0c2428f86accf16ec33951cb8d8e472a693cd271a3e16e469156658b823492216c48b1f25107e20f842d0c5d598e4178674acc311ac1fa8512905b18cc2e0882d295d59662939658905b20b4339565f8c265976310842e870f0e1c1d6565b87d20eaab2cc6330b8211ac1cd83f50afe531428956578cb619cab2ac5d70dbe16b2b29c18901ce4c428e5c64f23ae472c2c8565183b600c2b27c387074d593603887ff08850f7e35f85d726f616442ca83df070a193c1d3564b8d9e136437a564982a20472b23c055077a00c29f5c6e727d544be8978f890912447ab22c46b0a25590e028804f034d5906aa485a30b2149ce9398206ac7f1b3432b85bb0b3e4d94379563d886210d40219264ac7711ac42d51cb83b6472aa7ec59729fa077a934d2df08da151c9345639a14a093c76e54b18d3e52c2124c965105e16041248672ac6f080c373830cac6b16d433952aba8c646c41f292ab20c61482b19c6090e55499e31d8580857f1ae415f92670a4558c62a6962f8a6658b68fb81670a3a147c23c8403006147de23b84010a35277e2ba89df24c1114e22991f6853718cc2e08965105e52bc204867084db589c2c482990536222cb1687a30096011c136562d8b12222c4b294af1112209cb1385c10d9658ac378814b2a561f0c907562b8b8258a6a148588ac4f19643198589294f1704a5356258c922b3a3ddc1ef0f7616e48e94ddfa70621d43048ddea5c34b849765623a36255dca3156218b825852a6cc47129b114461fa852b0a2121b6391861910d95336330823906c6210c3e6881f068e1a6c2894257852e08cca668256ac2f0d2cb0b561f82c2148ab0ec7a111014e0e9c1872aa59f115c967561ba9464a7c9f1561986d60ddaa5bc2b7069652dab0bc2b7046a0cfc3e692e909ee) (ReplayFast.packedGroup 6 0x1242266c2b70d960cf61b186610472273219dd6cb1c210b262e086330d96222c44496a112ca209c2c082c90de50ce62c697491a210b2e36582f5099a324c235874d0cb20cec2b586330b82200c1b182cb056e2174b1d94cf067a214443486730ce21bc437980df09b6087c15093cf08850b2e17a84cd19261d3419d88030b8218cc2b5865908d61b2c165885d2c760cf442888690ce619c437886f301be052c26d84d1241d0b2e17a84cd19261d3419d88030c661964165833906ba1704319865905662e741ac8ed10d8a52cc96f974e9007170436585892c56589ca4f888b11125a8410f80df12ca209c15b94af2d121bc41ea814b0c170c8c268c7c30ff6110a19dcc9d0c160d8c1ae84cd19261d3451782cb0a821b2c19d8b9d056e1964361864d100618dc93189f7167e327c10191b12aea4adc26894fc867b0fd423594cb10ba0cf24fbc3f508d61b2c92093df067b0cf4b5f460b86d228bc29286cb099a324c235874d06762e7415b8589111221743058887103614342a2851302aa196493488052d52068c34c813313ed28be16583590b1a3272516c36316c50cee3a68659099a324c16582bb1da228b41b4833a945b316429383f524d233b4410c36924951d362668c9308d60b2c623854118ba5d3471c874d145e28b48e6474d85961b2c2668c93188e150462e974d1c7215ac292846b06b24a64353874d056e58ec443923f08d615ac42e881d10420fd431e96611c0e0cf439394ca90432084921523f8ad61b2c15b874b100220ac42e87cb24ea535c3958661247e0e6cb2c93f4a47f2cbc1b3968a8e9b0b2c26686cb1926311c2a08c5d2e9a38e42b5852508d60d645c583f50c7a20843a68b0e90430d9c4104e3986b234445e08c591c720d741b1882116c538e61fa836906ee0aac5758b63046a0d2c32294b70cc238e491f4c5d8596311c2a08525099a324c235835905761b1494c82ed05d6317408681cb2e9a4cc46884c47899a324c23582cb06b21634ba48d11145e28b462391cd978a2bbc2e3c34b0b8d311e1ac97490b1a344423582bb1da21b146238c5d05da20cc1cd8527021a202424944cd86d21332623c3592e92163468882bb1da21b149098c5d0c625b6c17544cd859614e436593d30cb20d64a30858d173a0adc8e68c9d2d421ca42a284cd08ce51d2266c5c10ad61b2c42d874b10d220ac3788e112d1213542668c46aea31624b508c9ca7a70b2c29c83592e9251845e282b70b1a34442b586cb239a31741cd863d239e4f4c67751cd86b205848e654618a720d642c682bb0d8a484c30c82eb02c241a429086ad2e854f4e23484d90e9620ac400886727a61244169964aa4270d6ca304ddf8a8a1cb2401c2cb06b216342a08c308d330adc23586cb0b122224443882710ba206cb9e860b0ade15c46dd8513035e055c0ac8dde86775d3432c82cb06b2163429282bb24260434401924b190d0ce634c833906755d3e9258c46900711ac26c880325bd5d3616583590d864a64650574b90ba207428656a18b8215ac365888b1112259441396c110b95a0e1ac91f4acb30b54249561786b247d467d864927ba2edcb2c961715bd59661b1882116b5533e365856b0b82533a920c56d0cba532a3a6c36325490cee19d92408b8f0adc11a86cb0ad618fc0e9874d0d3a259497487b5254e4fa4983825905ae0cfc2e385c501ae0c841b19352a98718dc1fa846b2cb25a0ca6181552d415d263248722ae8f41a41855745a3ca20aaba1c2bb061908fe11f8290a3d30d2c8f4573f910e1f24a5b51e99c9e47a2b5fc81d225d53be1aa8372a77b0aac14442cb859632929c3c20306154aae1a58af2a367353c0935053a3662222802c3692751377e39b878085970da41654ce38a6e53ba62dc6612c252f0e32391d68597377c1658363167d0b2e67186cb0dd64ef42798ddf2752321c80290530a6e136423482f518b60b0c43d8805104e123cb258e110b6a088ca318bc31cfe0b2a5e1cbc3291e03d4b704c5b88d22e2c1a682b70e2621ec41393df1c225afc62d505399c61bac9de84f31bbe321c80284d923454016292852d190e058480286e725565c4c829924386c62cba829c6cb2bf64e6c2a286b9270e490a802cc312bf64e6c2a286b90d5a4e1c444929d193d3e4e43d8805091d377e37593bd09e61b2c67193a92e8a377c23484d91c9e5cfc2a28161200a414c0d192311f264894165887b11125096a12870e9bbf2ec4ba1834d056e19046ef82c2ae8b1bac9de84f319c61b2c9d4852d22ce5d0e5d88c47069a0adc0b0939b08ce5c32ba0c1852a220692b9fc6cb22c6393c9e8872d0a6e190444482cb1715459e26c9166ae7b137419086f4ae7305942018522ade716e4431568b98b658dc59753bd99c6473e2a88161239d4e1e234880d270e4ef22d0c65d0b41338e1b497392d16338c2358a47237d1e7e1a782350c861e7a671d7392d16338c23493a9176e0d3415b87132de647b2b9cd68b0a52338c365846927522edc1a682b72e7e5c34b79c87b06c6209c36c8b5b2de63842b45c3690dd25ce4099921903460554b9e97412d162e7293fc81b0e7a49fcb22568b869a0adc389887525064794b459644ae832edc1a682b70e2621d48f28345046a2b7ab9ec529176e0d3415b973f2e7a21d2b9fd1c902115cf68f28345046a0422b9dc3632e29)) (q (ReplayFast.packedGroup 6 0x2bbe119829704a929e633394d49183007c88841b18ade15c40d88dc490831dec0d74339867e4a7c38b42318a5213220b1c16306722304420835904620dac64991f504620d7415c86d12ea22d946dd8d10946b0d64995484185721b44118835d146a28c467f8d1908d616241b58889110e2d9c42e87c9108227ee2b785712d8123060b18339194a0d64ba485410a4a19249ee91f504620dac15c86d104620d74460846b2e1a38e453c82390cc228844328889110e142442e87c913f615aca5b8aea94f329e41a58b0e91832b7c5ad920b176d132694385ff0c0a52ac387433984620d7415c88c082c7058c368823106ba0dac57782b9181a4adc16497510a720d6415c86d116ca132419c8a2108ce500a95bc6eb09e608c41ae8d1919e2162423484d9111239fc42e4c0da5aa14e46524aef82c62bb465244c99a322bbc1ac82c9181a2f1419dc34b05b1058e118816306d60584118835d057251845778a79099218d4a78939927a6586c44485250a5a4adc1a48a8d279e2b5c0c186c70c9e043419d53fb8a5a4e629e9c6592bfd09262e08248a75f1ebc16b44a9869a0b620b1c23106d61b44118835d02c64f3c1618875236a28849d78a7882c708c41ae8161080a0ff49cd95fb24be1ab42a292811112221c39e82b92e6a058c56b866309514f3e55793af8572518291dd6470b6547a631a870ea22301d408e508b81060ac2727c56b275e4e5a6ddca210ad65c22677c64315dd33b6028804f033d14d632385d50a6928969fd887a94430d94b8a42c986b257f2118c2cb17da0b24365965906c208c41a4835705b25c6a4d2c5db0bb2023a118d659144216342928a2504611a66025830484630d841188589110e1f2440d8889100a0ae416486cb2cb21c3456f846b2c7654140ab81592d525c342b78571134a1a641a94a25acb228842c6852506c208c42c488871112201432c82b905921b2c11a8a2510c91cde2b8873696af055c0ac81b0944b324c235963b02ae0564b54856f0ae236ec4d281b094430ae411883610b125a84443865905921b2c5128a2119f658ec306856f0ae2219439bc15702b21cdc3c081af1b7508c61188ca090075cfc2c442c985962fb4b2c880305b20d24afe82c885b30c641b082b90d965c2ca1b82d88593596429c823106c2200c5ab8589059232725abc31905721b2c688856b25aa5a3c677480390062e74b2c83572bf9200e1b082b90462200c5ab4c0d8d8a0d8415c86cb0a721c942648619046a25225abcbc506022f02401c361057208c426496590d8a0d5c1b082b90d9608d429c87250c322524233847119da1a7442d92a7110e0d1c401884492930d8415c851b0a4215140aa93cf0e5913265778aeb06035a842c442318596596432493dd0cd22d5c118894d129213245be4231acb25a0c1b08b570d965964118864927ba303418c83011a7a52f4888846b19f62b7c0e9908a981b19249ee8b9c96af2bb4b2c474d8c7e1d32576c5392d951eee11a91e086030c6415c87bb1a1e2bac5b194b703de1f2c3dc83008f770c6415c856b0f7652dc1a597208f772bb43dd8a788b8f08d41a591e089933034235835923ea305c2e38a9e84630b2cb2c82310c924f745be82b70d964ac458e920b153d08c6264823116ad33b637584f30ad6393c26c8ceca2cb22243984b578dd613cc1b08553148e459426c8c868a6b5b942d742318992198cb2c864927ba08c41bc82af16ae1b0c2ea94cd29a6590429a4b5786f20aac157836105721b2c5ce91e908d22b5c5ab920b86960cf28f4c3190dd613cc15c920b19da2d8c57584d9047247a2905c2b90cc615acba695eb0b6a07a434285358b5e0f8422e42318dd61324279836105721b2c33185752cb21c2429a920b2e9208c41a4923d0f964f4c64349fb8d962c3c5db8b8b178211ac293863d0ad64a92264c4c90dca596432493dd173a27eca66923a93f759644fd86c32bee4daa91dd617222319a44d089a52db527eeb2c971909934ac433186e52d7a0d84b2c864927ba1bac264923b0aa20eecaba94cd06f20ab4157974f255e27ec48d896f06320e6c888574f825a5c12ba6c56b0e961a7441592a723be52dc5575719ac2e596432493dd0cd226844d28b9d2db732742e38abcac2f11acb0b56cb86b25d22b45c14f2be1533632486c329995966b45965883631cdc0d853c990f621d442e928327915b060ab81592d7f1cdc6e781b18f0206be0d7806703615a2e165966186c22fb2264c6e50aa211c426984c90b5604b4af85659994a596446053998cb24e62460d4611579059629b92d482c72bb40b18ad724ea119c36c888882c71c2c46088bf15da2abc32e92752736221c0aa816502c61f24432884124c208c453c86652415596615c82cb056e2df41aa8c1b227a0d3c54f5505aa0a0d1a71cce391089535e235963b10ba221c3e588450a020d1aa59c5c12d81518611a834f2e6a4a7c19f523b87fa14d491d53d388d21364727885ca79f47141a353318452082a95bc52525a94a1e42d885d110e21eca1252438b76167291fc6cb25111e1e3c384d51012123a907c46125bd473632c92de9c732224b8c888698bb47142c44c478aea17cc7464a2fa4d64c1a4fbc2b705b927361498378900705542a2851e8f630d8c2c4474d83a64fa43d882dc89a30aac943433b89b211a440288270676) (q (ReplayFast.packedGroup 6 0x57dc9b98b288a0f31ec31e8ad3099314ac9e8932f0992141c43a91b523ca2b8a0d8c86d060e0b641b086d10dd60ae4165846b04621fb461e856b2c761a743a58887254e20043958845144218242a2834729ae06c23f6c23108d60fd4293966f02aa32a42b5839b0c7a1d2c3f688012d8a105a436c50b060e0b64254886d15920c1c16c84a9159e15ac18382d909521b4437582b918ce18ec952888b1112221c42e873d08ce4e5c2928c7112922b1a952c2d92549252611c8bb907e62522952c6d10dd62884638d6332db5319e183872292e758cc662486d860e0b6425486eb197a58cc663450b860e0d8436882b9070621b44b98c67199a337c66a8c4508a2192c2b5863f2bee13442a28b53108a46f4a5588890a162172633c97310da0e0c11a830705b20d8436886eb05720b2c2358c3d0ad658eca6b869d0e96221c71c92a7100228842a2834703635aa40aa815902ae319c29e95f714c606c2633cc7126e62cda61ecc671a3e30ee228853d16af158c2b3854f269e5c2427c497390da0e0c18382d906c21b441fa864512e6337c66a856b237a4dcc5a949738c8a0fd41c1830706c21b4415c852708d65c34654856b07361d2c41587ed0b0a093c20b486d87060c1c16c84a9199a1c8e66282d92c810e0e1a79652860f0b648fa83610e46162444488271116259443682d90da20ae461d897316ae15acb1594af26de217418e838308da0c1a56cc3610b12221c3e4888b0cb218e456c4b57998e497461e497386c21c8c2c488870f9221b416c86d105720b2c180963b24ba25dc4b9860d0ade15c46e78b57068d30ee1b087230b122224413888710da0b6436882b90c6e5c6429f87210d8a57ac2e08c3b2e16200c5d54c3b8a4e3a14b1d472385b247d43914bb98cc208e4421472385b20d845dc92a5299a5b7c9d796250e46150429f8c3aa99b0b64165925d0a7e1c84ba486c517220cec55952a5a54a0b2c92e853f2e92318a5dcc86d05b20d8436882b917725334b6f93af2c4a1c8c29f8ac8adbf5d0429f96df17521b1494c5741ae922eb4b9fc6c50e414ebe15c831903a652dc1a593af0f95533616585272e3e11ac29f8545299a13542b04bb985b24a941658bb90a7e18c439152a5998e5c846684bb990da0fd416c83610da20b2c293846b0a7e3a14952916b2e920dac5b5486dae7e21b416c83612e8247d45dc5741ab82589a5dcccfb0a7e1c843628ae110062ee2b9fc86d05b25cfc43682d9059614fcba487210d8a2b9419d8bbaae7f32ec66097218a7e5d2234bc6970a165c6e11a8639108521b657682c910da5b7cb8cc3610b12221c3e4888b0cb2058c66395f515922b66124960090db0b641b086d1057214c48fa886d2e921c8c39085450a96186435286c5108a2524444860d046a209c42e8ad9159e5c2eb858aca95b311a456d830115b15c2eb108a86ae1305441ba965d832a060a9a7c64b08a20fc41f4965d29cd1e1e9a787308363060c0d88561021a1e1ab72c051025a4b3ab19c53325aa58cab6fc16319955b6e9b98b4890db14c443642d98692594c1ac82d919055b061ee8746ad270d54589568f85561662a30d2a7111e1f3c39f846d0a8e1cc43038514a7431144a304115a7420452b41c76b2a150b661aa835906920b64b298ba4acb3192469e5617846a585ab29c6d10bf94cee28e851f0d4a4cea6ddc661168934461b581a28bfb0ae41b085fd0e2234446dd5641a4fe59028ebc54d0ac545a603e811b2ca512a625491d72cb121de43b9168acb30b2cb20c6eb2c6714cc2a68161280615840a88182ac2f19648f055fd8c32188434355a58dca199c2d654618c961342a01c5612bce158a8ebc4a924fe0b2a571d633068d22f61bd922706e912a615c8361117a12a45714ddf81fe5922685c4510d1916be33185ae95c72efc19d8ae8917b0d8415c86d10596475c64d9461117a342c9b98ddf280616d415c836128c22b5453b846914421324444852d0db22ab4571866329cd377e4339617236a377cafb54039c222b5245ec2b906c2518416595a528060dec45e88bb2bf9585e43488670e7a46d41618a211659569615c83612b4914d62c894b50a6951662b6945923a557f615692cf29a1500e2749402a9a3153ca68856509ca4aba1ddc5df0dca198c1dd85aaabef14f42288562a6e70aacb0c51d7858e0d8415c86d10596196418085891112221c402873d1936518431a82c323ae57ac56a85c908d2136442e860d0ade373c4329225035e12449b9877ca3af0d849cc85250b12221c39e82c30c6a0ae4a308889104e222c41783010cb2475c55655eb8b12222c41786590ce65706149837a9a170d8415c8d0b2b4b518457244a9a8c212a454551d78da2153c9e793830b6a22f445d91d715c1535691881a0a99b15ac1cd9692a96706840d1836b2a211e9e3d382a0a9571984ad2548382be031c0d2543782ba04c40d15403825a046c0a953cf816e057c0c251d78c9e1b1c8eb83a30b22076c8e584752b8204640ae813102154e0e378867109aa5b7a995c0b707fe10d2888c64f24ca444401852b782c2060a943c14d026949fe29992d4a41714cc0b0854d2e8144461d1842e866b1cf493f83350e250b2e165816317d937163639482981b209c2b58c0c9b7717f49c1423188d608c2688c8750c12479491e4c9384720ce2606d4b310b9) (ReplayFast.packedGroup 6 0xd849cc4cd18d821b146594ccf84660a5cad94ca78c1e591260fc52d23be357c38b4b4d85620de219ac3350d821b1c6534abf8dae17f219accd1066a1b1c6678b4d183e0d8c55f941699a30cd436395eb183d333ea8c869f0d8e307c19a95bb06ce5d0c66781e919a257ae3218aca99a30d9c55f871110fa20f4b5992b119a12afe1a78aca866b0b2c3658abf10ea46d4b9d833496830d8c3954335866a1b1c5a04abf8d4a2d5c60f86c7157e5cd45704abf8a524f1c55f4335866a56eca8cc6c72a31573e0aa950eab770d9ca6b551982c62fbaa87d12f29bf48dc16154d78d4e1a7cadd54cd8cfe18baa3cc0370076125219ad3a9066a0b2a607c9d706450cd69f48c1f0d8e058c19a8369181d0cd60b1835d28f21b341189275066a221aa3cc369183950a60b18c0ea6bb4d7416143358a520cd29b3c6cd26ce218aa12c6cd0c6a16eca7054218c6a5acca6f870ea7ff0fb42d44d218d3e2034b7c84aa983f1b1c36086c51a424ea41b48163183d4f96445888912ca209c9f253e98d4a2d5a66ec6cb285248fa66bccd119ba16e466b4cd3aa32334a9f3c5bb0b6e3482412c5e70d19091e12384168ba320942e853e58d965c429f0ce07298a4fd29e9c3e307854d4e9a9821f04421bca9c2c53927094f2636a9288a75f051c949539f8dc61c029cdc54d261d1c76324871ca68f1cbc9568886a677089c0e2826f04094b16708940925bd1e563b7879528f14a9604980c0a4271af438e51bd835a353c66c51b9a2063e0424490f69f2f418483684891edd04560a280f30229105630784149c731cfcafc4c7ba4ce357c9cb49a58c962692638c3f51085311e2b98c4698db1adcb954c6787ae5b5a61ec0d12b9d2d5e29996908b431b4c2d04ae38c7e4fa256cc6e327c12b3632493dc956f5c1407181a6955714fc0b0854d2675293e1f6845c949711ac29493c90e2e17fc300885d103a46e2510c451086a10c4a3883fb2af6539a0fcc1f92b492696228868a92e72074411885d254e18341a249498c961a147cb868a9213158ca0185078116141a46cc22b06f50e0e1ad8382916f14fc9b548b58a7e5b2a424c1612735211622893468fdb194490947b98d8a0d5c3904739809a012425647238a7a3a12326c64d2ca11a6618485aa8d2f020c22e450b810e4e7a283c08308bd140e29f938489ef10ec2b244c985724b12254c56b28424dba1c1c53f2e7d0cde0b081a0863b03c49ff430784720cfa181c7c91036140a180c6590ce10b6606a9292854b18dc55b425590d2219c39e91b5284906c606d87830549058e0d88163060e142a0d8c2b90da20d840d8858911121ee428388270f5e0c1c16c84a904aa0c040aa815902ae0c7418c96211006585418186f50b9617241a9846d0a8e5c349f38e39069a15bc2b8852511aa1ce40c1878f021a075c16d431d863a12a4180815702b2095415c86d106c206c42c488890f72141c4458659060e2b4c4f686970d32217218ec30102aa095425483610362196416c86d105724f4c1c186352732132419b85250a0a46ec0c281832daa0c7445b8a8715562b3408c811b016e02e44d291ca86a704fca87430185720d840d88589110e1f241a382351572095625481b10cb20d842c4888705721b44b1d860d10ca055c0ac85710ade11acb868231060222243dc8507104e222c3d192e9060e0b6439182550632200cb9e83032c962354b4a42558ae215bc2ff860d06a61fb434c8039006a242412a836b09ed0d4e46a83528fdb0a5c42495b30fda095401a96dd2b351fb601c96752a6d1c8e2c488870da258ec23588890f72141c40285272d521a62283c04b00920c121a9c8d906a50c7625481b106c21b4415c850704620e0c56588b511620c72283c4a903620c1c1b086d10572141c0ac81570e462b4c56c8cd48e47162444383012c76292c52786988a6b0a5c5b6450786c2162444387c9060e0ae41a382350a0e0c0457d44a98a6a0e0c18382d909522ae229ac30705b212a43914507860e2b4a18ec3610b122224413888b12ca1b4415c856b2c4e58aca4f94af26de217406f831d06360f5423685868a074f9428a433b8ad618f45dc41b1860e0cec283833b0a0606c429a8ac9060e0b641b086d10dd60ae45699653069a13245558a870a7a1144afb969d108a159a264c641099114d619d850303620c1c16c83610da21bac15c82350706333429a88870f9252dc1a38baf02aa05640ab937316a61fb4622853d08a257dcb4e81830ace153c08d84f88fdb0cec183838313da27c428183610da20fd432291bd0d3315bc2b896be8a6b0d843f6872a8677140c1b082b90da208c41838cb10da20d8415c850304620c1c56182cb0a060d8415c86d1046259dc0d8830705b21bac17a833b0d3230ec29a486d88a22d5a422d7090a9e13e229ac64718da2e5433185d526e61b1c29a4699846a140c1b082b90da208c423583f50a4e5c7cb3786450a8e05640ab88450e56532c444856f0ae2373c40287b9035e5aa43bd876b0e66542c34c4845860e0b643f6d3731b75140e18382d90952140c285cccd07062b22283ccdf07062b3a281c50305b21bacb198ac68a070c1c16c86eb070625ca0d8c50b10da06c4564830705b20d8436882b90a0e2b2c567856b05722b4c3f68889110e217439e93970a0652ac55593a114e51fb64228a210a8a))))) (q (q (q (ReplayFast.packedGroup 6 0xa6c261850f0d4e0d9c34f830d03d20bd411b83350c76097407d85450d964ac4393898b198216e432e883b2de65084428883d0a4a21bc9c147278d4e208407d854718e9143e65d83670a8e48640998cb4898708dc0b18be685370a6c11b93e907ef058c5fe429b853603ec2a286a70d3e0d9cadd830d24ee07f41fb89dd2c5e33221fbcb5124e90a6e11b816301f61c9c1ae85450d960cd416386a507ee21f443d8965105e209c2878bfd127a24e49878bdd25622ffc14d863b0b8250cca57936f0de619c41ea814b087e130a287c35d07ee21ecadd883b18f90fde07d8545066a1a949cb852528e903ee59487f9046e143c19a863b01f61b0460a835518760fdc1b48c43169d0fde0b18bff0cb20fdcb094b4f8d8203ec594835518761fe411b850f066a18ec36594ef052630943078b4f294e1ca2612c7f92b7631f260ac23702c62ca43fc850f066a18ec07d86c1058e1984713836304720d241368c3b18fd2fc61b1962696531fe463c4b1584b2035c129498b96922fecadd8cbe8ff308dc16582370d96143c3fc938901f61a949cd8beb01f608dc365850f13161ca43309389066a330c352939b167a56ec64a49f1aa761dca4c5c6a501f608dc19a850f110e1cf4165939b272e334497783490ff21b2c9c486c106ea0da461d8c128ff3058c11b46c78d4e492a287c6c50a1e320a34cc163184916060b18c148a1f08dc165850f01f61b14352939b1935143e11b83350d8a1a642878cd11961143e3628335046e03ec202846b0d96143c4158801109a219cb5486c70de2136c26e8d210c66196433886730b02086406f84430ff2270c3a346c78b8232c234cc0fb046e1b041aa8c3b0595143e941938a8703135443082ca85cf2d5c16540fb846e1b2c352838105ce143c4c5938901f6198439488870e7a0b0c0b18b5717bd03ee173823713161b2c9c483351986143c07d83812d1e1b1c34f8163162a2c6c58f839b0a9a198c8c394bb0d31262e2878819846e1b143d3c16317ed143e17380fb2d1e08dc36586c5058e1a9c34f882106d25d0ca82837903d20d24149850f10da5a4a287c2370d960cd431d92ef2c2621ec33087a716750b9e07d83812d1e1b1435282e70a1e2d4c5a38b2910322d5c5a4450f846e1b2c34f86610a1e0da4ba1837903d20a4c436c36310d9143e11b86cb066a1b141ca863b29d60fde0b1834f15350b9e07d83812d1e08dc36583350d8e1b1416386a71042153c1ca907307ee19843948889110e209c39e93970a4a158c2b081af08ae13543be83af0dea1bc43b09187028e045c2be8fad05ce42ea1fbc82102c62c621cac16318010e0663c82cb046d09260b18bf083734a1464d40fb846e03ec16581b901f6332a0dcc6c501f608dc3658335247e18cc32c85c1111620bc33982930596320c99194ea81f708dc19a86c527d24f4491f86330cb217042fe8cdd1116221c0a58965105e206ca5785810ce219cc01d821b04920e04b508cd123be0e5423e81b91316315c286850f2bd20fdc07d87328703196431985c1105e19c433980df12ca52bc1ea803b188a27c4662858707ea0a6c9344249846e0cd42e086590c6648fc445882f0ce60a4c443873d0d960b1ca75939706920924668837106ba0e029e8cd2118fe08dc365934da712325a919c96523bd34863628cb099a34f9491f4cc38c761b2c2dc929d111622244438965104e1cf4b76939698874a745a8c889107720ec11b83350d4e1a7cb3c96f295e3051c607486d847248ca3d3c23709b211a469043818d961cb444589650c764f440b1856b0bfa589cb15949f053652bc0a5821f01be0f64aea83810f4d183e32c8661169d17f6365923f28124dba1c0cbb906460e049a687be8b574924397433b82e610ba11dc34f0bf908de11b86c1194657ac3608355187508de11b86c1194508de11b86c11886334456893e919860d3c19a8cd10c7614ac38b887d07ea57ac360833b2d1e2d4211bc33519a21b04352823710fa4e5cb29852d15e108deb378cd12bd61b04296823b046e5a3c53e423b90da08ea123c361164508ee19a8cd10a5a0e6c4b293f523be16d4af586c106aa08ec1ae8377055608dc5a1423b866a334431d87f1047615ac36386c10d4a1a7c93a82471956181c32a85ab082e0c241279144848f210c1f983f5193214cc28d92450a8a4fdc647423b8c1e091a11bc965066a4fd48ef821d0736334431d856b0d821a943308b57046e08ccb3a42378fe218ec16396770c1e08ec11b8411082e075406c944eacef18ec2b5967590860fd464c566f8d8230da578cb5718a921b6443873d19a21b04436973515e121b66688335110e1cf497793972cde59d466888870e7a0b0c19a93970a4a4bbc1a495eb0d824fa44368c54aceb1b04668834f15a159be66886c10a523202951c72f0e5a182495156538a5214ac6215645831e05fab20c6d70e615886235839b0a4e124aa00c0f1027250022e8c3f50a4e11ac31e839b0ad64f847039285103e20744b287f1108620148ef841708221974249821d07b603640a285d0a97f0e6ca5f93f49d170ae4745923cabf314cc2b155ebabf257ac3608c98abf31b049f48ca2aa0b0da41ba472b8daa5c5a34ac36317721cac39786950a125412af5c6c11902334429483350d821a9c6578659272e21d48da92df191e2084ad9cbf52a33) (ReplayFast.packedGroup 6 0x24ac6ca849b093a36426cace63094a3652ba6d43f015d58ae1f1962a90831dac420574181aa55a2b9fc6ab0d6a014402a84cea85750ac68b573b87da2f5a714c5730aea38a2b9bc0fd24c15b769648840a4e3013cb6e4b298aea15dc59444df89be0b2c2704869844e09dc93846d1812a035c05741d590d21bc207ac77f0f821df43c48761028600dc10d82d32ba2044419683230012004c07b80f50da21d1c0ea81d90e9618fc4158398ae5f15cc2bc8726a98318f4a60572b812602bab8fc6250c2a05f4217942cae33156427a5717819a4a92b88c0dd03595c2e02582170e8559d61e496911c11501e12794068f07036c3c182a0aa47187430a96752e16548c343570bae16185469e84d12e1b08a49c5570b85561aac35186ff25ee5b52b84c6ab0d464fa437f56f98b7216dc65756f38ce65bb692c84c8a3c71a8c30a91e2adc71aac35186ff0e02054493354278d5615cc2ba86a3284e1bfab6fc5750af2089c10456dd807e15e42bb80a101fe00c2b6dc2b92daf08d419c56d58aea15e41148208ad9b5abc06056c98d6e5b1e2b985790d46581c17556c5819e5abca9356c39b12366c2cd8d9093af275c19656bfad7e36faa0ad41507ba0f6c7375415a82a39f2945c5730aee4a2ab5fcdb30b3637326decdbd1ac95ade7468e5d0afa37bab59c7a104b15a865719745296d5a761ec844aad2b0fc4b48c22f10dd37766f18d330816377271dcd391c76102c71f544f8ae615dca3e83ad0a7a513a60fc63b183d524ea498d7ead1334c46da824b1b6159fe1308db2840f08a410356778436087c6eb56758aea15e415682ab040d59be35586a30e0158ae2ba8577097e0f0aa1cc6ab0d6e15d42bc830f10a650e2a8dc6152a35589e169948eabd700e4af4c21b25251d0631286150e8156ee1168cd107e210e294dc5790aee4a6a6f2c2d31bc9564635586b7061e50e41b39522ab070adc1a682d6aaab37bc70d824b1a9554ee6f78e3505a635faa91c22924e1547e2b9857529df021c04285f6a537059c94d54dd8cde386aa53c5730af2581aa30cdcd2a3e36d2a27c6250ae618542bb83e7086a0eb2a13c70107e24b42a04d507195d4fde0829522a7d31aac2b985750d4617cc114870127cb0fc42fb53d18a16118e1f68462a7170fbc437538581aa4dfe0a081aaa6cf153c26552b587da4ad299ed0251d76092c81d53238596328a987c02f04020f02512ca250e2d4bfe2369426a4ef19042dd94dd265d499e2f785f1011d48f634f86a5198948ce22f855b0e39479e0278051066d46ee37084fca30f01d403c84f49b9701d403c84f89b8b1af499e4d218bba5b22668c0412aa933261f1958300b53316028805509a533064db89b5006132d602a95909887087c6e5426b910e1f2444487af11164ba44b2863f046a0adc1a581d315c648f412982d7162a0b742c283d704424bfa132c26b0c120992612c579041a3812133c65f04cd305636a946097ff197411a864523752ff6295932e921314cc2a6890896a30d84b3f4b4f8d5a1ae44a9c36912a52426b4092d512112d2629e8ca28607151c236946106060d1c44386090e612d06919888a96530f841e14ac7856e0ce2562c0fb0e16189420196e28d831c2cb61852288f30d241a595ae88ef11dc23c86190d81262e0b08539270a0d6430c96cd0e4124f6235885c927315acb974741816e10da20cc7410689104e20c8601082521be2ba85730bf120ee320852b2d6d20661618d5f27e91fe64b28ae28b670d3cb0045ad86c253c2264c6350e210dce1b48372871716cc2d6838b2aed099e1af84c903de479c1334727845a078237bc1a30142069a362c0fb008200fc17746c188060ff46e2469585762082305d74302c20d54b9b44dd82c6302a1ccc3990b8a15fa261c34f159112b626e96c70ded0cd6217817d08650b9e26191de853714cc9224237823e12b207dc2370d4a0a6c17380fa85ef0d24977426d82c62faa07dc29b046e1b2c19a82c70d4e058c36280fb04da208434a8b1b0c164bbc43e887b10ea25944178827236a5a3c60982f718191a5635380fb104209b411b86c5066a18ec0b18363282e182e1a78a9c84db0cd42b586c50c7608dc14d846b0a524e5c43e8875250646d48f2860b10f6209c41789650d96393c07d8163058e1a9c41082f717e65a3c58b40fb846e1b1419a863b02c60a6c365856b058e03ec136846b0a522fa49cb8e4f10fa21ec43a8965105e209c94191b523ca0bdc1b48c8d25622cec305c6610d2909b611b80fb02c6401460140fb846e1b1419a863b02c60a6c07d86c1058e13642a38727059630bc3058b3d0cc208e41b1941704da0d2461d8c968c1708dc0b180fb0a8e2fac14d84d9066a1a7c1b695bb2e8632540f4860a8e4f0e6c161937f27391b1607d86c525721a9c41088188c1716e49b342f78c761b2c32c85c10a1e52bc339867126de162493386f30732086406f84dd05ee182a287d6890987357c161429b8986143c14d80fb0a8a08dc19a86a50ff21c9c5a547f9a7d2130a393c6cb0e4d130e261850f066a18ec14d80fb0d4e1fe441d8e27069e2b1a41dc4c301f61a9c2a388210d4e03ec14d84c30ff2143c19a863b1c4e0d3c56247f9969220842a38b468e4f19845a0863b0ad6222c443873d272e149428d83f31771143e3628c8285371b14641869f01f6)) (q (ReplayFast.packedGroup 6 0x14ac9344c7b94ba233449181d318f534ce2b5885c9a5f18d438a45118c821442696c5391a571af499c4c1d828e3e1a4a8c16312a219344ac499d8c76190c462495f8c865b5a3b4c093019a5d34952401b80361da44c7808e878714fc99c401b8ed2023c1e1813306da006c9c383c10dd204cc1b6854509a61ae492543c38ed2023c1e1895f0ed2023c60e85452df62672517cae3069628ba1e1c769011e0f0c4ca801b2c4619344d789c1058621ecb7082b3056e1b144884d29933a30762a3899487871da404789950ed2023c60e89ab073626bc00d83c3008622b4694849b1a5613e44dd85f90b724602695c041008639dc48881d3214d34a61cd804322ed340629981610301307600d9622970f4d7470846c387364702326c6c30c992dfe15d86c496530d6c3ea47df89ce2b623eac0fb05765c8a3c9c053009e18b431082908ed3013c028854506da069a2d3c0e32e59029607182b0814703240148027014602942d396bb07811d7ea4b944504b507e691481f926f11b6e0699594873f1b6ca2c433b8c7a53ca12ac6cb04aa1bca097cb890a522e1a033c61d0c2a499c34340579ba2005603583ad01aa033c88e80671a8234a471088691a9234d41d08d3f06fe166c00a8d2d00ae34bc07c812f06760edca40950a86770e8469f8497094a127c6a28d430ab207ce1f6815109e904be03380d5002a34b46a080cf1a5244744348d351c4235241d08d3f0b361adc2ba86a31a56529c69b82ef287234cc16982fd16fd015e1d683a11a7e0dfc93881931a563514252958110b1005606a8067223a35047108d49019e34a44348d35074234fc2cd8057009e4fdc00a4057875a15cc2ba804100ae28ea00ac06701aa033c6948d2f002a34e419981971a75015e2be8d32802b005401f973700ce035488e80cf1a5221a469a8d411c4235241d08d3f0b360eb4a538d330afa0dbc2b985751a76031c1b18b68802b03540338d2f223a033c69488691a6a35047108d49074234fc2cd804f075a15cc2ba94a71a6615f400a8a3b032e498469d812f06c2307200ac06701aa44740678d2910d234d469981b7075a35047108d491a5603cc1d08d3f06fe015c01d8091002a1fa496c4067a23a037406583ad072215cc2bc803d2c0e07cc6ac971f1bc6026471f833b1b52019cb9b8d7505aa489219dc3ad0722189430a833b0175019e06e81f31b26210406e81f3223a3564027803d0132498407788691bfe019c09082ff1bd907ce0678d6103e6013c01e809902ba49820f9c04f007a0264930911d10d238842bc85732c0e015c0658df50192097494883a103e60e7c6f741f381de0eb431286b50d6e360c0858d871b123644b618179036e0dfc0f9852125161e4a1d0c5750aee56d21cfc3ad252215f404c911d009e00f493088690d561ad435b85730aea1a8cb9b819902621b04594839f1af635a41d08d72873f026435580cb01921adc35186b50d820eb42be825d009e00f493080ef10d215cc2ba875f05aa0e7c7218df71c7a0e86511859b1a010e7e1d6857d009e00f404c926101de21a4033806b019605f405d8405073e1f7c3ea87990ed2044c2458e031cca06dc0f9439f875a0e841cf848b06fe39923afc06700d215cc088875f0eca1ddc3c6953703b2368c702800f1446056a948d11d1c423a32945c3ad007615cc2ba81b70afa1cd40ac8d009c430fbcbab4df58132032c6fa80c89bf30dfc1d94df5a23a0264027803d24c209ec42080ef223a21a403381211bea0bfc17e8e209beb37e417d8df48f2f1e5c090511d81b6386a72ecdd7013d36ae1078221043a36aa726c3cd223938ce07992229c530f349484e1787a24a426f6ce4d1bcb09eca884dd78ec237563be81ae822f556c08b43ad9cba581472e9755075936ae2b9857903c2375a6adc5730af207825a4c20f0ae615e40f08dd48e93568c3a143ad9cba38a42b985771b56356c1d695131a911bbe0798748875b39747148dab1ab61aac35187030ae615dc1d6842b1a8634dc3778b489b5715cc2bc820f1b56088c10e81e11bb136ae719821f0436385ca538dec9ab73744bae8e5d1c524a2ca0a8d5b1ba2035401a8e5d0ae60c24ac58e689ab73974714928b1ab6374406a80352eba5054a6e958b1c49356e6e880d5006a1aac35187032eba397471485730aee36ac6f28d77075a0c242028e6328ce1d4c6ad4de58dde328c72e85730aee14f41d64dab9ba202b435586a30e065d7472e8e2925165054a6e8dab0dde513c6514dab9cc6088c6e880d5006a397402694670ea600d43a187610ae615e42bb947d075a023420280b1001a04440f08de49ab702c4acd80951ab649c46d55759844638b251ec5730aea17042dd8a3cae6f0144b9b4e299cba15cc2bb957b1cba5d647144587893e161aba9c04d009637ea985d7531cc938a630e86150ace4c2c65186851c523a32bafd50719455d760a48e2b828e38aa6acc0dd1ab1549665182cb17512f4e73e95251cd12f262ba8bc917a65be42e08bd086a703e41a9550385ca540a5e9c57517a62f22badc61d0ae618542ba85f32d221a2a18ec1390639387e0ae8e1e9b2b3654222575987ce51f2a1ec501094a50f2babc5730aea1a0c96857558ae615dcabd57539cf2127c6cb575188d2124aba7cba5069e2a12a6ec575245151a674694dd1ce93656a3487f49257) (q (ReplayFast.packedGroup 6 0xfc01e927d110e1cf4161894b272e4bbc2928349031111f601f80410fa10d5e1ab801b047622821abc47d24fa221c39e82c30d8a0d5c38682950c961c8e418890c86af08ec1ab46c5a4fa221c39e86d723921c8c36288d28e4749f4443873d0586472436c870d05291b6632588a88d8b2224413803f00860c6437a84d5059614cc7c1447d906211f436286d902c6286a36cc01b11ce1b5c1b28231056a244223ec8310dae006c4818a1708fa2492362c6eb106201fc00d801905ea081438692ed052a18c432586d908d614a43878875236a49f446e82b50d891b6600d88f5142625b41b2852d24f11b1603f801b00320bd410286d710f64ec469989b51376010c2c792ed147511f61b282b504610d5e0b188d2803720c4456801b0da61b5c36a86c9126a268c23e8367132a25544d7401b86ae244439486c5080a1b644c7801b142e20842358529276621ec1a8c2b71a65006e1ab864312220d4439486d908fa1964a7585450036282469484e710f1006e4d18357131e14a423591c900fe01f403d80810cb2190c1a894eb003621ec3948935056a1c8c42e472986ae263c4ba8729276a22ea498c2b51a6522ee394897506ae263c23e93890e561b2436988bb12de24c44b3897b06ce255245dd4df1c0d20b629486412696381a394c9750db225b445d89430db220b423e83670dc628241ab898f058621d48da929d0e52284c36a94d7298e27d245dc357131e1b644b6852d12ea0bd436b88bb142e4a2492491e892eb268c4ba86690a8a1b6423e807b010234a422f84e70ac925d64da807f00fa01ec040801b06ae263c23e80430b1e267445d8529115a24d44c2835691770d5c021847d0b1e267436c898f12da250c45d852d13091b161ab870d0d8a11f24aac4e729ae1c024a8c39b0a5a2552410c47d1042252e51f89810d7e279a410c3570e1a11f4021858f052a192c4ba46d9934600fc01e8d008d8b192c14a435786ae1b144ac88d7046a11f473b892f056e263c4a8836712961a9c35f94d7149a29744108a0706f211a436c82930f3a4c1a4a5c8d7046a11f473b892f056e263c1b386e319ca1c042da92b114c228cc31c84e7140e0de436a8469052628bc52685d713ce29744c4924107ea14bc50f46c586ae11f435e83c306b247c44a5435788fa0d5c36289ab11ae539446749ab931e26ac2b58b290dae00fc020823518f624bc1a581d31d1628342418f7098f72ca44c7847d0082010c35e871f2532194449289810696074c1cd9096935711f4396864d0d7a4a6451f46c586ae0d8423e8349115a5804953888f13561cb43268a3f0d8a49d451d49ab869258043e689650f960ae436b898f08fa15ac42e846906b2298450386e1052a192c4c4839b23be28342da85c781f61bfa1abc35708fa171c46b91f3117d171e59486590b8e2ca423e86bd0e3e1c8432885ad0c9a08d41b0898f1116221c3e494b7123a243433589aa8b8f171c4974b29807e010417443578cb20d2459483570f76235a594c3490cb22ca43dd8c0d91ae19344624b29869211f45948c0d2c2e235cadc88be981b19643dd88a896530d244c7839b06b2283646b892f2c025d148e0423b8dae08ea4f3c0410086193c2cb49dd8cb219ca4e0c649242526ae29c8918930b0d841a796da92ab4ecc6af91c092a311f473b892f0696235a416c47d0cb2197450b92e314251cb60218a4d0b1e2982362c5dd2cb111f64dd847d1a8211f44a8807d00f601fc040801b12aa21f443a8965236a4a7459489dc88fb254441689bb00fa01ec03f8081130a006c661847d0b6a518c4d7447d905a26ec03f807d00f602044c2801b0d96255443a91b50e5a0d7443d882710fa25944a88cc30ad622b438696990de211f4242885d056658dc3628c7a87330e6441382350d960adc0e993072e7a303458a935292a325444c2c9bb02c624d24a8c07d00f601fc040801b12aa21d48da929d12aa21d48da895113565bac4d74955905a5cd4456495180fe01f403d8081003626ec91f89b49247196431a94ea905b2544491882d115200fc01e83590a8206224a8c8d71247248c4e0493b8dae3a2a491c359105a248c326897524ba193452282cb13a9248e491895102c6283449d495192a20b2c49149518a7e34fa491c9851da224a40e983591da224a41a589e700fa00fc02080430102425c7b884890916426484d853f09f920b64e08d4312a220b4469892301f63562491c39b007e01040218955125120b6491882d02c6229a416cd430736248c01f80410086058c416890b12ab074c8468f7306b20b4484b482d8736193401e804300fe020456683570bf6255432c85c1105a3b84126914292a32704491864d12a229126acc3c32645350e49189e71a83058c49d492392462832594c36728c6080c37385b52e8622cc5718914941b2ca448a88b3069619344ea81d300fe01f403d808100360bd401f803d00820d6484e8f7118de59147e0492380fe01f403d8081003619346a08b291a862834703873f111a48fc4918a3f06b24dca491c07f00fa01ec040801b1c0e2074402881f12ca11ac365856b073618f49f093510afe588442e85b5059a248a506c64d0082010c48c8a0d11760e6c0e9834b06b2425a491d4631245350e3268a451252286c9f081d311a5350629c8d3f807e00f41ac81889a77151c9dc4d3787ea) (ReplayFast.packedGroup 6 0x4e4a37484f9d72419c205905c908f24dca5588e89063008403b81df030d208670394c523bd1d7e0db875e85df03ec1774819a58e137a401c14903691f9e07d923080ff192c1ab92ed0aea187c91a94ed00fe4cec83194f88fbf093436847d5894a55a234ec46b0dae19641b0963b0d3a532c44392a70e6214241a34749806a1d223e7c0cf1c651e760a180d501ea487205fc75b0fce02fc00883b28e5b06dca9b85b903e91ca61e9803b01ba051c3a1472381aa037477446d986164f6c18746c78d961b4c68346c581aa55b2326c3d307b645d2300c037006a3a6a2fdc21505fa0cacab281268bbf0d2c11a82b703a618fc43e887b10ea259497487af23ca47041298b152b060b741a283d7043e050c3774595a54e2204a51459387aa0e72289c03927f1120e09f812288fb1f3c953873f1102144c3008714889f3c3c813826120610e6600c808f045e1bfa16bc01901521bfa14fc16d033d099e33395b12caa55241ef41878c8e179caee40f7861e214c188408185f6336203fc64b0cc6113c2ef868480fb00ec20583d326d901ee1a68c92808746142be90b880830b4c80a403fa96e074c8f292f2807b43c4766824f210d00ce11c826680371af499f4019803220c403e8033115a198400d803d007e234c0208239059a478436a88a711721f7c45f4041808222b40198831003600f41678398808301f400c803f11a61af44568033106202040208043214e061c38f865111520e6c459403f915a00cc418801b007a01f404081d3090500f649282971149006e019807d106201ec00d807f056200f4020803f114a421c766824f01ed00fe03d8033003601fc158803f0082421c14acf8105a643ba0c3c35900f9020603d801b00fe0ac43268041147e231448e8297210e020407bc35921e1020601f803d049e0b5474f401980fe00cc040807d0c9a1bac2fd86cb106222b400c803f0082061c07b8297181a22942e08363059a58a416782d11eed061e365807d0c9a00cc456803f007a28fc492856b06c60adc16697150692221c3e491db13c60554b1d81870a72285a07bc831115a006407b8bf1181903de03e864d115a2fc448e8363100501f607b807d0066006c03d804100fe0ac484340f7803200cc53080f7115901f600c803314c222b407b88ad0cc2006401f804100fa24bc5bf895905d208e41a491e080fb006446b8295003200cc53088ad0cc2006c03d803d008601fc119863903a60ac452690f71d9a386435f807d13ce213c4c48407108d0a5600c88ad007a299c36582951d9a235c119824f053e0b34497429f853e22b214ac07b0066006c03f82b081ef0a5c46b407d8082010cb2885950c6258d2019c8ad0032164c01982d7125e11f42c9801900660b5c49780f70cd20104021872d03a60a54853864b13120e6c4f74033806601f407b4593806603dc01e807d0b26092c1ac8ed88b2703dc019848380fa01041ac909e80fb00f40209324806703dc019834b00f90e6601f8041212a0b547c5407d80660d2403e8acd29ca24a407b88ad007a01041b181632c720da4485407d80660d2400c803f008201f4174892e80fb00cc1a580f6806722b43348019073201f449780330e5a11f62668a66859b0adc19e4033803201f41cc892f113e22b407b8233007e00f4019804103a64c1c3ce87e123822b8c1eb8f791d864254812814304460b6203ec39901ee01f401f804100860204326835929ca391c84f8f8f228a0b340e9891507361224486914f24ba13f2166c91d148a275416982cd0d961224241942287332b3416bc8ad01ee08cc14fc66100322dfc8f0895881ef03dc469801911ae22cc45a82ca81ef03dc00c94e511ad03de00c88d706b619241a488ad0cc222941b18239056e470c19e87cd0d961b4c3d188d325c2233200cc47d01ee18d400c8b7f0d8907461a68e268033006c450847d05ea074407b86350cb2006c019879f112223b41a782352e6a220c43e887b06ba2594974882f0f5e209c5bf88dd056e1b6414e829f003223ec1cc81d315c6170c16b8e5f05b9006600d88ed08fa074400c80410086193c4f396d10b26241c2da86c71c2223c236cc01b0082010c33993070b6a5a8c47d447d88fa1e7c23e801b0476237a23ec01b1142229c07b865906ca11f4aff41d181ee19a400d86d911c623b41618875236a074446e872306ba006c03d807f16991c8e00d88ed058621d48f294b711411b6636c80f70c6a0d8cb0d8723106203dc48593fb12291b6607b8635007e00f436c8b7f06c6389cb0d8349122a246c394817f2b9e246236cc0f70c6a0d8ca0b961b06921f5448641d1803603dc2d681d08d8b394c71341d196fe237a07bc0f703a222ca1abc6631a410b9e1a7888283a303dc00d879f11d903de386801b06ae1b1441082950c9603dc36c879f11c503de41088310086163c01f80f7114a231440c839b1f3a0b4c89040f79042010c2c7801b01ee1e7c47d40f7858621ec402852d007e010c40c839b05ce25440e88f9d224216d4a47870501ee5b9a410c9351176208436589ba9177221c3e4873d058622ec5bf801b11c61f4448648bb910e1cf45bf8e530e264c8c29292e4904322b41b18820915b006c473482180365c5447347d186c64f8a362c8cf00361e7c481435786ae1b140b18cae8e5300fc01e853303111b1600d83571206)))) (q (q (ReplayFast.packedGroup 6 0xb6c00089be800b486cb244001937201844d48001000a257402f899b141a263202fc00512ba017c2a2939280bf151416486d30ada00ec26a84e7131a264c234939d10021d2c15c82b71266243c37183690c15001600296811335001635f85471326139c370870080030b2403089b913521974369856d00be019444c841312ba0e944d986352512222c41e882f082e16d42cf89dd0602110c3fa87fd0f5600049c4898c80030014000805f00c60fe4421825f0542090ca7544178da6226432e841312ba0e944d9928911121afc6728933131a4e244cd94d913260ae4b7043a58d7e179c68583a5123a13c43824413882626ccaf985e70c8e24cc69e88ab11ca0d9439888870f9216ca209d289110e1cf4161898c85ef14f42b1429b8dc61c0435387051be2254c054856480c30b2416d82f70c7a0a6c5328a091066202403084a113c9018631e82db14ca282441988090fe620ac41480350076279429684170826181c030429b85ee0b2424885830c7a282441987f30a6220244158829006a00ec2a5841708260fcc3038061138e0a6c4e5406180be01840328063007600dca3c849309c21a4c40a87fb2a6a11242db859c8a97149429689c71396139c37092450a96536cb01855c8b0718f45048833101212844c64531806a00ec1fa852b082d128601d80370a5a5d42248c6d305b6160c4ab863d007200ec2c288331012124429889ec892327b431e803b0072161401a88dd143a153441588290e0a16d442a83b10cba20cc40491b5007600dc1b0885f0e62281424d84a10921160e16d803913da4fd441588331052202429887050b6a1b8c38086a70cba167c0f488968a6300ec01b84d509ce12442348a0485ef0b2416d8531137e00ec01b863b141220cc40482f70b1a1c942c1874d09aa139c248846708d24e6c4f9474d8c76282429e882b10524da42bd82c90e9a1c142fb822911ca1c142da91d312661b8c71887008e9b11442b347258c76282429e88350f4215ec475872513c2281c4584725913622ec376c4510172211449284f109de17c4347458d8c76282441988090b1a258c2c1853312d5163631d8a091066202401d803712c6160c4b5854d0ac21354248846716ad160e2948a1a85ef18ec50487e110f60b242c182f70b1a4dcc4bf458d8c7628243f08851105616dc2c645838592160c2db93a11365160e9d0863b14121f84428882b236a284c1a486ed113a4a742a28583054e0aa449288788ddb0d242c6c6570ce60a4c2c1d1b524ea0d741bb453b807200dc1a689f68a630b2416d8a650c76282441a87a111a20b6c5328035007208d41a7825885b700d401c803b23e622dc52182db130614ec3f6925d124e0d2446891c10c7e20d411a96b285b747cc45b8a43006e160c50c85310f72249c4688aed2df211e416d4583916e290c01a803911ba279216dc2b70e990b2650b8a5b05b6284429c83592e92294c01d82c9147234ac52b94af0fc2214441591b50c66170432c85890ce60d8c149961911fd0b6e50b8a5b05b6276c2938a29266e25e216dc9db143e24842c68a390ad6285c52d87ef12f2150432882b7007200ec01b846b2d52201c400880b12ca1d2c3da858305ba0b6c1a486ed0e4a295a2c6ca1714b61fbc4bc8541143e248415b8039006e16341a489db08d65aa43d982dc8fdf00d401d83f51196105c3f7880514425aa44ed4a2188d6276a465c6451195287e50b8a5b06b63b444bc8035007247d451c88dd13b5286e23596a8942f232c1a788cb0c8600d401c941110fa4ba411a8258942718ec9778d5f14112836294846b2d52201c3f88035007619049f94a09807200ec2c24a07806a00e457749f585fa5ab2368c0d70426313c36849ef8eca2292106c2d1291d019e105820d011a00bc1e040198032019a4f3c0192dc5278e00c8e1e93bf0064b9b49d580324ad24ddc019253526d600c9266935f006456249ab803232d2347c0190d1d268e00c96e4933b006491d4995803253424c7c01922210b0600c82c093130064b1749858032591a4c0c0192395114e00c845292f70064b1642bf80320afa4bac01913bd25be00c963092db006496741678032059a054c0190151259e00c94f492b30064a7449558032503a23ac01908e9252e00c933492870064988493580324c5a497c019262924a600c92ea924b00646c54873803221ca48ec019255d246e00c9264923300649304871803221c248ac019240500c600c8030811f00640474587827e161a488c213043e4312486ced90496427a123c363048d219eb0a94b910cd16ae2d584c8921700641f692a8920f04f40904903884a551a32dc63f299d095e32d82569143013445048fb8c86261203dc2b700f523d606a961091e30d3456343038daa0c0a1fbc2cb07ed23b632c92c48db7011c36d48e7846a28ba1c5c6210715238e154969a91bf15d461248dd8c7a52fa452c1391149235e0798e5a91a70f2c6fc45a784ee169a467c0cf2a4d233607d96f0918b03eca5442eb81f60baa178c0fb05e10bb607d82ec917f149ca6142578c72095a45dc64b144122e63699240835305840d448b38d9658a2456cbcd075922a61c29578914f5abcb0648a581e2044203ec40b2baa1d4c0588007002201f2450c0dd1c51227e20586c491231cf43e482b72946180c19f47258d7a1c92441c48b01e2) (ReplayFast.packedGroup 6 0xf74a8a47298efa4e12377c7610e510e760a0809f0dde1d9400587dd0739287e0a092d68e77012401b873b143b1dac27a849710b1286e1f184bf029e13ea50cc36106c62c6a50bc4092a85284e1e995849423185431284329413583ca4888d285c703ec17186ba940f0134025902a940b281487582192121281610d821f2105084e5028a070442084c8644a07940a42fc10b90ec940b0854111821f218127de865821321dd27ce0df922693db517c05d49e5828e57aa4f0c14f1355276e11196ce84ef09dc4eac227040927361b18b0a939746c4b119379005e53f2473c9cd11cd003e130800e938f271c4e58eed08123b8a4e5c40b081a46124e3d17d1dd2103c8cd490d8436087c843407d87a601f201ec03d264a243248dc12d02a523fe27788fe871f013ca16809912360e3c01849b989ce49b24d9c5bb170d26be29493d5246e4d22173c23505cd26a643a91e50b66058c68982591945267632c8992933703ecb934993846a0d3c8f0498d809e27523ebc37f0fae1f6ca3583b4930707040ef47e181f20f641a982cb0fc125fe11180370286519a4bcc1450292052c7b0496b81d20f9cab9496387a65a9c22143ef87de117a4aec2772639255e2c59068926703c4a8549278112422a490c1d3260e49ac9fa490fa142444c1698f9491ff13c44a58598882b1fc420a48eba0b2103c75b48e58286051c7a845f78bee2b7a46ec6d70da61b5460348c785722dda403c0e3011d1c9e7c58f6f1eb63df420b8f548d87162ca5e469d8cd61a7436182d31f4a10347d446c3a2661034895469da162103485a466b9d4a3b541698ec084b30d6412c463181c60de2305c05100a60c2a21cc0530452023a12ccd2d0c1647d412c91f319f50966335860b08721c9c46386bd0e3e18c40e9834b046a52dc01f87cd0dbe259497491c127ea09642038bff197d19ae30586bd07862b7a305c66b118e10e4a5b87cd046a1c9c35e91f50c160f0c4b283f50d3a1b0c64e469d998e332c32c89388cd747cc55e44398cd610e4542466b887219ac35e87210a7e2eda335c4390d7a1c84305866b0a7e2f12335c727087247d435e866b07862f02335c4390d7a19ac1e18ba88cd715ac11a84390d7a1c7c31887210a4a11ac1cd866b100e123426a8ad90a7e2df415c869c90ab52f438247278d7a0f0c35e932d1861070e0e181e48bef151c56b45e183220dda25acbb70a8e2ec221cc6bd0e3e186c30c861323ea1c84305853f118a12d417593d929620ba415e93b726be4b4c0b7811b02f213d41bd88bd045e4b4421c899d122a038c05544b58d7a1c8429f91f50c161c9c176811b06f612d496987050dc2178427a44b5a3ea1af43938855005e0dec1159069118a34b438f86150c26182c38485f729360fc423d84b5087117de8fa837b0456182c9e085f70bc3178446847278d5e0af439392d291b3093c2be801a91a3021c04682b091973fec805866f202523268308ebb2ac63c52463c35d06e9230e01d8039006a3af2458c36306c22c72451d4052d41227681e901905a63d8a44dc1a11a22032243cc08d011213d2379cf9905a6445a197c36306c229b200dc01b06d22a84575816315f247cc00d832f0dae0da4550432f95f62b2c00d835d065e2a8415c823115c20dac53d927d110e1cf41618ab12d022baa197c36900350a861a68abe8037006c57d889d15f22b2c19788a311361b2c46188c7069a0b343898a7b10fa21ec41788272e7a5a3c57b93d70cb221e4379943306021bc418f80df05420f649ac489d80362bec1978aeb11464ea41bc889d151e0a4c464871310ea47943e88a7b26020a9c1548af7124a1964a029432865f006c57d832f15c214a45654331aa22067a197caeb00362bec197968115610cbe2968aca80370d64575801b266e2ac200dcacb00362be43658aeb0a7e22c457083f508d6149c46597490a062bdc74291530c62196419783312995232e293916a91632aac575401b80362baa451caa111462bec44e8abe91570af40f048a3914647cc57548a39542058c57c489d869a226e9d48a8e913308e41b18342912310044d748798b6a16eca318af490ab23640f04835acc6222a1afc35f00f520ce1a78a8a90570d549a14829ad7a2962250c4a11be1202e32e865927850e261f5838907552026290810302391ff607996268fe71e5c17582bd04091fbe0788e5a8fdb04fc1e7849f09bd06ce17d81b31a9e241a3f0c13f09c2363424147b981b255b23dac34d1121181e30386052e951ece2b986bf0d751e5e15d82ea801f084c3ca87590182003400787968f570544ab847a185f6049a3a6c0f9093a048a392c36327f91bde35f86fe87c30f84ade460b86b253922f0c36b06e916de32e93028b3f052ca9e459d87ea2ff429594e28b1b123c08682ec8b0b076c9394583844a5ad22a5c6f7058114c68ea9560813b027405d41fb83f617846b844a192a6247211fc3ef08c9031e1b681332362080c33393eb077a0b04063823e89270a5cb2b44918056077a20bc2fd2a71104e01a8039007600dc7ba8e9d08563dca031c00106920d5420b80630826228a031c0350072190c031441786b228c2209d6e90a75018e11a80630e290fe62f38684874b0fd493442dba17a42b42cd907a848703a422f406587ce117a031d61d04b1018629f89c080bf039c15840018592)) (q (ReplayFast.packedGroup 6 0x6ac0a38f888eb73dac75c8f131f7a1d6c42c4b1982120a5c5b38b189ee30f44949475b8eda1dc495f875b016702cc14b97169ecf3b2ca1d8f2c8cdb0d641b583690cda2af274dd1891d3643da7b0c2fb05f23f1a5b3cb5b0a522d9a58cc7bb16313af675e8f509ea750ec7a74b1d843e27f2336c2970cda2d9c4c98b1c9ea33c54a1d8eba9e5f44047fd903b1f0203cc06e9222981b30343c24f2b87e21be427c4edf85a642ea72fce5f1e9519469b583e90ca25a7a632cedf23323bac2059182983b307480a821b20610b06160938098c331846324ee79932151c64748eb828e04ec7e8484f91d6213a767cecf081a103c88d4edf9e563b7c2048ee69e57103420791789e53184c30d828a9d6b55249c0830c91d73ad447548578c72094442b86729e4f051c09d8fce9e1b08ac7864f2182823e2278bc22b2a924e0444b4f11a4aa19d2319c6330c72006a786c8ab03cd3966702907098cb39646324f03985e14a461c4f018dee1bec1aa80048def171c37b9649005a0eaa77fc0d501613bf68c4840b1de13bce10d821520f5294eb2d94570ded28c65188a52919323248354ee18ab6116a702ce051fcd3b561eb83d122ed3b460a081471f153b261f684309d6b10342048eb49d8308e459f4ebd9d7641c4206906a9d6f0eb49498b4d0796398274bc0cf01aa3a5a021c1090086006a558d0f31f96430c5588f808087010c8d54ea582e20dd2007d03b1e2a3a847df800f205d3a7637b8e9c9a0319349498d751a013a868258fbf05fa40ba74ec4310756171c01696489d3719bc8be4651886219449b5843507f60eaa749ca6d1bda232c7298e91835648843624a07940e3aea01fc03f1a2524d635186b70d6a24d2747d67f1aa13a2e915810a9463036c5184e858276051c7e94a579fd23f2c3378fe29477295c51d4e77870628bc08e4e298a8638a2721ce772832390a73bd06b20163e9c52d8e329cbf50ec77647218d7a1c821ccc0e70731375695f8dd49ca73b34778866f1dd1390e4658ded1c6638f67c08faf0cde3e9a702c13b1dda2ffc7a54c9399263812714ce571c3f387c8cd435b8d7a0d6c0024e1fa20e19bc8d54e17a20e3e0424590f69c2b4a540ad4e059dd22ffc7a24d3f84b2150a248d0af1a7e3e8a162c2c5045a12426fccf0b17fe3ac26fbc0e3073137d6a8881808bcb17940474deda40240ea16fc2df2701360e09e8d829b5358146c34d8d9b0e05e45084d8b80923f7a51cc1a5034603240a78a389b0f1854312842e886f1854312843691570bb445582e882171adc35a810a81fb03f49434d8385fa003a519c049146535d63268d43252535c61f4964e8107021c04184f8981b0f341ed90fa97e3053c5104b7f96fe303483e821d21d9266e4cd8bf09ad308bc4034d5f828e48b2179c22b28a60bcca1841d590b60752630c5c10b76318256cca6115b11ece31994ad26dd1bce37990a2858b070c16287b296070d345814d5982824a4a6a1c3d707a245c26a0c141028e3e1269fc2d3225134ce0998c7a9a4334847b340419ebe01048184d2d8ea6566a695cf7f21d20b4c84042a58c6a18e415245358a6a006a694d3e72cca3472690d04105a640724fec14713f9341e026804b008e3c82661c037007600d47504bf183be514c5f84a6d94da330a680d18b079645ea519c04d14652b6656c8f51027a3d825bfcc0d16fd332e33485750be65182536c0db14d9330e53680df01ae3ada65fc037007200d474e4b29965240c257dcafb0436088c85b49a98036344c5e08c171352472265ac2fb05fe431a649c13b028e3f3248cc0972d61042e085891898f715dc96d4c6f87da51ea627c0dd009204ecaca8e1496170124585464d81ba06b43bf87810e8e22843264b4d807603745a64b1b80922c6a52bc0db14ad0b0603b82c0947728ec52b4a6182822982612c13b236606aa60ec219043e405a51dc0df147530361108219043e2f348494c07a43a4b2cab04bff81264874b66877d052e4c62594ceb320663edc81c903715de3c3401a813d07ae2ca25bfcbcd16fd070e0e181e517e315e435d4bcd841e54041094b7f8436088c8424b4d87a64a4a3b3c21b05a61d9a594c74701261d4caa64b1b809a012c7e24b0b8096011c77f4af995f2412410e901695f7424410e913495f3086c111902295df01245774af780a6089c0474af5a1fa125c9bc482b90561abc9db4aef808e3bf23eec2230fb92bb64bc8c1c95d7036406e8eba95c3024cb064a5b81ba296a56cc143028204e47dc4acb9e023cbc7938f171e520f5c1894ac781ba4402403c04f100d2b167fd8ecd113e43da503d04b20c2281c7f7906b0286284a558c2ff18dd2a86884849d1f950ca617e8328951f2a3c8cf83d123192a3e1ed83cd232929ee798943b1d9929b653680d501ba3b22536ceb301b240d2529ca531e1a03347594a6794ce29b406c80d31d1d29b675b80cd1e21299e06a80dd019e3a4a532c6e30b8d29860a3813b1ea5297602780e1011d296e0678f4494af5074a0c8f2a94a703540678e90949b3a7ca1d8ef2948b18d4b794a4391ba1cc246dc6350c72236a51fc6170c5210d2472c13d11c91d9e0a18767065928ee0688f109473009409a4a33808e3c0a518c0d101ae3a3a517c0250175049607881248b0f01242c34a29809a385a08bc141022d288608281348fbb) (q (ReplayFast.packedGroup 6 0x3aec7f78bff1f7d019e7b7904b1f7e409475082d32d59002e0058aed08c6002c007817d00ce12dc260814f02f6286cb7f84fd011a38f40ba866f0e121c6c9a0899b1c7a37b40a08a6d1ca63a4c74d840b05c119be6f6814102ea232c0798e53012a29b42a184ff1d263a6c0ad840b0ef2467c896897f2319118e007817d08c6002c50d800f02f6101424b873b1bd9118e007817d00cf003c0ba8a6d14ad002e275800f0cd2118c25f800b1bda116c3348ded20421014210806720ae3aec83a906520c23c543eb8d2c80cf019c6f643b7809a1d0c03887d90fd20eda005c6690cde002c22d47db9ea63bc23b4cee528763d0a005c66909d6003c3379021080a118c0058f7314f5002e0bd8421198612fc276800b1de23ebc8ca9189028201341e59533041e0a6414e898d0ed23d3a394d2bf0e51002e210817b080a05d400543b786fe51ac1db400b99863b4411084bf1daa036c276958b1daa402477291770d8a170c3a9804b001601643ed90db131a319c11290ac8cdf118c25f800f02f613ac24b8a6102fa2a3c71e8141006e29b439d8ac70cde43f402681ad25261dec2df9588958f467c8ca8efd074e06b41be877b0fc655aa337ca8f0cdd2986202817d0e772a3c71e8141006e394c536873b0cde3034880473ba33e55448ca466f844219bcac5918c88c7003c0ba800f02f613b4275849714c23efc3348ded20421cec7598feb1ebe21643b692bf08c631bcab6473b9fde3aec06b86011d763dbc83a8859027208843b687710e7628a495f83d720ca55b4ae3906094c319a45638a6108c7032c2314a61801e05ec33484eb158e40845304c938ef61df43b592bf2892048a563ca5701b62b1a530c49714c23ab4ab48eb094c3298424b9569027606ac3bd876b10b23d6a530c6691f6a29847488c6f880a116a52bcded092e232cab48a5697ff216472a956c96cf1dec3be876b257e2d9c3628fb110b23d625b3ceaf1d562ca607c950a8f8f2f1c3e38d169633274c743443d887a4a4a576c66927a1274e4dd8e5680fb036403e48a781ba229a2d5c6590b5523f60a08c0685830aec160485782822bb2031c6eb00c51d360a4874c8f4304ec3d044938c72124a3adc21128851d261ed8d42824b04e4092472da6ea48ca08ac03702291aee10b872c8b8703543a445bd8cae49da1adceb104963fca14ad2930b8616f46874101a10e0a543ad40678cd23dca021c19706f1003e007817702020d6c35d8067243e125c1a4804306f20dac1b48b2910ad010e8388fab2022387c0218ed101e657c40d5814f0ef65a0c7f34857a6463cba35dc00f0d76019c6378a3b10ae41c45b3877b259223f242bc06718de23241b586591be20d6c90f84ed09d6003c05683491cae274c05c808f041e042451d805917fe2c6476881ab220238648778f8101ea00dc9d6885698df13ac007866928f52ffe58c903a91fb4044a0d8f4a8def01340238f4086b7003c0bb800f06b61aee2cc951086b74dac12c80670cd25a149e893231c850b867d38e73225a42cc07a937e8203003c3348c6e8087036c06e90fe801f0404033921f06b2395c743810100ce487c1ac8e57001e41c45368e2917fe0544af886e107e20b847938043192606b43be92bf1dda40444e3956c80870544af886e109663a2402142e586aa48c2081c04d1b1504060078bff02a210c451f83e928fa13f43708f0080871bec702400f8cd2116c3348f7317fe125c033921f06b60fb40a884fd0dc237141aa964902060404015837906d648c46f8866928da196410281df001e1944a4d400f82a213f437583490dfe1afc37b8a31001e010c742933c85c348c425b80fb05ca0b8435d8e8911fa0422702d49b05c20012328ca311b3e38dc70e813d0ca11c567c9871486b70fb4384815109fa1b841ad8dc5ac0a10da6a6c6bf0bda1bfa4e9c9d3146e14a45054c93a71a55d42694bff80ce0602464c19f097a0692033c06703220de2441cfad1dbe44e2328cd4d1ba62ffc6b1406782c205c40338dc5149a1942336c3f719451946518866927a219440b684971eea069c44188c90cda324a6e2ca4d02da28c456c8dc520e23bb47a58bff220d37160b680670cd24f4424b83491cae10c41f484fd1eea069c441883706d62ca632c8b188a633bb47d58f4b0a623f9a2fdd1371fce17ec87145318a622162033c067149b06341bc406780ce13b4275816d092e37c41bc836b02e2196456c82590dd60d2444180ed1476003c58c84391c3d220e7e58ecd1f0240ec4998d4f11e91e0e0d587830ef6087c9648ed72e2e3ce217dd0f31f960bec877475b9f960c747c040678cd2118c1bc836b0cb205b40c68ad9032a37c43ad845b1b8a032ca3684eb28f61bac24b83491106003c2d28066910719646e2840501961b8424b84d308e62ca4abd888316323962441cf67149a43f47e5888321ed2ca632c8ad91b8a1bac2eb820b001f003c7028acba1863f2c2fd90ee8eb705b41a48f750dc21bfc35f80fb0d4a19a422d8dc5080a118c065946d09d651ec24b8df106f206341b581e715b2134c32c91b715962ca458c875a965319640d5877d0ec23dda565cad9159648545944acb83561dec3be87810ed64afc565959b1d5224cc74f4f779eee381658c8e049eef421c70b90ef2ba23e027bac19506f13dce072846296ff2f345bf4b67a6fe) (ReplayFast.packedGroup 6 0x70c0bb8171021610f41b78cec803313ac01f947d0c3a1ad430a84ed0dc233142a589e300321a2c1d58e7b07420de403384d2801f150c0078455087a173c37f41c3817210da059c5510165002e01f86e1001615cc35a86b10d460d549f881c31bdd00fe4d383fb007e13b4275891c8bbf4a9cad5454b86de590c48e453187e61432285d1912942438a25dc54b061d116e369936125390ffe618839b193903b632585e7136a115405c80ec8757192c22a80b9278a1a2a19ac2b9056e2dea16fd1c50e49059631d801a807f0d5412c86e109d605941fd868d104a16d437d82df06f20d7401f833517522b24b508cc6866b0d541a483ab066a2aba1d5c643046a12ec2968c1f11e22f0201fcc5f178e2bcc322803e866b307c00d42df904a187c34683550c961a2c310833507120eac6f88c7a82cb059422d83ff0c3e1b84275845d010a0b7c63c835506922af425d852d269221d48f28b9d0a5a23ec4a887d1182e4c045b144bb9716316415b81d325e247942d987d117c24c04597448190fa177c3fc42df830e1afc2c782df271d059627686e109d60fec22a81650879118e2f395c9136910f6325923506aa0ffc21e8d3d08c62d6c5058cbb15be33f45db83630fa2023c321856d0da60adc03d87cd0f9635344b2885d19f612048e04463957a190c63c8529167e2e741b1807a887b269c4da43ff84b232921fdc00b19410fde15b8a4a876f0eb41c88e091b9a39c46a4958f1b350b867748e7320d63e9c896879d2165002e1ac800a81db03b421a4299ab3650fcb8b4295809e37da098c3ff019103b61fd9686816711c4b92400b801602cc0768131285a19a42d38295097a064c2a885431cae3f9c83891372022438c3918416852b03b4098800b06de50dc1aa86690b4e125cb24829503460c2c56c817502c2395c1fb85fa852b002c1b7943706aa5924a168631009e12dc0a78133031606042a197390192252c275866c826303b4005836f0692125c464816102e205d40b68131097a395c2984131834e04cc55e961717d903b600580ed0cd2169c09883e309d6002c1b78295097a0c2c336429580160dbc923866c8263002c1b780ed0cd2169c318804f0262064c0c5970506160a62098c00b01660dbc0768355026212f425d86690016169c1b7830b009e0a54a888299929613b433642958016101414a815102f635a474e84fc852b19a42d3849715b20a54575872708c64dfc3bd877d0ed64afc3844295a0d62d9c39181aa826318c402781a30982053c099894b1ad2201c064822b005213f46a6965b116218ac4d440ed816603b41f4800b06de23240b881750861040631086132e0503b607684bd080a002c1b780b3092e0a7c0cf8ad902e205d4533810103563af2091c63524b634ba076c0ed00160dbc0d340ed8166002c1b784c1029e01444a584bf06aa10141a48133034a05c40ba816d14ce13f4076808f15ee083ca7f822f045635346838cbf1d7a1f6c768829481db10c425b8ce3080a03b421a83fb0cb2142cb2d937d1cbe2cfc08488b10f8e18e417340ed947e51c421884b719c6101432792f5197e021453384c1097e12dc285965b005e34cc10293710df6341c75e8e5f0fb62a3c768942b0b7e4a4a059c66927fe002a033c0510262065c497400f866a150a005c00f0016019c0ba8057092e36b46e895691b39019e005806728d2003c33483ad0076581424b962b02f6116c2028e1b1d1a37446bf8e6b01b636ac76a8141076d019e00781750cd2003c005891f07e2547c21c85730c3a56ec0bd817d1c6a382c6f78dad1afe55543af400b801e05d4007817d0016019c05983f1001e2f5c076855102460a62076c06706f20dac28580b3001e0684076829924be100c064429986b2150a076c00b00ce0fc40598bd7024502ce005968b00cf003c0be800f02ea019c021800f00ce05ec0598601053212fc028800b09da0fc43348ee101da10e4047820f0bda52ec5038f6e8167019c02180b2853b448c7cf82d3215102ce14c8067097e003c0bd8051001613b41f886691dc203b421c808f1a0e083c2f6822d29763b4465f8a3105c210f40594299880a1f5c7a887d700ce12fc007817b001613b41f88a31080a014439d842101673b4453d80b3053a0a643c140b3998601640d592930efa4afc3dc83cb1e7e02cc771473b9da2101429280ed0e761da421c808f0ef208b42098ed100b228c472682e08faf010c03347b9a01255b47724779843e27da39dcffb0e53564c7664067801e05d4033471b9a9e24ca059c77b0efa4b2495f80b28cdf3c548358fef20c228248324651845a0b7a091c40515b2125c091903b1d76035c231412382463f2c162cecd2e823fea091c0db058a048c0d542c581b63d547da8ead0e5255b2091c77b0ed621640918c9301f23a62033c067001504063bd877d0ed64afc080959b19263c1a080cea710b23ab2033c00f02f605f429282591be20d541bc836b06ba019c1528b9d1d8223c4652406795b21bec27686e10dd6125c202866f00ce28c432881a108c606ac259877d058a4afc0808df90d8a55a4756406795b20fc4072898d087208b40338acb01b61c9c0d5877b0efa1dac95f88591f6a55b4756466f94da19bc23181ab0ef61df43b592bf0e123d546498ea68e1321647da87b91d5919be5368fe320d655a480544639ede)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x398a671c02f074d338690883c08deb1b2ca6486f4999b04b40cf4cc787b60f4c8c44cbb8436088c85e4cb581ba5652655c85f122a1c1257ecc472a762f22066ce97019a3aea552ce8f1b69268e15689a284d319841344033954a29f40198afc993b139c97c4c7b80164be24d1c05113462652637c4d118dd19b62b0866c98df1a2c346866326611696111821d2111081e2d2820698cf32d47b08fce98bb31740a38f2098bb41140a18f6a81a303447ff4c238d961b5c6114955899601544aa40d19f663c247fc80d11fe9308e3698c2298b30f2c1e7917e977b552460b45df8bbe2ef260bcf13205a3ef482280d1206d303601b80391eb9300e072920492f304cc1b481a6897704cc37484ba90af0f641e9905a8bcb215c4bc85e497ff1ba45ff4a939526058c5404131826210ca2f2d0430286051c7b444eb89da13ac04745e38bc617925ffc133281a492a5bdc1491bf92c860b18b209273154c49c45df82c62dea0dec73f03790c1e1b185df060d216e1e692bc90730b4c75143f98c8e0fe23b4c46d0ed11ede64b854719190d9659e854716750c160f783650cba15b415a86d517fe216c41c87b7094a0c122cec1550b392ffe3308365056a4ec48b2443588a2192c21a4be58cb22d8a5ebcc0302c633a254bcab502c62a5a5e6cac102c62a623d9c5c10f65116e2b6845a97534d94b524b678daa0b7a5b1c6d50a8e1e1a26ec4dd19f12d6e6948d269443069c51081a4969f058c5f44b4ba852340a250c4a11be20da427884ef0c1624721cac39519c12c96592816316e91e9e3d38cb296631b2cb8a4b2f9686058c58b41d5856e0752124c24919552bb60b18bf2959715349ca439f88da0e7a237c56f08de2172564c6af0e012b1e4b985148f27179c3824403880610043c98030953f453c7ea849d22a92a3e15b897289431b8c1b487010e0a182c35385ef0941199633282ab2abd29ee97787110c86006a522c5bb148929b61b18c5d1131298636e82b910b90b7e1b182df2385295e39291c51191286e47e8ed893ef44544fb8fd88977590c25d48df9c5e35747098d9901a2237a508c8b122d927de17e90d281a303446c149a98c3218843424939948e454248cc0fb05da244635786fe91e31a9435686fe819b3a5c0668f148fa70eb41c88a108ea341147b582d3203d093606b821f049917ae2f585e9011d19ee10c821f1222552484745f787ce4e32126c24d0ea21f7a21cc3eb087109be15d82ec838b071413782408a3f03ac341823e828b05140884505acd2009caf744778cf623c21c5c0e7013900fe01f837184b2042665182cb18f100fe01f8a470bee0422193c1a503420da407e403f943600fc8aa4109830a060c50d95fb29660dc407e403f8bee060c50d84c3058e00fc375810920de46848998149035e1dec3bf876b0f820c9c19682f5042a088c07e90e1234e481c48c4109943617dc0c284c3007e295c1c581830232395c08480b7046a0d3c6788cff1a321b5432c87d306661414398888b2e3624e42b68d132856175c4c0438b8a3e1474afd87d7080611dca5280bb20d20e2ca7746018ff65a722fbc161148e286c8aa81550bee298430082c702c2286c01f86eb02be1f4c83791a1226606bc0a4877f0f820c9c19682f5042a088c10d90e1234e42d490391ff26f641a23e9c03f118a04241a787d3023626a460d836927b25b641bb946520d206fc054898e93530ae44d447d38fa627da300ca57007e4dcc3004a618bee0b1c0b08a1b1cae454483791a1007e05243759133035e1dfc3e0832d064e085410f822304360bd48709105234e42d48ff94b522d20aa42f18af694af20ac382837b1103046c2f7891c8bef05840aa84c314ae12d42fb82b7046a0d149538881239235f252bc4c31436455251fc49b079e1382505c361153d0dc60c2836906e2282a518c63b2de9286e2a9899b143619b40c2837b2b6e14848e884032cd1286e2a983691336061450583fd06e3100cb3483709417060c2908b4f200a2022504c34f0035281eba3879693530d844d449f795e608d468c8c1b0cb221924d4ccff060633c2261c4c3069a4aaa261cbc7069e2a3201fd323098600fa4cdc1610aa5106615b8418885b10b48ac4919a01e46847f288cb231d1aa635486b3061d23c63408708919703e4aa048c986c6476a1c5c6df07151fe637186d88fd3033cb5847dd82961f723edc8d128fd059632181648faf0baca5886b9112214823e3c68306f51ee6639816317c91e0e1a6834f15051de60e88b308ed3196490785148ebf11a436a856b05724d8239dc1610a411c9e08e89428d2f022c34b41c1838208ac9e54723819e2462384c0e90139118e2f7846281db17bc07646318c321884345462b875a0e446f78e0b2a765adca9b46138c3a1854bad86848c034c8c01f95f51c4e2d2a2fdcfe11fd2166c7e445eda32646b42cd90e48b9f190c11a84188b033c1c1308fc88a970f341e9917288ab115481b80d71d71115606d80d51d9510f65e68afa87f7160468643ab82a25bfa0fbc3ed2b79070e1f48ec881670eb41eb83cb1cd1019e09981f7061500fe9918ccc80331ba4b87400b84b2002a007c295131a1a2a005c03f0c4a02cc27586e109da00fc35186150c4a51f4005800f2a46125c00c84bd00ae019c72b8e031b8e365c61282fd1c59019ea3e84370e82) (ReplayFast.packedGroup 6 0x4afc0f9810b18da084c6c4804b1a6a37cc3ef8da28217185430e8689001e15cc2ba923116fe0edc5ad834d179101f646c807d0215274e00783ad0722524c4e4c627188d0bbe007861d0ae618542ba868b0be501f646c800f0c3a185417794a706aa24d46a48d4f001e0eb42b985752eb617cc1f286692a46011c4af8dc11a62350c6be807c92bf0eb41c8801500e237744f28e22926b1a1457e42ef91b215cc2bc835503ca003c30e85730c2a15d434585f3122d045635b82ef13d20452313c00f0ae615d4669862691b314f40be817902e615cc2ba857911b2581ca16837510a6354c37748e799aa239c569492b875a00ec6e88d5d13fd244e1d6803b13fd237e6308c6280e301c46be81b50f021fec2258a0080e30eb401d807125261ffc2258dc08c4f003c2b9857519ad02ae312862713be066405548d9801e18742b986150aea1a2c2f99469281121a61a7895e8eb724ac4b446d1890a3a022c3c4850b0d1ac64e483ac89db02cc5a48d271b6e1d6c6d8444d875a376c2be8e44886f2d24949428d875a391469c8da507ae170a0f9c3ad1c7e34e444f8da48217278c0bf40b78436357a007c00f03e61adcb6380b72cde007cb2481f31ada003c6b38913016f07cc35586a30dfe3884007828d2d9202dc1d683911b0e1854351871f163102de0f986ab0d461bfc7109427001e185438f966f075a0e44312843729f610cc4f3949d029e02dc0b9810a886f07cc6b6828d0d561a8c37f8e21001e185438f966f0aea15e42bb843709da05442a193d302ce24d221bc1f30d561a8c37f966f07e22474a13428d83e61aac35186ff2cde0fc4a1384f112390a2e1d685731c923a346a588d91bdd07ce007837a80630eb401d8868801f0eb41c886b1051600c435586a30dfe59bc005800f051605441f884f4801f59bc1458151001e1aac35181f31c420b5c2e388c083e715d42bb966f00164f4c21b86b10516054435586a3001e13bc14a81f31aa205b431386250156277c02b8047294e349ca1c96df051910de1d683cb07a63982146c3ad00763574949428b801e1ac4b3786ab0d460a2c6d48e210dfd0a2e358966f00160a2c8c3861524262c62145c6ab0d461bfcb37800f03e61ac40c084f10d561a8c27782950aea15dc00593d3008e529c1d6803b1c42158c6a88a67031e247ca1c96df1aba3ada0f9c4ef09e21aac3518399003a59a2018c177086d003e018966f0016003c0f9828a806359bc358828b07da003c005918709ea053c01883ad072210dc0b88741021500c6b37800b001e1ac48c386152426274c018428b80621ac4007966f075a0e446c3800b04b2461c4e940318d623a1a007c6ab0d461bfcb37800f02da15d42bb800b27a60eb401d95031a5e05dc6bb83552462349ca8495912daa00c46da8dbf1b4234c4b448db307961b42018d509075a00ec94983cb1b2238946d384171bf5003e35586a30dfe1874b378a130ab21ac430a86250d6a146c27784f100161aac31386a32e5e34b401889a50be2003c43980512a424c244b488df0a8e267a018d72f1a5e1adc17785750aee4f4c1d683910c3a189431385730c2a15e4915951f27d25d4c22f844d0e8205c47458031051603bc1468a171aca27a4552848b1611285e00a891f075a00ec94981b507961df46b987610916582a509ca130d62158c30e86150d1659bc005972f27d215d42bb93d32ea634bc06f8d2d06f206541d6803b03362b6475b8dc11aca368450b8dbe9a5b15a46e38e2d1af237a462e801501ea06d2358c17b0d61002e273800a90d3247c94946b18d561a8c37f966f10d2156c005972f02fa05d41f6855b0c4a1ad42b486b11a5a5c945238deb1b9238bc6bd879d1a8934b62ad81f70a6e154a434c86914271aac35186fe923f05040a38d6a90d359bc48f817510d1247e30e85730c2a15d4a53822d0d164f92434d66f10d215d42bb891f00164f4c49ac0470ddd1ac635586b109ea461c0a789348ddf0eb46e88e751bde35fc6d68e3504361bbc12d491f90d259bc1f886ab0d4613c414a817d075a39d46b095631a9521a6b3783f10c3a18543458d2f123e21a400584f490d35c24b3785750aee139c9e9975302fa21a248bc3ad072215cc6964869875a00ec6e88e751afe36b46a581411425011e02388692ea504566e18d651b42350c48b81149a7b0eb42b98d3c9aef00546da80d71a6127fe00a9292939312142458d7681bf00546e080df1b6925a61d6857312d227241cd89fe85171874313959f032e0a2a67dccfb075935461d683911a62213ca1d8d509b130eb401d874325264afc6e08da12b0e34c26c1c54f01f935f66d882111b6535766f782111c1535566dc81491c8134be697967704323762699cd331c56370a023c04d008e35526a7c3ad07a60f547374d4d890a138a6a4d5172a39350e1d683911b7934f66d88db91a6223646e64d33829605246db4d2facee383a503c04b00923622500cdff0422378a373c59b14011616503864701f6281c3cb921906161b9c2c24a279946289c2dc8a2a9a5b5adcaaa801a8f3301e403b886e8eb736cc6c28057075a00eca8487450f325afc3ad4d279a4e36dc09e8d849a4f04ec0a38d8e9a2f19e4a664d13827a051c7df4d0f81f61abc15d94949a1b088c10a821b20f114663858518810f021c9874cfd884e39ea67dc3cb07aa)) (q (ReplayFast.packedGroup 6 0xd3460f424d8b6a2e1a121c965107a218c5ea8d1d15c62bfa109cc2b170a2c9c5ed8c2d186a11a418241f78b6e290c3308b5e83e7058c5f141e597521b3432b924283ab15b42dd81d483c31a9c564401587a600520d9cc9d18f504562a3876882170d3420c40f78cc20c1a07ac13b0365019e1b68066803304cc00c4047827a011a06fc55903ed0366295924f25120fd43498e390a1902ce0a4881880fb0fb4396407181b62c7202bc64305cd011e10a83288063086c3fe401588160364ab792c10895003e00a800f0211005600786ab0d6a005402380310ab2037a018c00f0f3201540288031075a15cc351973f01ea015c228807d12d22f4c038852d07361c745284071803e0074007857312ea27ac2dc89d880af03d4007879900aa014c02883ad0d5618740388b4900ae189c51e84851c0220a202bc0b300ae0eb401d8e7d1b36161c73440f5ae7e003c3cc805500a6014401885751d06380c732930b0dcd011e00780150f32187430a8685008d037e6628dca80fb0154028800f0f325cfc4b48bd300a615d44c3897d03ca13647004047802a00c41d683911b0e014402b800f0f3201540298045007601f402381e108122d246e08d93027635d2023c031075a0e446c3800f0f3239c42048960802b478c00a810b008e01f406f86150c3a1a1c1f6891d0d561adc2ba857902a2053ca5380f72dbe045206fc0310c4a18542ba857701ea338407a85590d5600c400783ad07221ad406f848b1afe0544af384d30e82277a07ac3ed075a03d420782431a9503d600781e1188d00566e8810b008e0e842ac8015001e5c34ba9938b045a083c04485750ae617cc35a86ab075a00ec2b495e70f8e134c1aa9231123e4a4c0da83cb1bc2389407a8d7283c3003c2ba857318c2318cb7c8c68821707cc30e86150d0a01f401883ad0722361c007810b03c2311a0f9c047001e5a5417741e5801e15cc2ba8c3e83c3003c2b9857516b6189c456852d0a523142085c0311375011e0f280310ace078422b8669074233ec30e85730c2a15e40f982130f8e1a1c02396070215084e01885670cd20e8467d861d0c2a084c3438047294e042a109c177006215842b383a119f6003c1d6803b0d561adc710970d2e5e35dc6998d2f26265d4c4898d831b8636fc2c38d8483e733ec018800f075a00ec2b985751b8e399473c8015009a0524949820f0bf25d6474141e58062159c0f0845113c601f4358967d1ba235846bf87cf1b5907861d6807d0da2037e00789c880fb3a1c018c03100fa003c03a807909fa00c403e800f0f32015402885730aea5cfc4fc8a2717a501f6018805500a2003c35586b50a7a01f46628dcb0eb501f629e800f00621e6402a805100f215cc2aa85570c265cfc038896917a628f44568a4880e35cfc007879900aa01442b985751406290452a96f917a500c630a86a300e205ec38f807103c201f400780312e763884007975e806301c40bc86b70d461ad401886ab00e205bc360807d0fa6150a038c0df294e01c40f94115875a00ec6e88e8d1c1618ac00a891f07ae1e24b85407180fa037c0be811480630784038803102f205ec0b78e2106ea0a2c6b688c503c900c60f08071042638842bc857506ea214c5a494a7074202cc023819b0061084e0f094a702fa07ce2b48dd11c6a37bc6bf879d1a95042ea838d33075a00ec1c88dd11c6a3a34b5b80151976174a038c07103e6546a038c1f303c201f408a817902de01c46b688c5125e06741ba4071875a0e4403e81e103e604546c6816f02f201c40079675007634f400a810b097213cc02384bd2872349cb6f843682171adc17584c31c8a1694085403180ae00c42764071801e1adc2b985752d2a17ccb4886692a460f9408a94a7008e05e417584c300e1045600786b7294e0bb408a40719b72005403841f382ea0784a53817b00fa003c99189d10ddd07960ce892e83c30dec0bd80df86f6078403e80df02fa003c48b93a71ab5078603e800f01be0fc49d3886e822b359ca9240df8c3a185408a80df001e15d42b985f30c3a18543e3868a81bf187430a80df022b1a1c4e940df801e18742b986150aea17cc34583a102fa35dc00785750ae617cc6a4861d0c2a1a2c9c5822d041e5c3433483ad007633ecba98e1b2aaa494203ec07d01be0454710855b0aea15e4699837510a62d246e883a119f6011c48940df82f601f408a855b0ae615e406f83a119f6011c156952303c23524495411586f605ec03e855b001e0eb401d861d0c2a352406f84570d0e21bcb8683a1041e08b467d9753015635dc3a3877f06f601f42ad83a119f635240ba81b50229037e2ad89d280fb037c3e9861d00fa003c1d685730c2a15d40f296950d0a3a3473a8d4b115a102c46f41e581be187403e8615290a0dec00785750ae617cc2bc835503ca245a06fc17900fa18540be861d001e1adc2b985790156581cb4a82f1126902ae0be837a80fb236403e817b02de037c0f980ab294e34f2055c1f3002a02aa0f9cd4f001e15cc2ba85f32d2219a4a9183e5294e011c699895f00ae35f46c440719a9e0eb41c88e3b1aaa01c2055cd331a9e159405594392dbe2d245038d88821734f41d683910ae638ec6aa844d12ee0a3206fc07d02f605bc46c853f001e15cc17780df1a6236e46d08ccb1b6a09346db40df9a66037c6a781b50efa) (q (ReplayFast.packedGroup 6 0x14f4299931f02ca1c5c43a91e50942021c5f396011571021e0438213105a0a2a109c08702ca1c5c43d846b11ba151c5118be912622e62091c4a100f5021e19a886904cd01ee03d825f00f614fc3d380650a7a01ec299853f2d1e39b45fb8dbb0dae326c61c8ac30f0e191412692b880f7019403d968f010e0cbc3cf8b2e810f2cbc5e6866100ad01ee03285330a7a1494b47808718ee048c2b285f300f5048e292853d0a660194b47808718ee048c03dc793066a090c03d408780ca14f42928271010e159422c84570be615dc3c995a90e0a16d4109824509ee288a043c5250a7a019413885570a9e021c145caa911f62f6a043c5450dd619a4506882d1c0e1cfc446828b054a021c2ee8958854b0fe4a69865514850a2e1a7832e84e314f4292828b0aca17cc138428b80ca14f4292812304e330ac320827084f30d3c1a68a8684e32ce45f3835f172d048e1aa812284cf2ab400d828b151501ee1008a1900f621a45454245905a13dc504408791ba1e1c33080868487190c3208aac84032cb45ae8a7712a22c32091c82b06f622044ac40879c0e1cfc4468a430b6e182448085d116d1019603280870a7e14cc64d40878a7e021c0328cb0810f0194299853f0a7a149432c8245010e090c100812318724ae4703873f111a48fc8e68cf884870da414d87050dc637c49d4854503c21c042da889704e21a8435f94d703d209e4133865304860e44235881f0a61021e1228369054a153c4bc886102661ba4b4680a10d7211d42658315010e0322152c24506d20194299853d0a7e149415282ef060e2cdc6268c7306c6459a183c65907ea0c1c5f28cf90d964ae43c343078cb249a41b18b5885df311465c83f50b0d0a961b4829b0e0a0dd437193a90a8a1c042da83490d7e099c1528b37189a2d9c5ca42a59c0e13dc4118b6d179e0d8c95391c284cf239c5d7424580ca14fc12282ef0f4e097c29e853f279a0a9461c8bf707ea0d842358ba515860ad411a88a3117232a41338cac85df097c299853d0a7e149495c8c390cb20fd4177926918150bbe32c86d724c5097e29f8c82848b019429f853d1872149429f853d00ca091432c8c830c6e1e9c126cbf7279a1b841fa846b0dae2d1411c92cd1172532c656856b272232a2122cc39048a39b45f28c90848b31146008b5319721b5c2368547264211843924123988a0e9465c40658246019412242018a9e080443042458a66325a0ddc8fb15c9048e03281230375080635c86e902660db4a418306824714cc292836923d221f443a883d236a048c122854f12f2218409986e92d1a028435c847509960c541d881e903fa08042d086c716be0d8c92642458a7a14cc63b8c2f0a4a048c8f48875236a14cc1228c850a4a048c299825f19320934a314245848a33a43d88b54848b1b5492683631679048e1b4870506ea37c42da83490526048a0ddc0650a4a47a443a91b50a6616b45f540658a7a149403281bb048a3104235836905de31242a7869512f2218409986e92d1a2e4405086b9062a05541a6895508fa22640fe8b3285df151c36a837527520d241fb8b90848b0da4122872b2a1e0554b468c8c848b0da41cb8641274a32dc2a3932106ea1cfc1a4887f0e2d06ee03281bb0c6a149429e8c2b0e1e21d48da887d107a1cac1b482450822153c43081330dd20a6c35c93eb186e0bbc61a44118a7a30b2122c3690c6a09142a7869512f2218409986e92d1a028435c847509960c541d881e9040216843bc8b8e848b2cac12283630536162462541bb8a4a1964032853307ea036469b841108d62834a878155058621d48da887d0a8a18d417a836905365a340d181a5025612b41b280c5191e265c28781bb1912322c8d894630bb62452256c36317721a4492644118cb234dc63a839786d221842ce968c860f11d40fe8314848b151406c8c2c81af03f417640658a6614f4292806518fe035c5768cae81af2fcc47d8ab306c211ac36b82b90b4a47ac3db834d277e2e82032c53d0a4a18d421f846b060e019432c851923d246fc43e8545105e159421d867505261662032c36b0dd64ea48f48875236a01942d68bda80cb47a443a928310fa20bc3f8872b0cb2097431a83f501b244bc2a281550aca06940d1843b018a48c441d84110cea19c40328f97012a0e5c06b822116f61e9473f824510850c1e2568b2f23d221d48da87b1060d12b62568b2717b60d8c9cc44ad8c6a0364161854510ea15948da85f30b5a2c5c0e88b78887f19645f389931571097e64c89b3192906ee997887b104e201443e882f10ea19042dd9421284a4f7cb5285bd24de599c25681bb042a136c21f825f26b513de1fa839b09ed17ce1aa882b06f61c1408d80a88b3b119c2ce45a588d6181c3c345878c1e49a227bc8212982151427b457996ee058c5c9457792ce56a4383451997ea23ec560400f801e14622bac00f290d15ce0078d168ad3003c687438b801e0e2a171c00f05c511de007847689db003c38444b9801e5252226c00f13d910de007895c813b003c04e4005801e001220fc00f083d029e00780a68833003c98e4401801e55121f2c00f29f1041e0078106876f003ca4d43ad801e517a1d0c00f24350e46007862e865308e499943078b5a2fd2091c65902450bc632594ec85df59e4a1042e78c36188c342428d805200bc20088708517) (ReplayFast.packedGroup 6 0x28404a819982de3fea09fd03b01ba0284292813b1c323e04078813f1d9a06b4911877b0efa4b243b587612a163364452846905ea1b7415a874b10025584798804f00f6135424683d308161e1209fcf8101e240ec06e80a10a4a38640cc91030aaa442409f96ab2ad254e491184a3094e0ad43a58801091a313c18b90ee827f04fc0504199a076028405a813f82e63fea05ac4d51f0203c406e95692446125c24f84db23710286883903b014212b42ac80b5220643dc2a7937904b643f47c0849f027d02d601d80a1207604ec02491070ab2440c24283d5016a3cc40679559035a4a4c7c0877d0efe12844098ecd09c605ac7fd90ef063654e205ac0a10ab2440c81d811f1c3a064c0728ffb03320d4c7668497093e0264a8890fd033a579433380b5156209fc22640b582ee5862050d03b0276012488391090ac2158c143850f1e62039405090f7007607e47c0815102d605b44c68ecd041e035447a840f25261df41eb83cb257e442c87e80b519a200f20fcc13b1bae044a050c47d0142075e0d7871b1f0102862878f31014204ec883815102d62634766820f006a035447a878103f243f42528a291926075c88541f9a452567c18485db03f1143e09d94990ef64b242878519aac23b32287c13b29321dec3b580cf02d63e04aac88591c2e1294ae190fc895b40ec09d91072202158cb88877d257e1d842568ffb03263cc4ace8ecd02d605c47c090f1098b03c472d90ee895b40ec88080dd2a7212b409d97110ef64b24b0744ad9e62158c08f819d05f50a1e7fd80f92076441c2ac91090a020a1c76688f5012a3852143c559023e3874256828183460684a888281050e0eb2256d03b1ff6441c2ac9109095a03a409d80bb00520244aae943d21f912b624b88411651096e1f3910704b63b34212816b1ff64de487e83cf093e0d4c616852d0a4e4e34b2796f70a424dac675425b829203540cc81ad1ff61dec0c992c90a1d0666883814901aa06b43be84a121ee1dec3b580352b2610140cc8fcb01f255a4aa08af48333096c0a481ad0efe066402c929321de575c486942f221512861ea84852aa50dde8839103094205ac7c084ad1e62033c1bb44ad8326062c8848fcb093a04fa1bbd103220e12840b58f81090e05c4aac8fcb031a0dda250d10302923b3406a81ad0ef64b2425684a122121584262850faac23cc2250c195094113de24b849f09b74de487e44c58efe204c0c58fcb0fda127487e8c93080a0f82256d1030292441c06a81ad0efa4afc880856707b256740598f310326062c55044a1a206441c76680d506ee05b47c084872ab23f2c0c7856118f111ee09d8f8108f64424aac81ad1c2e1dec3b5893308fb125c25288a921f911ee1f6855926fe0d6e50e877a83c700bc0f143359f0205ac766425b87aa0f3c87b90fd070a131211fc23f197a14b4682423f8a564aca0ebc405045e075c87b840f285a3b320ebc405011a08fc0eb857b075d08fe11790ef045a421c044808500ee0234292878d0f1e1d941d785eb047e0cd47c082d304b622947fd818b1f950cd61178089291a00b498f811c847f08bc8778147045a421c01c82292186012c107808522060cd411f910107b203743a241d7845e43bc11690870452430c0db820f011202140eb81d9058e0b4ca168f8106b63b3223ac17706f50d6e1ad824b08720fac0568d69007a40ec86190ef02da051c7fd9231023a3f2c01680ef05fa0e9ca4584050e9e1b121adc439015a409483d80d508ea00f4843816d06b6425420b92311f8511d611788c1252d118638291af19450ede10a821722750e7e2aa807a861b1a0c2b342f18a5a1c6216ace07103a20149f082d52c41094627387050a9e09442f885dd09ce1594383896c84a3139c2a7830c81db283c50a89cf168216da00bc4511372187c22882f104a216d42f885ef08c211d442284f10a7a02e4b4080ed002e008c23d83b705664e8447489371362267c1cf899888c3118423ac2510bce14f445d44618dc609442f384510c3e1bb4028802300a614f442295f70df6596c30583112cbe0aec4d2800506de5972128d5b908c209444e2834f115d0946228853d0ace118432586851a1626a421a8077085e008cb2d81870042077c2b186bf0dfe1b249d4835d039615140568655052622bc128879b236a1cc2230cd0b08a214f42b384f109de2472211c40d2b25106e03581ac8823199c91443f99e4a0bf478343f7869a0d3c53543ef964232ba1d2c1470e450e5e03d856084e3089c138435f86be0d34419435f95d20d2c5df411381e2122c089433587de159a18ac64328225874129430d80a24c12183c3d501650bbe32b8a44854b11c4448925e83ab1b340ea428b8ad617043084271a96a1fca133c6d525be151c236905284bf2db45b985fd16e90936211841b072104fe09f80f110b2121ca25424589ca13a448e41bb83220dd2043c1bb010e019427884ef0aaa0da46f88375048605d40d242438dc60a542d38e308427252c97b41bb8a4a021c032853d0a6606eca8c84e70cb2084c5ee8bfb1a6e2fe2109cbe90e562faa0ddc4e7042631fc0dd86d705720d8447d8ab30f6e1692109cc0917c6304c69d834f1545021e04385dd0e0a021c2ee855b09de13c434741238d4e0c32043c12309e213bc273855b123a1a3c2da837b06920de41ae88250a4a)))) (q (q (ReplayFast.packedGroup 6 0x1bc04f910080df04fc798806f092e021488180431f96127c87e937921ee02343ec80a107c2109cabc8405220e0df42428592813f01bc09f8f31010a440c0218fcb093a44240ce90f303263fec81d80b502ee0ccc878406fa076010c7e5813b013e1dac3bd80f5027e3cc4037809f0eea205c042910300863f2c05083e10fda43f2037c09f0eea205c04291032076010c7e5813b014201bc7fd87e122020c2487b83d509bd01be04f8775102e1dc404291032076010c7e5813b009202841bb81f900de137a04fc0431f96028c81d408d80863f2c81d876d011a027c051c85916520d4c7c0409f8eda027c87980431f96028c17f90c3011a1df40429103207604ec09f8f310142387424f90fd2a2209fc14280e101eb5c4488040e1875a0f82051c085220640ec0218fcb027604fc7988089058a049a04fc0852206010c7e5813f1e6240ec0c8819d1ff61d34884408da0763b3406a877d011902160218fcb027e3cc404280a11c3a0384880898d02a23e04877809f0102336487982fd21860a0c0518859033a43f42529108814703941f08c030c96028a04fc0431f963e0407890ef20761db43b587610ef6396c87880f501aa3b3418481711ff6066404f40f580863f2cb08903a81c3010c7e580e11f0203c481d80dd027e3cc4114819101ea43ca114c2292212010c7e580e11f0200dc81d80dd027601247fd96112a721f54ab4877f05ea43f424b90ef13b6105c8859207218508a60218fcb2076037409f82291e61038681d80dd00863f2c09f8f3101c24424114c193033a3fec87980f901eb03d487740e1827e3cc40708ffb02da1782070c1512076010c7e5813b0142038476697412b26125c20587ab21ed03860218fcb027e3cc481d808501c229744d583e921fa43dc252955729022ca2021c13f0085075e24d80b2833305f470b413f827e3fec81d819902da05c47c088fd1d990666878903b027e3fec1bc818d1f9604eca4c877d0ec206640b584c51f01066681d813f1ff60de40c68fcb027652643bd92c90a3104fe81d813f0751052e1e780b281570bf4044408da1de051c0d540898276507a042c379011a3e0487780852206052c0448ffb031a06540c8903b1f964424798849d019e355c499408d810a02247fd903b02de0dda042c0891ff60d6c05590ef033212fc7e5813d0156066425f8fcb092e02247fd80a12076035417d81911e62024c453910101aa0214046921d2b96324a0ccc0a110f1022681d8199080a43bc0a38729045243bc19a8fcb08ea022404680a11f0213f443c84970016075c18e4335845202ac05084bf10f108a60cc840521de083c881814b04523f2c81d83ab1d9a0e7488383350efa1d84a0984751f010eaeac9903a873b1014213842b02f2440487b91b91f02037487a839c866b40ec23e8802845340ec42090ef01f2028448382fd218608a498d8705194507e6213842b220232d487b4199815643bc042808d014240ec0a383351d9a06641f091012b26102c0fc4199a07602540508f31114e06621d4c72320750cd6877903b028e02ac107808d014239ec88080dd2e221e04a1680592b2a07e6aba90f6815740ec87e804d21de083c0a380ab1d9a00d406a81f91c9a44020fcc08d00ee0214044820f21de43f40fc80ab1d9a035401a804d0142119419a910b0bd60ea41e783cb22065a7c87b43a981aa00d49d74335a1de051c026820f1ee1066622e9100815702ac877814703f243f419a819907550cd68778147066a3fec0fc90fd009a083c04680a109fe39ec88083cd01ba5c44949877b0eee574a0ccc20f010a02349b583a90332123487b43aba20e028472b4335866a0d6e766817106f50cd61ad90fd03f229347e5903b02c20ddc19a91070112021404680a101aa103c20690f7220211ec23283ab02da539472b435b949a43f40b9903b1d9a3f2c05080d5094244240ca835b05f5128606a8fcb094a0bec0c88f312ac21d643b7893302de3e0217dcfcb05f63092140c7c5058e0c8a0fcd0fd050207e481d90ef028e1014107847d2076564c0d68ecd0f021fec24690f70612553c880448d809a00ec1e5929288fb40ec067804380863cc2140c47d080a43f48778e1d1f9604f481d83351ff6123488495930faa3b3406e828122011236202903b066a3fec2468f31033a0de2246cfcb019e55a47e580a106b7125c24f887922050cd681d8fcb21de083c044808d01420ddc19a91090326065479882fb019e27f461286eb092e13ea19ad03b06ee43bc09e84a5066a3cc40c890f310821e8219ac089011a0284067949906b6324c19a447da07611f47668035080a43f402690ef041e051c06a848d2202108487b83cb0b863fec0b78d591f01123606a803521fa01341e6964c88fb101487e90ef084e10ac88090f72076051c06e804d07a600ec107964c86a705ac7fd4309814225aa162c49d1ff6064c884428782925b0212dc6e10e0246dc42f41d785a243c2050c0a1027e40ea050c0a11f96075c0fcca4d1ff5075e81d87231e6202840218fca833303540678ecd285a3cc209fc14721dd0286050813f2202156c88185572212127481d81d702de05e4162413f827e02840bc8ecd027e40ec06e813b014206b43bd877d0ed64afc0fc956f016243dc202957521fa096c88487d50331096e050816f0aaa3fec465910283f3) (ReplayFast.packedGroup 6 0x1cc49b1899e80a3011cb21835d11d2269c00e845100461b5402286610e62221c40d8023008a25848f39327133d011e028890500e601dc02382b10085014601186d5008a007421d86590c6a4a24445882f0cea23a4023c04f008e008c02289a7003a015402980510b02098487290db0ab2127c86f408d83be269a011c0231331011601185450575008e09e804500aa014407684cb003a013caec855b004625e4046404580aa014407684cb003a013c09e95d90ab608444bc81a12c8605541b58229008a14a40fc89ea842349fc09ec05101da013c4bc81a12c86253c0aa836b295623e2076c54f134d02364ad816314d101f6074818080f320d42c44045809e014402390711fce033c09d81ad0ef64b24046828e804701cc011804500f901d686782fd221d011603a80790ab20a12011c07300f22704adc845e80430d348f5401f8c7a04f200ec04501da007c00e8021004633020efc07500e6007c1ac853f070628d439340ed81da1514027804700a219640ef8ced02aa0844305893684230d844328fdb20aa08f409d87e883bf013c023805300a20da41b5893711d204947508e850e4503b6039801d00a2590c44d836906d60554423404581da01141b1821f11d10116076866900aa008c0278079008e45848af83cd008a3e6c17d840505de0e9c8ae4045808a0b1c076916100aa457c1e6804f008e034c0288fdb0cd222943b287fb08910116076916100aa457c027804701a6014c86a80511fb60b043348045004201dc16294d311823e6c01b813904aa216c10881df2149095602a915f079a013c02380d30cd20b14950864100a23f6c09c803700a6435402287630e8e0284a2a821522de14b412a85e724f2296217dc0d3088a1fd43fb92c9257e506cacd900702d63b72162d2bb214a014c86a8211007201548af804f008e01447ed82c511823e6a177c409081645ac0bc8edc858b034c09c8884858303b44e2827f86b20dd2076c0ed04fe269c2a28251057726642a391e7133d09fe2a2827f138a0aec4c885630a8a013c028853d0a6625844cf95cf03410aee4de82cb132109fe2a2899104fe26f4165807500f214fc2ae871d050b48f427c427f80c2269a076c0ed06ba09fc4de899127de221c40d96cb0a8214e44b08e07133d09fe076827e85073a14949427f86ba26f44e293ef111622244438965104e1cf413f89ad29a626c4457865d06ba015a13fc6cb00aa014c9cb827f0b6a16e42d789b084ff18ec378857f090a2642076c05500a60d5c076919321ca467415d89b10b36222c44385ed12ca1cf42f389ad04fe27149cb863b0afe269c204801712c109fe994896123be2642076c05506ae03b499482bb110e09fc2a8899f138a4ab44c8427f802e154c29b827e81db01541ab835d00a20aec443881b05060a1451b864929ca1af44e093dd1062149429c85530dc2002c26786fd08ce16d44b0932101d90a16141806113890a0e02a83570576221c39e802300f20a0c1428525272e0e9c2c789ac850b008c2b3948d0b1e0a149cb89ac850b2584296899085070a0c1ae805506ae008c03c83a70b1e0a1215dd29d13610a165158a3124f10a0e4b8852d18f109fe03a807300f2192c1fe8849085e1a9435684f508c61c0a114c947295623da10fc053009e4ef20fcc163127d06260c28ddf031106661aa879681d303a405d414b96460bbc58f413f95020d3c5c1413d88d60fd49bb412585721b5c52b40f580864bd481240e1843e088c33940b58902528a051c58b07120b8a023cf3900a6014478383f9008e02d407080a31df5038605a804700a601441fc8f25042a3c1c09e80e102d63c5478589f1165102d60108077058e02d40ef8f1e81c33c54023805300a20fe47838e97184902d602380511e0e0b4c1678efb1e7a05dc0b68f151d2e55a4785404780a23c1c02a8f4300ea01e424b849f094a3d1c7a69719008e014478380551e86127c7a3849700a60fe47928215027a01d403c80f50f8613e4375832a808f014478380551e86127c7a384971b9602d402382c700a2014c01186eb0dc60c4446086a71df61bfc16980e11e3e515c79f4047816a04940288f0700aa3d0c24f8f47092e014c79280b501ea1f0c02386eb1b9503d602a8f431e8a014c02883f9112a3c1c7928215027a03d2092c0511e0e01547a1849f1e8e125c7a28dcb00aa3d0c02880531e0e3c9410a813d0dd61b8c02383110f860aec44980f481c33d1402880531e0e01547a18f25042a04f401d80e1008e1f0c07ac8a11e290386028805306220aec00e802301c20b3c1608f1e81c33cf407086511e3d038616988c11df502d602a8f4300a23c1c24f8f4700f201d424b84a52e323d32051d401024902860259356813f1f9c0bf408da956030a042c4090f0901be3ba876b102e1dec20d84de8087028481d813f1e62010c7e58085220601bc76680d5013e44040468ffb03260ddc884849d01460f84210830721ed028e042910300863f2c09f8f31011a3fec0c99109093a40ec0378ecd01aa02840a590fc811b04fc798809f220240ec0378ecd01aa023495f80852206010c7e5813b014203e4362840507c243f46ab9540813f01bc04692bf010a440c0218fcb2076028404f8ffb158a13dc3f0409f810a440c1ec903b00de3b3406a80431f9604fc79880a10326442424e80b280df)) (q (ReplayFast.packedGroup 6 0xfb41f89149228a45348ab804d007603740fd8bf1026a098c801802b0c9a1c8c11082171e7a43c413b90ce800f02fc8a7814f002241441be83e3038e1bac66482f50dc6001ca2086fb0732443c8a2914d028e01c41e9878521e2102c15f8ed8800f02fc8a7905101320df466481c707c6053c8ab8a65077248c47c78037028206b43be877f257e1d841d98385228a122c1eb9153252602842ad800700120164867914d2ade044476c92e7044a29721d9c0112ab90df68288099017e453c0a78011229201341be914d079a030c07e8bf1026a098c7c79003005a06b43c280370e461dec3c0840525263cf43f187fb291a083c224914506fe102c1da8ed90b7e29741f89156818745241e6804d20a202640a78011076613e4b0483f1228a455c01d83b901864a4a1dcc223221d0ece17a90510132053c37584ef0dc607ec37d910f028e01c40d690f10ef635a415f92c908863b620fdd05114ca48c47c78141035a07ec3bf437da0a2026405f914f0ab6098c1be4399829e0044af386eb20a2392c03b8107221e010c09a82f500e10df605f914f002241440d6877f06fa03f45f8818286fb053c00895e70dd6414417a81fb00ee10a488741fba2ae29949188f8f12fe443a05fc01120a211748aa84d5029202fc2b282fb0ac20194200845908ae07ec09581ad078a008c3c09149041e0f3c24d9534817f41440a484d5002211748aa82cb021202fc7c79701090e454c9bc9149079e126c51f880f102a1f8c3fd83b907660df4a948399229902fe07e93ed2461004620e80bf0022452426383e708ea0b2cb809231276e328a23ac41d18f1110eab08f3c87cf117405f841d18f2096c9914011a0a202fc8a78149083a125c1e784df101e20443f192bf11a60ecc8a2837d0022110c8a683e7074e414420284251dfe3b62221c497017e453c1e790510292107426f880f0fc60ee41d9837d11a6451440a87fb073303741cc8449088616fc202966d22ad02fe13180be8133035404c8ed8885301c402140bfa0a202fc801872308e902fe214914d20a2062c79e80cf017e454c0b7817314363e3a214c497097e11ec8a4441da0a210a47c7814108ba10742b284bf2292453424b847b879a4144b8887850ef610143f195972ad645141be948c885310748a6845d0aca12fc8a483cd009a12dc260905101ba158c725923102f2443c1718ed904c6427c01a95e8883b117420e813305f5107682884010ab6454c05fc14f097e452424b80bf04c74144061c147221d02fe828845d22aa06b43bd878125921fac2a48501200606340c5913d1e7a02fc06183d104c6455c03b90f083f70bec2b08065025607ec04744019c96036c06a80cf21e23b6479e942d2a221074214840088cf0374233422d88ba455409993ed02121594b19856100ca3b9c0478797045a5ca223acf3d032e0dd2233c14907b22062232c59b1821118e9bc970088bb066c1ba4219a21e086c10c444d8cd2019210cc219213d108e13a885323fa160c01587972c91075e1e781d687d701942b04099819e3cf4a1680cf1e7a026406d90f101ba45340658e4b083a10a41f5427d821a443c0a38e4b058e4b9c211913d01021dac3bd9611243a032c06e80db019e3b648a690f11e7a026c13e82730899108e12e81472a92433c17e82150f2a1dfcb0880cf03223cf210cd10f042a088c867895722ad037e9bc9148816f00e41f4905101be0124231845d229a1eac0a8855509f2454c3758219200603fc08e910f058e02da10cc13b009200e421192931db2083c10c802301ce43c222ed05101be3e3c0e5845c88c7072c82880df0ab21eac7c7845da21e4b9c18989ee81bf037406a80cf229a3b6479e842501bd114e1e783d522920e148a2444581ba3932215c405285d106e62a852918e5105e20b8c770a5a342220bc5270a56336a1fec22d0b1656fca2b43e18ada15ac1e883e1107e17321f5c40101910f862b7856d07a20ed21e5c6df0dca13e21d6c2f518490eae8dd84f48753033ca0d4055845e0152051c3eb0f2e028c116858b0dc655fa1d0c40b12c50e7e1f6945080f30d8c14b8078873b4a4c0a4813b25190e6606e9534872f013c032805087130adc1a692f0803f149c2b0856309aa10ec00f43778a524bfa199c6e106650d6e34f95a686a70e8408e43358a0e159a199c16105490cae3468567055e0ab40274315869e08d418a431d9536058c5684311855e0952184c14f05110c1e1a582de85ff54cc9d68674803b00741cf42fb803a0e5a063c01d018d0a9600e82a4842700741094245803a0912032c01d00c901ee00e807a810f0074043428d803a0a32177c01d0bc50b5e00e84ea807f007401f42c5803a1f5a160c01d2c790afe00e83988577007447f429b803a0a6a144c01d12150a1600e82d684ab00744da423d803a1a3a114c01d1291087e00e8994842300744c741f9803a26220efc01d1301059e00e8452827b00744bd40ed803a0afa054c01d12dd023e00e896c811b00740b34077803a02a2039c01d12b1015600e929680a700744a54051803a24a2027c01d1249011e00e8872808b007448e4023811e007602380230daa0234022801d0876014c027805106d60a2414988db0cb23c42028c04706d6087c4db4047808e02344e2404780a2269c00e804708a2008c36a804511d2258433083630a9a) (q (ReplayFast.packedGroup 6 0xab41578ce50e0a23c41ad8013029e013c0059231051226ac27a89a906ae0fa403785250e76395c325842e80df0ab40a782891352047c27a84d506ea4bd41a482ab00ea15140c7806f012a059438b8c8710f6203436a84af095601342348b9709022ae204ad2fd15862d141838ba4810b2e5416f8b3680df28b4037407587d25c94a968a47034a05c40ba8c6503864bec619407180e21c341a6813e80e32a9c1a58b8280df3e6c88c90a50062401a01ed13905f2439201dc07705121c12016c6991a490046633801080271a7c0914011a1a2319c7eb82fd2225001e370800b0e01000e0388011229e001c7ea80031f1e03c409c80371c8e004c016847f007645241e7803d0ec61dbc40995df028a517427082b510ce52e418d821d241100f60018f8f000e3f5409c877f035a414201dc013000600440169701229e3e3c24391532aea10848a690510a7a119a016c0071faa000ca238f8e8027414400980071faa000caac8f8e802700448a780071faa127c8a484970006118a008c0071faa000c7c7813920a2026400881ad0ef61df43b5876119b2229418b910e8023004c8288099000e3f540018f8f01e204e40168011229a15642ad915522a606b4ae6877b228a1dac42c8497094a22a48a44011a0a202640038fd500063e3c09c83cd07b645248ab81ad0ef61dac42c8cd9092e0042016d0510132001c7ea80031f1e04e401b944c802700b48a6905101ba00ec009900280774144016914d01ba001c7ea9539000e3f5482880031f1e453406e910f05fa433cb5582c72a924b9a016c00307da00b401d8cfd02fd00ee0168003030500b682880990027443c0038fd500063e3c078838d2c224b9c13e877b0ed6336417a82fd296a433a004c0250239000e00180071faa414409d80490012453c0099003005a0264ab49539035a125c24f82f50efe1e048a4801d1026454c9bc91451a9a54ac18d910e805b414400185450012004c801803b22a605e476c809501aa00d401d80071faa03e48a7813b009231e4ac9950d2e8254e40d6849909ae00b43bd9293228a1ddc203839302b61ccc2868235057207ac0e681bc8077001c7ea914f027631e42429145005a01bc594402da29e001c7ea8497093e037a009d0510132000c0038fd50276064c79e81ad0ef64b240b595611db1002601d914507d2000c0048559229a414404c8151000e3f5409d8e4b0026400cab481ad092e1dfc27c87c10dd601d401686fb221e086400282c7065900b682881510012000c2ac914d0076451403a83e90132001c7ea9569092e13e409d81ad0f0201248ab83db0a26427c52988f1005a00f408e407587d202640038fd52ad2125c27c86eb0276012479583cb22ae000410c93ac807b0fa40a884f901f6001c7ea8e4b0dfe0b8ca20909f22920f3405b401382d6004a01dc003001215648a6855522a610241e99051000e3f5409d87848027000c0048559229a15548a9905101323b640c280071faa04ec0d6877d257e56740c98f3c801305440038fd520a204ec004816f02f2400c76c80d52e8206b424b877d0f560e7c95f9145113e4532004d10f001245340a880071faa414409d8049002613d43d583e307e245148a491570076088c2224013a0a200248a680dd22a6001c7ea84972ad2400c0b58ed9081a01d2004cc7926460b2c0a88003000e3f54828813b1c960fb427a83ab092e12cc88780092c9203fc80184012ad100260a882c701f60b8c1428043121a036c4eb4003a0a24554001800918f20b2c651801322a61c8401e849725aa395c202809900eb001c7ea813b035a55a4649900302d63b6201ec01322a605440038fd5027613d43d583c907da4514042914c8027001c7ea813b009205bc80181791db200d406a9741035a1f54a9c84970efe452400980750e8d000e8288099000e3f548aa813b035a1dec3be876b257e000c24b84a5229200f4a9c8121200600340b7816b22a6158c76c954d1152451201ec003092e45540038fd5094a452401e9051027602640248013252601d600883b922ad00f601d8035228a3b6445481790ac5004e008915707ae0f6c8a288a92299004617a80071faa481c03a4003800e3f54828813b013206b43bf87c10efa4afc3bd876b00120544ab48c252a16400c0778003001a004c0b7816b22a6158c76c954d07da324c8a28405291a04742fb91f7058e004427c910f04321bac1964011880a55d48a4969f23ea15eca46802f0efa1e243bf800709a6139c37284170022519c0ec91572afa427a008c2f5041e07b410490ce8013001c7ea9051153e002417d8099075900260038a9f229e41440038fd50276119c037914d09062ca4006900302de05ac8a98ed911ea03543be8c9301664afc202840f07ba114c057914522ae552c28f803c800f004400380fd029a00241169230800f01c47c790510012453c0a4800701423cf4a4c87552445028682880071f1e01c4719818b200501c604c90508013001c0089051001203f45f88f8f1cba400a004c14f0022002427c800707c60fb48a680c318f10026003800909de31e2004c6e30dd60bd40039051221e051c03890f1001203ec35f92311f1e026408b922325ce03cc179818d200500260a79051050a0a5415f914d1e7a3b6404988a6800f004482880bf229e053c003810902d221e427a89e107d2) (ReplayFast.packedGroup 6 0x2a720a2cf371df20b4c78e40ef8806148a06bc0ef01ad04fe1a5813986b2000a098c4e705f5048e1a5800280ff139c03f407b80f6159a090c7cb0a120d12089c1e32a95030e296852b18ed00fe0b7803e8177054402283e9055e02ec0bc83f102260ab414489a902de0044279925f0242150c9a08acd25ea230c91883bb092e05ec53383c913560dd42118d0701860a0c33741218c9610ca089c0bb02de09142aa832681775b2c0a8804507e20fa41568289055e135408682ab002226a40898117048a158c2a68121017605ac0b69671032a16144e38c2d18561ee42348a97024614a43cf8b2c824730ac247880510f64f1a090c19b275248c205dc117055a054414485630a9a151412282af008a0fa41f889a9022626acb6583c90556067c1b78369030a02ec013802513aa04742d780fb1786581c17582b30186048409182c9082e41c47f38a5b2b19048e28592dd05b608fc204857d233d04866168c2b18721b549c4846908b6314a08bc0110211044eb2f8228822300441bc406580ca159a07ac35923ea1bac2bc8b91171a170454191f1160a124c42691b50f6102fe29289c1017e320c07a8031017e005c615852b18ee15345ab82fb11e217c402340f5817e005c615852b18ee14948eb40bf802214941bc835d006204444e0801704a2166409085610ac6135422c80bf263e045c1ab83b102262fdc6dd92b90dae1cc407a927b2471044e2968112822f045c6168c3908d214a4100812f17be0c1462941218a4a270400b854d022e3c0a089c529185d04462f387050222179c27884ef0ab208f2088c0170b1e14944e0811123ee044c08bc5270a5a326a089c525187214a461791f7022352342b040bf89e20954afe806111e2146a030c061002e156c04380bf0a66320c26a8011104a30e40dc8ca881eb33ac6168cb9250a33ca05fc08704a214cc95c40b78ace0266018807a812b190c085407f8a9e0faa03ac55b00c901be2b582b708d21d2c1c440319be20046018864b012a004403a82af00de0ab404c82ab0c3e01fc1b781750a6e02dc38286790aa610640d240b785560ab4018809500fe0dbc00881750a6e01d4157806f0132154c51c408d81e20832018c2af00de0ab404c80310d2e00ea031d2571a1a445a018c0bf012a0044157806f055a0264155829304b2018c0228311079223c44d4870505ce4b0c4d583e90a860d5c2c7820b03ce111c05081c9011a02dc1b7817d05c22bac06180ff022240bc82a80f51fde412c7b782f900610446768929281ff013402590da81873bcc1db90ca816f025403f40a18d4e2442031c2af00de0ab404c82590022150c09b808b017e025403a82ab00fe05841b7817d00c6191c33f81e7075e1c14223814f033e03240148027077e0814061406380220abc03782ad0132096404a807f02fa0dbc2a18161026e02fc29280750556187ca76820b00c602840a981a3033e02dc28b83c72a5e163c2b981e7018722c458d916f0e92495c06192932756035476d40c3a07a40a47b1889d13ea3eea050c09500fe0dbc157806f055a026412c80110a86058429282ab0c3e053c3828679083206942a288b1014102fe04a801102f601fa04ac355055a030c04a870502360c4204ac2af00de0ab404c8011017e34fc155807504e24bb41ba835d0186043429284d50f56163c04a854518f25c4c5218889100a0ffc24a40a3814609ba079c139022503be359856881bf0b5c65540db802e30ea05fc06f00ea0abc1568099002201fc06182ab0c9614dc0b7811b02f2154c1938045062200ec09883e90e0902862618ca517da028443a91b52e265902050c71926922aba04ec3f91e7102560b0861f055e025438288f10a46293c4d4409585560abc33c867f08320274193817e80ff096415782ad00de026404a4011855e0ab4037809900ea0aac12c80a100220dd406d818900fe4bb406f89430306192c05f81bb031a04dc58592b7032a21ac52380ef084a31e426189391f1a122c8a040ef8986291c8a58f8d209e4434866914701ba00dc10a8e4c81bf0abc0a89649017e28ba06dc01106ea0abc15680a100de026403a825901f6030c07e81510f56011418880bf0b1e1bfca5895e3030a06ec0b08195148e395c83788eb1e92301c77540c39156179c48c4011814201d403782af0022030c0a780bf145e04d2061c2ab00220dbc7528330817f192c156804500760fa4b2f8e6680ff27548fc802700fe02ea008c0a100ea01bc008818117e20dbc15782ad01320aac4cd8ab6816f022c1d3969f005e57bc0c3401186de028415782ad00de026403a82ab04b203f40a887ab062200ec4d588f113520d5c0b681772a6214848fc8e570022271c5f040a1855e0ab4037809905561c14458867f04aa19e403a803f06de56dc30f80a102a631e405b8181013a4744a888553034902de0c78161148e21da050c36f0c3e0aac0a6816d0832067a04cc04f00f60c3438240958986000a03ac2ad055e0b5c382825500ea0dd404a816d1235025603a82af055a0b5c15587050cfe095433c861f0832333203ac2af055a0b5c382825500ea04b497c4075855e0ab416b870504aa56dc03a819b109501d615682af05ae1c1430f82ab2b5217bc1e0930d005200bc120857280df0da41ba8355055a0aac157806f04aa177409587f880df09641ba95f305ea))))) (q (q (q (ReplayFast.packedGroup 6 0x70c9cf8705016610e421841df822e102c0a284050fb61a7201ec03d16f905160a2866b1eda3754acd41c38dd60fc40e183ed0772299c523906f22662bec4fe413d8316063c096897902120dbc005813d0e09075e78b8108838f08f41a68a88835b08f41a58282829305240d686010f01070629996812cf905ee29981a90a9a077a07fc34f0b9d03ee2a781a2814307841f880a081671a941f580b304c6587c30c81750d4218840e0817b02fa1afc1c38cc318f218b4146829301f61a9c1b781a510aa1c142f28419086e07242019437025255dc02983c9038e3e5c07f80dd157a2e741809293039e0c52059c3eb0d4a51d41dc8c7901f641c48cd91a9234603740eb83d90166464424b849d26f23f9c918971c84d31cbc9a3924f185509961618bfd18ed07be0bf84270305052e01681ef02960fd20f7cc2306c607ba016c14b005907beb8a888b0f4609a4132823303de2a620a5cc231016052c1a78a99063a0cbc15c82310511052e611880b02960ae43dd8163067a29f20a5ca990f3e052c1f74415842a2bc2207c16300e110361a583c488170c9c587879f151904e62b581388537153401880850ac6500c013959f106d04c6273829b026110263da8887069a4a8c94f91c684df264c5fa4211a0963ce476b8e85180d010e1b7804283bb105443e41db95ee004a0b3d33123f257f208cc64f04de23343cb811903b607740b3932b0421101ea1b948303d50a260b1899315cd04961fa81250621096eb298c550a5a31da0acc151051104f637093b706f2217c12d8ea5023a01dc117891511c631e44588158810b153409e401f803e0212038c01f00e1100600f841a86bf007c1af43ff803e1e9a1cac01f0729097e00f825e87f7007c3dc43f9803e0fea1fac01f16490f9e00f84dc87c7007c73643cb803e130a1e3c01f1a510f1600f8b028787007c29a43c1803e5d3a1dfc01f1b750eee00f96928773007c72b43b5803e4ae21d9c01f13850ebe00f892c875b007c4df43ab803e297a1cfc01f16c10e6e00f8b708733007c5894393803e2d621c1c01f19210e0600f8ba486fb007c6394371803e32ca1b3c01f1a310d6600f8cfe86af007c6754351803e342219fc01f17b10cd600f8b528663007c60d4327803e2f1a18bc01f19e10c4600f8c28861b007c62f4301803e329217cc01f19590bce00f8b4485cf007c67a42db803e33da16bc01f184d0b5600f8d1e8597007c65842c9803e2dca15ac01f11a90a6600f8c9a8517007c6914285803e298a141c01f176909fe00f8bbe84fb007c54a4277803e2f52131c01f0a85096600f8c3884af007c62b4255803e2e5211fc01f14fd08f600f8adc845b007c5794229803e2c02112c01f1a09088600f8cf2843b007c66f4219803e32e210bc01f175d083e00f8c8282b30564107915b090e3e42107c489090a3e520acc42d22c5055e10482b7069a11a410b86cf02c605640ab82190b2a0cfa0acc6030c1a5cca0abc35d02ae042424b820e82af085c3678209056e0d3423481570bfe217443d87130a5209b20abc21702c613643678209069a11a4a51973310fa21ec306856f0ae24ba440287af101a209c085853b0e723844b25973d063e09b4294815702b21c549dd873505a60f5c3a18b15153108663218a98842f2fd41508208841f1c2c2a681f90a662d5cb4081610056077c35286ad0346069409f8135018a1594045968f08bd08265d1820582c62de2100c5610512158a0f6d39f06ce0d6a0c4ceef05323d32016c01f005901360268049096105be2c885970bd2593a0b4c46918f104fe0a784b8827311a453041218ada1b4c45c845b10ba0482091c3612c02471494040f5a36a4e8c3a5401f803e0dc2041c46b08da2e9a00fc3592e42497429f801f04b20e0c2b385630312153c041894303da39da00fc123041208d409c8659027e007c0b18669070622dc1ac933700060d2c07a88bf040a2fba09fc01f116e18cc21d838302460d6499b8003185605bc1fa828a827308241c188b5027e05a409c413f946a22d429f8383024622dcb7b813f172208045e5420984b2007c45b801b07861a9429f843b0706048c107821704121014293839b2dee4612104c8b50411085e23586cb003618cc2e0830111da2144413835126de2a241c08a92841f10ec13f850306ba527cb124209946a2aca102c36904fd0806293934483ff20e475f41fb9d9e59ac88f41ed82a20cd2091c3831556048c12c83592a0a177a091caab06b2048c55d41ebab4a29e40ff898483cf031c4e541e3846a0adca5b834506ba5ae20efc1a3034a48c46fa409980c202620ecc4e509d2008a0e6c22b1d69071e7d3917d0912465a0e0c1a123b210620dec2b710b9025611a809483770f64aef41b9918a077a0c9c22b2a7e017c23b83e50d0210940e0404f809e15820c3c141237900fe0b6803e82df006c1a58baa82d32eb41a58ace803f0964651835904b214fc0b7801f02d22b420b7c3590a7e09640b7401f86b214fcad782b704b25c84657898b23ea28d400f801b1a0608d423c83f50a4e494c723904d02aa06bc0c2877b015a50b49648257119e3cea00fc3590a7e56bcb90898b23ea28d412c839b030e2b9c293801f0a8a4a1416a84d5227e5bdc032418786b214fcad7823508f25704490416f946a2ad40b4c47900050596573815b82c6) (ReplayFast.packedGroup 6 0x3aec0b58fef02f241c4162811b057a22f481794b1001a086c167835d20ea171c02b8323064a344c9aa81970336035c05d84bf06d641cc02f906529fe14042324057836e1ef43df87910f1207d40f886bb0cbe015c188405b801a0dbc0018015204a0b3c542805b001a0dbc0018015204a0b3c1c0405b86de0d3c0014015801a0dbc0018091059e016c00a83690436051c0d5877f0f820814196405b802a0da4048800d06de0bac17482bd117a016c05783c90236011202dc36f06d20bac15e88bd002a0034048821b00060b3c0a380ab00b623440d5877b0efa1dfc9648789014a1f04191832d0dd602bc06e81232a6e04742bd85c5031a57b480983a91e9d048e763805f045e439c1ed83d721ba240c86b411d8dd60bf4a9b857b0b8a57b47f440dd91a2065c6b480dd05fa54dc2e28fe881bb544476340af828e06ac3c0821b00724a4c189804b00b2065c7e440ab86de5cc202dc27b00b200540068091043600e40a3836f05d24a4c1e4811b00a5005602d827b0322032c1b48197033a00544ea80271135005602d819704f6064406a80dd001a024410d836f00060b3c00a95c5015e3bc47568ec71d620bf40554015828e3f8c805801521b902be6f2805b819e0da4006836f0006024416780cd14b6358c1b595c51e9e03cc792805b1e0e02744fa945b1df61dcc0b580891e15016e6b1836b01e60dbc0c680af00b503cea9f822726760f9402f40af829a01d202dc19b1e9a0634785836b2b8a54fc6b1836f0006016c03a817910123d2c280835e80b70dbcb4b82eb29620ba42e380d701da0a4c0bc866d00b602ecaf0814a815702aca2d877280eb07bc0c1847700ea234481040a58f124afc167824f241a02ba048c369014a41ec0068ef3028e0dbc00180f31f860bf403882c705d20244191816b03221f0474b88e081e700340c68197024502961b7827504e202940068147000603cc008840f06962e8a079c2270b4e017c1588f1f1d8603ac04988a7216502961b7800301e6089c13a87f306d22754207802b0252004408e85a700be3de474b8a1f014904a61e28ba281e70da483d800d028e2a6417e8fc3031a065c079411d8022249c08e4123828e03ce78f87231fe5029678f972b1d8502460a38ef31f863fcc83d801585fa27c4055400da096005476b8091032206540c68f3922723a147e980cf03561dec3be876b0ec2003489380a5126605ac7c540a5892e05ac0b98f8b226e03cc052400d819e06ac3bd876b094a1fa4006950a8123412c80080911fa6065c79c80cf2dba506a048d001209604ec048819d0e463ce2052d3792241024608f801529663b5a00ad04b01aa02b41b7800306d604b40d7912d0ef61df496492bf0246093c84a822b0122005433480a504210056825812d225a06bc3bd92c901220dac00a80e32ac23ce2048c197025100567e9904b1d0a44b406a80ad2ac23ce40c8819d0192400489c80912b261f5400a84052aea449a096c36906d60dbc001904b01aa06bc3be92bf0246093c84a94b52196012c115877f006a571489d83b7050e44c40ac83091f163f4c078834b071904a65708f38824750d405790010126064479c41178456017a089c6230c3610941c54105849a485a077c375000e0de206fd73308d22ce206cc02f004e00acada957903d60322059c6a70d5e00140f040159dae0054890401380260aac1dd401386aa0cfa005c27d05be08fa003c1170212004c003830105260d2400584c90a8a21d48da93c9190d002e31a834900161c142da84c924b22772003c0130a8a02cc06c83ab050a1bac1b7834906aa08a419f82b701ee0b24154809505164a74444826b05aa1afc00382db2dc2087206cc0b3002615141b7834906aa036454886430f3e2c44154809517a21b4c32e94ea81b3036415480951a2a1b4c32e8cef29d50366204836316c902ce009854501660d241aa8c1902460a8454840b385ae0d240918228812b1b8ca31938729ae411c177408b883e59a201fd04b20da1f7483a403da1ca012c89c907321ca3bbc0a38215006a0b62009c117007a0dbc1a48355012a022c2d3803f0026042444b86e301420a5201fcbed007e2a345e2899d064d00fe01f82a1045900fe150961706cd00f601e814f007e0256059836f0692069c0d183550b4e05540b08a4706020c2c04a8c1906c227da04ac5ab173a0254505403f86de041201ec10906de04440f091fb124e00fc0d1814d02520dbc0d28273016604442d3870503c256dc1498349007a45b4523851d01de14940e481cb06022af4321934910fa4ba411a8252807b0dbc0d282730166169c1498a0b01b20dbc0d285a706aa00f463c91a507fa220a06cca4701de07240e58315060100fe05980d9007e054a059c36f0166037c09681a281bf044c1b780b3034a038c084947701bd044e0058108820b0aac55b40b3816603660c5808a816706cc084408b86de06940b8810506aa05d40b0816d027a022c52381df03ae2842045c35506de06940b6810502c205c40ba813d06920aac15380b317e2022c06c954913060a44523810108c2044c6328c7907720c345f08b511859022e510808b0b5103660c480d9148e1a740a240d9864e12d45e28bb701b22e2a0c4c25d080a291c0c440b385520a9c1558355020a05840b88175027a0bd409582130212028401d8f17112e)) (q (ReplayFast.packedGroup 6 0x271c663844a805b001c15685610ace023c0c781528047000c1ba401587ce0fe41ca8b6307f500364648347046a08fa001c369004600541b78035029e000c06b802d0269000e01c800d06de000c01f805507820c64206403f801a008c0c68197002a08ac01a8309009212dc260836f06d60b8c0bf8117043e00fa024cd631ba60e946d7403f821200e61b78023031a066c01a801504560dac008805f056205fc04f818501fa130425b813124620a9437f82e304c60ff430b862929f500d6011819b05f60dbc00180350796008c0cd82fb06de0bb407e93bf021100d6011819b05f60784084402d805657ba011c00d004600b47e4821500963efc01f8ead01aa00d4689801504560dbc00181ab05b21df41e4876106d200e46038f0680730644403819d1f6a235c7aa815105f6046c1e5402d86d600b400a402386d60054011802d86d252d2011c00d004608541118069005a0dac01f801521ce3b1cae290dd00723c94b0880930efa4afcab780b10856435a01cc00d004608541b5822321ce383400a822b01c60ac4aed86790831008e016803f001a344c00a836f00464bd48348f0d00720bf476380d5006a012400a822b2c220b643bd83c92592015cab08f2480af046c4034023805a0dac01f800d1a260054115836f0006008c15880cb01d6015cb08877f0f82016202bc0491a260bd417e94b51d8e437401a8b4d275a435c2c590e6804700b4024836b007e0034689801504560dbc00182af00720bd417e94b51d8e00d406a961105b21df41e4876100461fbc7be815121be0f641ee90dd2b8a439a01cc02d007e00346898039019a303c1b78057000500e6006836f0006064401c80598646015e163805586d201c201cc7bd0f821dac3bf8089243a3ac2016c36b007e0034689801504560dbc001802d00aa038c0c882b11fde03e401c8369120e01c414087728073085401c9069205d015675d80351ba60054006836f019a015483580570446085483a902f037e52d4aa49069040e028c2bd906520c20dfc1d040579d7600d4066805520d63c540498049002a00341b78003011a3dbc02b907500b20f341e9906520c20e14a2b4059806a1d0ca9e92bf058e55bc361906080af41ac75d8f150126033401a8015001a16d41ed89db245e54f43a99355058e566cab780bb2bde101483088d119c501560248015045600341b7800301d657141589075044602347b780bb20da4d541ee922e807f0dac01f8015001a0dbc00181172a22015c02a82f5296a027402c8d4700d5016606782f50022016417e90dd2c221df43bf87610fde3df405d807b21be2684651831b0375016602c8d131f9208547f194d30af619a40da8b4d0efe3f743f2858b1fd20f6c2e692290bf5015600a81172a22015c008803f001a0dbc001805b1e0e367c067806b29a6160c7e4821515e20b1c16885051eaa02ec02a405b802a045c01f800d00ae016c04d816b00ba571403591ef0d422f0a02ecd1314b6061cb088efb051e1dea02dc11700ba01ac52d953900b6061c05d8f5a80b7296ca9c900b022e19a402d82c7201a1414202814880d757140c9405d9ac65bf46d7405b94b6534ca9c8583082a3fda02bc01106de3c34b0380bb004e59a402ac845021100fe0068d13002a3efc016836b022e544402a8f15007e05ac7f780f9120e1dcc3e2805725ea41a4163902f042a0c8a02bc00d120e1dc400a80392ace4d542c595c520c21b6c835403f802a045c006836f007e000a02ac015001a0dbc00181172a2202ec01fcf6f1e1a03c410680398446085483a902f0baa160a016c2f513e63a8200ac00d06de000c00a8dd3204a0b3c10d802d00d601b402a8ebb00ae3dbc1b4803900b63efc078948f1d42089c13a89d52676082c079805f004e198c835808b07a6418201cc01506de0034016806b00da015475d80e700ba000c81282cf0072374c836803f07b20f541e7906b20c24194a9f95c5022615d4208810480b700341b7801500ae00b4035806d00aa3aec07383c91ba6053c0c68053004601d4117906b07b641d202bc369002a0dbc006802d00d601b402a8ebb01ce0f246e9805b00ae3a84113827513aa4cec10580f315ee017c013866320d60544045885680af0dbc0018071002a0dbc006802d00d601b402a8ebb01ce0f243cb82eb057a22f402d8ea100ae046c117802280b700541b7800d005a01ac03680551d76039c02e83c900064094167803901fa0534011822f20ea00fc1e884bf20c90156812821b00060b3c05287bf0646058c196402d801a0dbc0018015204a0b3c02d879705d60af445e902f00aa3a840c681971fde00b475d80cd049e1e2ca03402d80b60dbca588003001a005481282e90f2e0bac15e88bd00aa3a840cd836b031a3fbc0cb8f150122171c83a80ed01fa40bc14980ab055a02bc25f906529fe166c01640afa6aa0fac65140ab80b60dbca588003001a005481282e90f2e0bac15e88bd00aa3a841b5818d1fde065c78a80910b8e03f402f80bb13464d546514091829a08bc03b906b01a6583c3ab875d014a1ffc75d84490cd2017a02ac01506de016c3cb82eb057a22f4817804b0d720ba4b4b800d204a086c00182cf00722a6408d824f1d76039c02b822f00ee245402a802320d60e3c1f88f1520da034c2cf4057802a0dbc001879705d60ba48128a99049e) (q (ReplayFast.packedGroup 6 0x1ce268801280e357dc009406f811e004a019c033002501ae039801280d348d40094047808e004a033c61f0025018e2f3801280bf1774009405d8cfa004a02dc67700250166331801280af192c00940558c8e004a025c5f1002501262288012808b1164009403f8d1a004a01ec00718dd00e60038df0806b02641954033800e0de2017c0e501b100b62a781308057001c6854029800e090a009c01318fd008e1b491ce803f008c1bd40139942004c165852d0a52149464b9681003e00440f98cae80230da4008854d02c2068c01481a9241500a60b082e5038100861b4854f12f2019c5ff80c503b1004e6508013195e058c5f98ca1002632bc0b1890906d200a4010802b02560dd40ba81a2805732bc484802907d60da401584f907920dd40be817506f21edc0d285a7007900ae1b4968d02ea5412010d071035e1dec3b580212806125c0998fe70276049a014c6cb059615149a6402186d245ac095837906ea0c2c7f391370b4e020414f8faa80270b2c0438013003f000c29780850a9a05841b58369004e00acafc83eb2b3e5b4c0d04013800601fc16580870dd6004c37183692a0a37c41a481cd003e008435386b3056602840f080b309e20afc0c087b702aa292c4d786d515b500866f883690dc6000c4a994312b5a089c918803b04020e5c0c780e70301007e1658bbb19ce2b949e380291bce007a009c2cb00262eec6098ce7069a2d42009c2cb08d6008436a854700262e0415b834d1495004e2a386d505960ae40098a4a80430b2c6048bb305721b5c1b080208053072c0e782cb0daa005423482350c860adc1a6887b10ea203441396e110ba47942d987d1296e0d141ae8155005200b468d8b6b17de37c41548094805b1afc0168d1516de308415d939e805b1afc2eb8ce507bd00a630284690daa0b2c65796131c2213642a283e1046e068a00fc4690daa08d432182b7069a1d2c42e893b0f361eb43e58b1504a60b74ac187d1021e310a00ac1d300dd004e1a6834f152100462a6801280074c7c00193a880170f3489290ab05a63e82003c00b0022001c29e8108801b0e7c1af82cd04fd001e005864b0556004415682af00060a4c00a8349000e0d5422882f71596087c2b3932b0a8a032426a934f008a053c0cf815502e205740809489086222ec21a82c129ce534c1d183f328ae003436c830b0d9207a41aa83490052007c436802d167a26bca7b846d151e2c22016ca7714e60ddc53e401f991e007c32191dd14e900a61a4802906c600b41cc4029869200a41a08343077608cc13e4029a54e223c1df8730801b059c0e482b300520fe41f383e3182a0032014c20900520d04953888f005e2cec18181f6805f0d043e58827005e323c01986d5060d00be2da86cb0de100a607f832e802b002c00880db0211004e0b081a48017002c011400f8d961b54647400b802a004c007800706aa0d2400580030556004414980291902133459c402980522d0c59d82f306ee2cf40bd8b2e805319841b191c30f9a1e8c05e940a80170054009835506920aac00885450052002c61683830c82007e62d8b3a80171b2c0058c2b003e0adc16f846901ea29bc43a941080171b2c017800b0c82316c538402f8d961914016961318b6181406f402d85be0bca014cc8f0daa0b7c5a14015801e001c00189a301f5004e0078003000e0d5400882092d1a0d540088ba3000e0aac0098015005200b497f8b98805b14ac097402995161e7c586401586aa0054104401380220d541048007055619a4009821705060954330836316c609fc00ac5330535003e001800706aa0d2400882ad02aa05d40b6802d048a00e401486830cf219fc1f885630a8a00545d182090d520c2c1ad80a72a9207141c8800f07e605bc2fc85a3061e0acc5cd80830a2a1b2c4b9401580521a0c0b8800702ea158c2a285b502da0d54016824502aa000c1a482ab002200d4017803f00920054288816117ae2e1c63b401587ea19842a680148093158c2a2815502c201241fe890f04b6049201ac0290d0605c400381750ac615141aa816d005a0fc433f8679055a00e4122815500060d2415580110d520c2c1ad80a72a9207141c8800f07e635c40b785f90b460c3c1598049138e30ac61684690d9e2b1c12b80ff155900be003817500521a0c2b1854506aa05b4016824502aa0d24155801107c6091c0b0803f0a2209b2014c16d055a001c0ba8355005a00e456c824502e2000c1a482ab00220abc334803507d255d4b4f8d71074e15ec3238029005e0324af78241146632fcad086a106b60f941c889d50412158c53386550a8a015401f804b07c61904b09404b80220d54001800702ea05b401682ad007200d4b4f83e9074e00bcaf795a106b60aac56c9575055e00a40648a3302e232fc6b882410d420f944ea820914ce2274379806300964a4a02ac247113a1bcc03185d300974eb41e8829c806b05b4156800702ea0d540168039048a05c4001834905560044157816102be03240d38559006a2e8c024cc8f138e30ac1be8b35056e0d8c20091ec806b000c0d3855914ce330c56c8245002200d4aa495ef06162c2c01782092aba00fc42781fb063e340201fcc2b185a055c1fd4039829e063c1004035998619a40d38ad90ab2299c01a884f15f2417c57792bd20d500d65338ad90cd206ac3c087fb05c2) (ReplayFast.packedGroup 6 0x134445882f0f4619641d7827d0c7201e42498ccf0b92172c069839d20a901a61b1846d0d96151c406804d060e0ad40474055805e004c19a402f80260bcc1b480150cb2015480283630f6208e445986f5111616d426a84d9089a01a400c8089069202bc9e781330dd2153c9b38955034e00bc2b240898f62221c3e4836306d2005400991c314da5ae41414081810e0dca034c63718e2149c72840558d960054013865900260d8c37a84d906ae1a54006401b802616d41e385c10786058ca318bee802701a400d8875236a1624040801306c62cba009c01b10ea46d403480550b6a48fc2a2858906ba004c20380888027020400d8875236a004c8e68b4f00d10226040806900aa16ec1244081803621d48da8013239a01a402a85bb0b6a16241ae9283002a18d404094630112322cb468c7d02aa2e7c653810a81131a546454081803621d48da8013239a01a43d880810d2a2cea040c069003621d48da87b114e2005400d887523ca01a48da87b107ee02040f18b06810301a400d8875236a1ec400991cd00aa172c2e4858910f6209c43e882f0d96196431a89cd168e23bc47982b72e7a020449e4013802640140498013011201a400d8875236a48fc8f28015004e18d47138b0d14ee078c1b24093802601a402a85bb0b6a005401394631929004e0498069003621d48da858906c200540138c7706aa01a402a85c1169616ec2da801b10ea46d491f85450b120d74608894512822864a41840703722f5c00c80c30025024e03480550b7616d400d8875236a48fc2a28589002a009c2d68c7706ba304450c8157080e2f5a02ac069003621d48da923f0a8a21ec413887d105e1b2c32c80150c6a4e0c292805481130054013835f200a01a400a8027069e056a02ac069003621d48da923f0a8a21ec413887d105e1b2c32c80150c6a538402a9382802701a4365801b10f6209c40284d9002611a442e964b2ce6050c43e882f0cb218d42e485cb01030bfc6e7401b89920d3c8f480bd00d213241a7816323d214941a486cb002a009c1328c7700320d7c54c86950332046456a81cb0142006a034c08100d256ca040c069002a009c32c826f017d01a600a86350cb2009c0349005191e1b545d1834d1dce53aa034c0150cb2007c1a4835509922e8c94f82a1069a01a40f18ac080d309bc54c405589aa113201dc0b30b11008e06180b10729005600a803b06b2008c11d8ade807731e4180852908d6008c15c80550dae393a011c09317d9005602a8023012600ec034863f01020cc4602894d0daa005405a408180aa00ec03481d3004631e40408317019216ca040cc7900aa00ec0348235058e0f2c2b58469127501a601d82c70796024c1168abf153100ee049802300aa31e401d80a9010201a454c8a0b01562b5a040c03b015231e4049802300aa0c5c04f833080d300ec05480550126008c2bd834f0476301453d86d510ea46d4034403b98f2024c011805516fa2ec41938a8d017616ca011c05508e2058442492d524be0064292810918f2008c19980a307e6001c0448081087600ea051c3cb0cb2028c55f8bec80ab0154049c36901dd01560848301000601540664069acc2493202acbed00aa0a845464055933a015404980cf17da2e74643800700d22cfc64f81690609033e03186bf0dc21bfa066c00317de2f04150830081470f2c05140c9a3ca0e22062c399052e09f205fcabb017b14a455c40bb82721f2a05bc235047208fa057c1ad069e071a055c75f29e100960c080172da6009408380ab01d200fa051c0a3045900ee2da833a803302bc8028c31003202bc12c803b006230ac31a87831c4e1c445828a6f10ea47940f18027185a1cac596403b9862006412c803b016e0d3415b80f7166a009c36580bb165902de61880b700760064582825906c61984134403b970a0adc618854500220064057825900762cb4537854701fe30b40aa83692d1900ee12c834d0f3e133455a4019815e30c400c803b0a8e0084616403b986200642a28011185d006600c8c31004e30ba00cc0af0032031c61680bf04b100660578c31007602bc12c80bd003230b405fc72b185502f612c80bd174631ac1a686d3124601ea05ec2590d9602ee9c48c2a815f000c12c8bdb05422e2c001825917b60a8405780b7804e2e22057cbdb06c21b5c12c8003015e08c4615408f88da0adc0de832908de1cda01dc0311be20aec1538065011e00ea059c8870f920ca2054c007263d02160698d9480fb3c8c78282fd1e6901ce02b8072804f1534008d27f002207e4013807d2bf2567c19b407d8022058468840118e160044054853316ae1a9435c86ad0ac615840a7813f2bce0db40fe9430802301f4385853316ae157c35286ad002204fa03ec533010a009cacf96fb02c201f400194d48163030c29383f8815f0adc46340abacd20602053cd811ec90296236967b0229028e3dd8330814313643d9409f8ebe16b2009c69b05661632003c007002500e601c801281330264009409d817e004a04dc111002501963348064812b02dc009406180c2004a018c031002500d601a8012805700ac00940938cca004a00bc017002502461288012811f19a4283408da602004a045c66904bd00f601e8012811318c400940878cd2249a041c66911a10206afe801280ff2694009407bad1e004a03ac8450025)))) (q (q (ReplayFast.packedGroup 5 0x553c8594013801a001c7f88f1920fe5b141309077007200f2005c015001a007c00382c7002614f4024807300fe0164a38965f2a2205dc36192290dee28ec62e84130ea21244502800b2525004e0068019000200e41ff864100022f34006801f06921c5c43a91e5002600ca002c00d00f500060068015000e0b1c3758091013a005c033803100c6012c02f8099013651cc00094bd140a0014022805b00ba011c03784ed009e00340038455026e067403d819503361bdc99880d1182e06d494994bb0ef631649648f4121f230f486c4005801a005404e8099000e0b1c03194bd140a1bac02f8001012251cc025803100ce005c04a805129761bec37c8005027e032c62e84910ea2040c2a5929280270d74a5b400d802a009c0068299004e000c006863517360a840e88beb00362cf2006c0150042004c006802d00060eb41d9838107060adc36a91cd111202944fd893c8043004c006802d000618d4395970710ea46d48f28b990b5a1f445f4801b1675004e32c800d041e008400c8d37002631d2010c021041e1964006802f000637c413c80831e2e021c01d904b035e1dec964800d1be21b8c1b480291e72558476b80b903b60afa01dc2f50c6a0134812803b2dda0382026c00d0dc60da417a86eb0ece086c01d8dd31ede48c41ad83528077003437581af028e4a3a010c021005f10fc1074021802a006e00682bb0b321c140f68065025601da009c02d00290036006801306e1003600983ff200a00540098027003600ec1b486cb04fe003415b802106ae136423484a903aa08941a8946329ae080c9c380531395006e01d83690d9619640099005005e23b426c8547239a16d4931888900322034b77811f06160d6c0f495492b32006c1e3886d28c6022a017c04d200a00ec2358369002a004c0178055004208f405782b70c7208d4090865b05ce0884a3194d704064e1c0f380538bb204ac0298f2880ab0da400a8013072608fc09986e90a9e12ec15b80b70c720d2c239812109a60ef41cd402f84ba0134802803b005e0da43658015056e0d8c3d8808911120d2416880af127a0204b4696711add01368028369002a004c02682832d1a00840aa8399078229b2026c013200a00ec365865911da13642a385b50b76099c13b83b128c616c41cc81e9018a21b201dc013041d00be0178015004e004c01d82f928c6031c2da83b519b900ee1b48015004e004c2dd963f03ca33740f483b10a8a491c1da402f802a009c0178055007601a40268c7680770da400a80130d2a5a3410b815506c600ea034c02f00260862026c05506d2401400991cd1112221c3e4806906c611b43658547101a) (ReplayFast.packedGroup 4 0x240c04005801a00cc0068015000a007c1a48001001600441ae802b0032008c1ff86410e2e21d48f291c3165d002e00f800d002a003c086802706d600041ae802b00320d241ff82b70016190454c80130a560592009c2b70672289418c85f4801f003400a8195003a0004003803f004e0d7421d802b0032060c0c08349015a0ffc32082b701861c5c0ee83388017030c4344001802a009c0068039001e006400580010045003e00a800d0016149400f8007058e1014024807300fe0164a38965f017254440b881770d8648a451d800f002601046908c1d1e1e30347f6903f0882025c6c087f5026e4b2421c844f0181004e006801300da05046a08ef5010a3d5a009c00d000e28ec0da87810ff6004caa7912680273ccc3918ffc801f00540068007009201cc005852500fe51c4a888a3b00b2597c91482c70d86007c0bb817100ae1014009800f028e06d43c087a9002e34ac33d8ef70546098401c803d1ef5005e0068007147606d43c087fb0881003e00a800d080a015c024807300161494003807f28e2544400f817102ee0b1cb2f86c300b248a400980710a8a01d400080411a42307460680a7064223945608b43097a003c1834013801a001c01b814305a6004c0208d21183a360480d4013801a0b4c0a18007147606d43c087fb0026)) (q (ReplayFast.packedGroup 3 0x7c0b68ad9013a01840b88455002206d4007877b1f9e3e24769876b00163362008c015001a0014000870501360b1c0358007006a01140048191031a007c0b68061013a2ef43a8400f802a003400280010e0a026c163806b000e00d402280090322063400f816d15b20274030817108aa10f437581b513fa1e043d480430546002c74a81ff04c25524762400b802a0034002809d000e00043828061003e0b1c0358035008a00240b88455013606340b68ad9036a10f40c8804300161dec964824b2ac23c6caa4807c801700340da877d257e06c4796972b1d950026006801509e20184033800924620092004d4b31136) (q (ReplayFast.packedGroup 2 0x340018001000a001c00c804900e62a143cf8b06800f000c0008b97000200340028003003e2a14019835d069214b417888fb10ea2de48da8031011a001a002c005263e00041c0400780022e8c5988b068003003401c8000800b00340034001801a005400080050e0a026c163806b000e00d40228009031a) (ReplayFast.packedGroup 0 0x2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33661 : (runProg 6 (evenMask 217) (s33661,get4 s33661 0) p33661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h39 h48 h58 h63 h64 h78 h79 h86 h92 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u93 := (R u29 Z1447 29)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s33661 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3707,(R (R (R Z7352 u64 64) u92 92) u128 128),(R u1 Z4 1)⟩,⟨Z958,Z4604,Z958,Z958⟩,⟨(R u117 Z1914 117),(R Z5471 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2724 53),Z6430,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z167 68),Z3879,Z7506,(R u68 Z167 68)⟩,⟨Z1169,(R Z5073 u86 86),Z1169,Z1169⟩,⟨Z2141,(R (R (R Z5714 u39 39) u103 103) u106 106),Z2141,Z2141⟩,⟨Z2901,(R (R Z6686 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z421 65),Z4235,(R (R Z7677 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1363,(R Z5188 u86 86),Z1363,Z1363⟩,⟨Z2299,Z5823,Z2299,Z2299⟩,⟨(R (R Z3101 u92 92) u128 128),Z6905,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4498,Z7810,(R (R u78 Z700 78) u80 80)⟩,⟨(R u1 Z1666 1),Z5323,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2582 u58 58),(R (R Z6168 u64 64) u128 128),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3472,(R (R Z7117 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3739,(R Z7408 u80 80),(R u65 Z26 65)⟩,⟨(R u4 Z989 4),(R Z4649 u48 48),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1961,Z5499,Z1961,Z1961⟩,⟨(R u117 Z2744 117),(R Z6498 u92 92),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4122 u86 86),Z7535,(R u65 Z212 65)⟩,⟨(R Z1203 u32 32),(R Z5096 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2200,(R (R (R Z5734 u39 39) u48 48) u103 103),Z2200,Z2200⟩,⟨(R u121 Z2931 121),Z6740,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4293,(R (R (R Z7711 u64 64) u92 92) u128 128),(R Z514 u15 15)⟩,⟨Z1410,Z5218,Z1410,Z1410⟩,⟨Z2346,Z5860,Z2346,Z2346⟩,⟨(R Z3207 u128 128),Z6964,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R (R (R Z4525 u39 39) u48 48) u103 103),Z7843,(R (R u79 Z753 79) u80 80)⟩,⟨Z1738,(R (R Z5369 u39 39) u103 103),Z1738,Z1738⟩,⟨Z2639,(R Z6234 u80 80),Z2639,Z2639⟩,⟨Z3534,Z7154,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3795,(R (R Z7438 u80 80) u92 92),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z1070 u86 86) u93 93),Z4680,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R (R Z2051 u39 39) u48 48),(R Z5668 u106 106),(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,⟨(R u53 Z2761 53),Z6550,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z4164 u48 48) u86 86),Z7576,(R Z304 u39 39)⟩,⟨(R u121 Z1276 121),(R (R (R Z5145 u39 39) u86 86) u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2225,(R Z5764 u106 106),Z2225,Z2225⟩,⟨(R u121 Z2976 121),Z6803,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4337,Z7745,(R u4 Z557 4)⟩,⟨(R (R u29 Z1470 29) u61 61),(R (R Z5262 u39 39) u103 103),(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨(R u78 Z2394 78),Z6006,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3341,Z7018,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4546 u39 39) u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1814 u103 103),(R Z5397 u48 48),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2677,(R Z6326 u80 80),Z2677,Z2677⟩,⟨Z3583,Z7205,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3840,(R (R (R Z7467 u64 64) u80 80) u128 128),(R u4 Z149 4)⟩,⟨Z1135,Z4714,Z1135,Z1135⟩,⟨(R Z2080 u103 103),Z5693,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u63 (R u53 Z2821 53) 63),Z6630,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R u68 Z361 68),Z4196,Z7627,(R u68 Z361 68)⟩,⟨Z1320,(R Z5166 u86 86),Z1320,Z1320⟩,⟨(R Z2267 u48 48),(R Z5786 u106 106),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 Z3028 121),Z6861,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R (R Z4472 u39 39) u103 103),(R (R Z7786 u64 64) u128 128),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5290,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R Z6098 u64 64) u128 128),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3413,(R (R Z7071 u80 80) u92 92),Z3413,Z3413⟩⟩,⟨⟨(R Z913 u86 86),(R Z4573 u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1851 68),(R Z5447 u48 48),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2699,Z6374,Z2699,Z2699⟩,⟨Z3641,(R (R Z7277 u64 64) u128 128),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3713,(R (R Z7382 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z967,(R Z4622 u48 48),Z967,Z967⟩,⟨Z1935,Z5477,Z1935,Z1935⟩,⟨(R u53 Z2729 53),Z6442,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3883,(R Z7512 u92 92),(R u68 Z171 68)⟩,⟨Z1176,(R Z5079 u86 86),Z1176,Z1176⟩,⟨Z2151,(R (R Z5719 u39 39) u103 103),Z2151,Z2151⟩,⟨Z2908,(R (R Z6700 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z428 65),Z4245,(R (R Z7686 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1387,(R Z5198 u106 106),Z1387,Z1387⟩,⟨Z2310,Z5830,Z2310,Z2310⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6928,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4506,(R (R Z7817 u64 64) u128 128),(R (R u78 Z704 78) u80 80)⟩,⟨(R u65 Z1694 65),Z5355,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2601,Z6182,Z2601,Z2601⟩,⟨Z3489,(R Z7124 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R Z7414 u80 80),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),(R Z4653 u48 48),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1966,Z5506,Z1966,Z1966⟩,⟨(R u117 Z2749 117),(R Z6510 u92 92),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4142 u86 86),Z7546,(R u65 Z219 65)⟩,⟨(R u96 Z1216 96),(R (R (R Z5127 u39 39) u86 86) u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2210,(R (R Z5741 u39 39) u103 103),Z2210,Z2210⟩,⟨(R u121 Z2935 121),Z6752,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z520 79),Z4302,(R Z7719 u92 92),(R u79 Z520 79)⟩,⟨Z1418,(R Z5248 u106 106),Z1418,Z1418⟩,⟨Z2354,Z5954,Z2354,Z2354⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6974,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4529 u39 39) u103 103),(R (R Z7850 u64 64) u128 128),(R u79 Z757 79)⟩,⟨Z1761,(R (R Z5375 u48 48) u106 106),Z1761,Z1761⟩,⟨Z2659,Z6270,Z2659,Z2659⟩,⟨Z3548,Z7167,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3806,(R (R Z7442 u80 80) u92 92),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1087,Z4684,Z1087,Z1087⟩,⟨(R (R Z2055 u39 39) u48 48),Z5676,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u117 Z2781 117),(R (R Z6566 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4168 u86 86),(R Z7586 u92 92),(R Z330 u103 103)⟩,⟨Z1290,(R (R (R Z5150 u48 48) u86 86) u106 106),Z1290,Z1290⟩,⟨Z2236,(R (R Z5769 u48 48) u106 106),Z2236,Z2236⟩,⟨Z2999,Z6823,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z564 4),(R Z4341 u48 48),(R (R Z7753 u64 64) u128 128),(R u4 Z564 4)⟩,⟨Z1500,(R Z5269 u106 106),Z1500,Z1500⟩,⟨(R (R (R Z2423 u15 15) u39 39) u48 48),Z6022,(R (R (R Z2423 u15 15) u39 39) u48 48),(R (R (R Z2423 u15 15) u39 39) u48 48)⟩,⟨Z3355,Z7031,Z3355,Z3355⟩⟩,⟨⟨Z859,(R Z4556 u106 106),Z859,Z859⟩,⟨Z1818,Z5403,Z1818,Z1818⟩,⟨Z2683,(R Z6338 u80 80),Z2683,Z2683⟩,⟨Z3591,(R (R Z7226 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3859,(R Z7477 u80 80),(R u4 Z153 4)⟩,⟨Z1153,Z4724,Z1153,Z1153⟩,⟨(R u57 Z2086 57),Z5698,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2859,Z6646,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4212 u39 39) u103 103),(R Z7637 u92 92),(R u68 Z373 68)⟩,⟨(R Z1335 u92 92),(R Z5170 u86 86),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2275,Z5793,Z2275,Z2275⟩,⟨(R u121 Z3041 121),(R (R Z6873 u64 64) u128 128),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u79 Z640 79),Z4480,Z7791,(R u79 Z640 79)⟩,⟨(R u96 (R u79 Z1585 79) 96),Z5298,(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2507,Z6118,Z2507,Z2507⟩,⟨Z3420,(R Z7077 u80 80),Z3420,Z3420⟩⟩,⟨⟨Z917,(R Z4579 u106 106),Z917,Z917⟩,⟨(R u68 Z1859 68),(R (R Z5455 u39 39) u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2704,Z6386,Z2704,Z2704⟩,⟨Z3651,(R (R Z7292 u64 64) u128 128),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3726,(R (R Z7394 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),Z4629,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1945,Z5483,Z1945,Z1945⟩,⟨(R (R u53 Z2736 53) u61 61),Z6468,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z175,Z3907,(R Z7518 u92 92),Z175⟩,⟨Z1181,(R Z5084 u86 86),Z1181,Z1181⟩,⟨(R Z2160 u58 58),(R (R Z5723 u39 39) u103 103),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z2920 57),Z6719,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4270 u39 39) u103 103),(R Z7697 u92 92),(R Z461 u14 14)⟩,⟨(R Z1391 u92 92),Z5204,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2319 u61 61),(R Z5839 u48 48),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z6940 u80 80),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4516 u39 39) u103 103) u106 106),(R (R Z7829 u64 64) u128 128),(R u79 Z745 79)⟩,⟨Z1712,Z5359,Z1712,Z1712⟩,⟨Z2608,Z6206,Z2608,Z2608⟩,⟨Z3498,Z7137,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,(R (R Z7423 u80 80) u92 92),(R u65 Z34 65)⟩,⟨Z1023,(R Z4665 u48 48),Z1023,Z1023⟩,⟨Z1972,(R (R (R Z5656 u39 39) u48 48) u103 103),Z1972,Z1972⟩,⟨Z2753,(R Z6524 u92 92),Z2753,Z2753⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4149 u86 86) u106 106),Z7554,(R Z250 u14 14)⟩,⟨(R Z1231 u86 86),(R Z5132 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2215,(R (R Z5748 u39 39) u103 103),Z2215,Z2215⟩,⟨(R u121 Z2939 121),(R (R Z6778 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4322,(R (R (R Z7726 u64 64) u92 92) u128 128),(R u79 Z532 79)⟩,⟨(R u29 Z1449 29),Z5253,(R u29 Z1449 29),(R u29 Z1449 29)⟩,⟨Z2377,(R Z5970 u80 80),Z2377,Z2377⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z6981 u64 64) u128 128),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R Z4536 u39 39) u103 103),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1765,(R Z5383 u48 48),Z1765,Z1765⟩,⟨Z2663,(R Z6294 u80 80),Z2663,Z2663⟩,⟨Z3568,Z7182,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3828,(R (R (R Z7452 u64 64) u80 80) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1097,Z4688,Z1097,Z1097⟩,⟨Z2070,Z5681,Z2070,Z2070⟩,⟨(R u117 Z2787 117),Z6585,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4177 u86 86),Z7601,(R u4 Z340 4)⟩,⟨Z1300,(R (R Z5154 u86 86) u106 106),Z1300,Z1300⟩,⟨Z2240,(R Z5775 u106 106),Z2240,Z2240⟩,⟨(R u57 Z3003 57),(R Z6833 u92 92),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4346,Z7763,(R u68 Z587 68)⟩,⟨Z1518,(R Z5274 u106 106),Z1518,Z1518⟩,⟨(R u79 Z2440 79),(R Z6042 u80 80),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3373,(R Z7038 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z877,(R (R Z4563 u48 48) u106 106),Z877,Z877⟩,⟨(R u4 Z1828 4),Z5408,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2691,(R (R (R Z6346 u64 64) u80 80) u128 128),Z2691,Z2691⟩,⟨Z3596,(R Z7245 u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3866,(R (R (R Z7485 u64 64) u80 80) u128 128),(R u4 Z158 4)⟩,⟨Z1157,(R (R (R Z5062 u39 39) u86 86) u103 103),Z1157,Z1157⟩,⟨(R u121 Z2121 121),Z5703,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2880 u64 64),Z6666,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4218,(R (R Z7651 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1339,(R (R Z5175 u48 48) u86 86),Z1339,Z1339⟩,⟨Z2287,(R Z5800 u48 48),Z2287,Z2287⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R Z6883 u64 64) u128 128),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4488 u48 48),Z7797,(R u78 Z686 78)⟩,⟨(R u96 (R (R Z1653 u80 80) u92 92) 96),Z5305,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u96 (R (R Z1653 u80 80) u92 92) 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6140,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3427,Z7085,Z3427,Z3427⟩⟩,⟨⟨Z938,(R Z4583 u106 106),Z938,Z938⟩,⟨(R u68 Z1864 68),(R (R Z5459 u39 39) u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2710,(R (R Z6400 u64 64) u128 128),Z2710,Z2710⟩,⟨Z3675,Z7313,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R Z7402 u80 80),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),Z4637,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1950,(R Z5490 u48 48),Z1950,Z1950⟩,⟨(R u117 Z2740 117),(R (R Z6489 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z3930 u39 39) u103 103),Z7526,(R u65 Z202 65)⟩,⟨Z1189,(R (R (R Z5091 u39 39) u86 86) u103 103),Z1189,Z1189⟩,⟨Z2193,(R (R Z5729 u39 39) u103 103),Z2193,Z2193⟩,⟨(R u57 Z2927 57),Z6732,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4282,(R (R (R Z7704 u64 64) u92 92) u128 128),(R u78 Z472 78)⟩,⟨Z1398,(R Z5212 u106 106),Z1398,Z1398⟩,⟨Z2336,(R Z5848 u48 48),Z2336,Z2336⟩,⟨(R (R Z3184 u58 58) u64 64),Z6952,(R (R Z3184 u58 58) u64 64),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4520 u39 39) u103 103),Z7837,(R u79 Z749 79)⟩,⟨Z1726,(R (R Z5364 u39 39) u103 103),Z1726,Z1726⟩,⟨Z2613,Z6222,Z2613,Z2613⟩,⟨Z3505,Z7143,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3786,(R Z7432 u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 (R u29 Z1038 29) 53),Z4673,(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨Z1976,(R (R Z5661 u39 39) u103 103),Z1976,Z1976⟩,⟨(R u53 Z2757 53),Z6533,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4154 u86 86),(R (R Z7563 u64 64) u128 128),(R u78 Z269 78)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R (R (R Z5138 u39 39) u86 86) u103 103) u106 106),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2220,(R Z5759 u106 106),Z2220,Z2220⟩,⟨(R u121 Z2944 121),(R Z6789 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4329 u106 106),(R (R (R Z7731 u64 64) u92 92) u128 128),(R u4 Z548 4)⟩,⟨(R u29 Z1458 29),(R (R (R Z5258 u39 39) u103 103) u106 106),(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨(R u78 Z2384 78),Z5990,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3325,(R (R (R Z6991 u64 64) u92 92) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4541 u39 39) u103 103),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1790 u39 39),Z5391,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2668,(R Z6310 u80 80),Z2668,Z2668⟩,⟨Z3575,(R (R Z7191 u80 80) u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3833,(R Z7462 u80 80),(R u4 Z145 4)⟩,⟨Z1101,Z4700,Z1101,Z1101⟩,⟨Z2076,(R Z5687 u48 48),Z2076,Z2076⟩,⟨(R u63 (R u53 Z2808 53) 63),Z6606,(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4183 u86 86),Z7614,(R u4 Z347 4)⟩,⟨(R Z1311 u58 58),(R Z5159 u86 86),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2245,(R Z5780 u106 106),Z2245,Z2245⟩,⟨(R u57 Z3013 57),(R (R Z6847 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u29 Z619 29),Z4362,Z7771,(R u29 Z619 29)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5283,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2485,Z6078,Z2485,Z2485⟩,⟨Z3385,Z7062,Z3385,Z3385⟩⟩,⟨⟨Z888,(R Z4568 u106 106),Z888,Z888⟩,⟨(R u4 Z1836 4),Z5413,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2695,(R Z6358 u92 92),Z2695,Z2695⟩,⟨Z3633,Z7262,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3875,Z7499,(R u68 Z163 68)⟩,⟨Z1162,(R (R Z5066 u48 48) u86 86),Z1162,Z1162⟩,⟨(R u121 Z2128 121),(R (R (R (R Z5710 u39 39) u48 48) u103 103) u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2892,Z6674,Z2892,Z2892⟩⟩,⟨⟨(R u1 Z398 1),(R Z4228 u48 48),Z7669,(R u1 Z398 1)⟩,⟨Z1346,(R Z5180 u86 86),Z1346,Z1346⟩,⟨(R Z2292 u106 106),Z5814,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3086,Z6898,Z3086,Z3086⟩⟩,⟨⟨(R u78 Z696 78),Z4493,Z7805,(R u78 Z696 78)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),(R (R Z5316 u39 39) u103 103),(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6154,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3445,(R (R Z7094 u64 64) u128 128),Z3445,Z3445⟩⟩,⟨⟨Z950,(R Z4596 u48 48),Z950,Z950⟩,⟨(R Z1893 u39 39),(R Z5464 u106 106),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2716,Z6414,Z2716,Z2716⟩,⟨Z3691,Z7339,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R (R Z7361 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z961,Z4608,Z961,Z961⟩,⟨(R u117 Z1917 117),Z5473,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2725 53),Z6434,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z168 68),Z3880,Z7508,(R u68 Z168 68)⟩,⟨Z1172,(R Z5076 u86 86),Z1172,Z1172⟩,⟨Z2145,(R (R (R Z5715 u39 39) u103 103) u106 106),Z2145,Z2145⟩,⟨Z2904,Z6694,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z422 65),Z4238,(R (R Z7681 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1364,(R Z5190 u86 86),Z1364,Z1364⟩,⟨Z2302,Z5825,Z2302,Z2302⟩,⟨(R Z3102 u92 92),Z6910,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4501,Z7812,(R (R u78 Z701 78) u80 80)⟩,⟨(R u1 Z1668 1),Z5325,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2584 u58 58),Z6170,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3473,(R Z7120 u92 92),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3741,(R Z7409 u80 80),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),(R Z4650 u48 48),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1962,Z5500,Z1962,Z1962⟩,⟨(R u117 Z2745 117),(R Z6502 u92 92),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4125 u86 86),Z7537,(R u65 Z213 65)⟩,⟨(R Z1207 u32 32),(R Z5098 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2202,(R (R (R Z5735 u39 39) u48 48) u103 103),Z2202,Z2202⟩,⟨(R u121 Z2932 121),Z6744,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4294,(R Z7712 u92 92),(R Z515 u15 15)⟩,⟨(R Z1415 u32 32),Z5219,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2347,Z5864,Z2347,Z2347⟩,⟨(R Z3208 u128 128),Z6967,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R (R (R Z4526 u39 39) u48 48) u103 103),(R (R Z7845 u64 64) u128 128),(R (R u79 Z754 79) u80 80)⟩,⟨Z1744,(R (R Z5370 u39 39) u103 103),Z1744,Z1744⟩,⟨Z2648,Z6242,Z2648,Z2648⟩,⟨Z3540,Z7159,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3799,(R (R Z7439 u80 80) u92 92),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1078,Z4681,Z1078,Z1078⟩,⟨(R (R Z2052 u39 39) u48 48),(R Z5669 u106 106),(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u53 Z2762 53),Z6558,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R Z4165 u86 86),(R (R Z7577 u64 64) u128 128),(R (R Z306 u15 15) u39 39)⟩,⟨(R u121 Z1277 121),(R (R (R Z5146 u39 39) u86 86) u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2230,(R Z5765 u106 106),Z2230,Z2230⟩,⟨(R u121 Z2977 121),(R (R Z6805 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4338,Z7746,(R u4 Z560 4)⟩,⟨(R (R u29 Z1471 29) u61 61),(R (R Z5265 u39 39) u103 103),(R (R u29 Z1471 29) u61 61),(R (R u29 Z1471 29) u61 61)⟩,⟨(R Z2395 u106 106),Z6010,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3351,(R (R Z7021 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4547 u39 39) u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1815,(R Z5398 u48 48),Z1815,Z1815⟩,⟨Z2678,(R Z6330 u80 80),Z2678,Z2678⟩,⟨Z3585,(R (R Z7214 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3841,(R Z7472 u80 80),(R u4 Z150 4)⟩,⟨Z1137,Z4715,Z1137,Z1137⟩,⟨(R Z2081 u103 103),Z5694,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 Z2833 117),Z6634,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4206,(R (R Z7629 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1322,(R Z5167 u86 86),Z1322,Z1322⟩,⟨(R Z2268 u48 48),(R Z5789 u48 48),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u121 Z3029 121),(R (R Z6862 u64 64) u128 128),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4473 u106 106),Z7787,(R u78 Z632 78)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5292 u48 48),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R Z2504 u80 80) u128 128),(R (R Z6100 u64 64) u128 128),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3415,(R Z7073 u80 80),Z3415,Z3415⟩⟩,⟨⟨Z914,(R Z4574 u106 106),Z914,Z914⟩,⟨(R u68 Z1853 68),Z5450,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2700,Z6378,Z2700,Z2700⟩,⟨Z3642,(R (R Z7282 u64 64) u128 128),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3715,(R (R Z7387 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z968,(R Z4624 u48 48),Z968,Z968⟩,⟨Z1937,Z5479,Z1937,Z1937⟩,⟨(R u53 Z2731 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3884,(R Z7513 u92 92),(R u68 Z172 68)⟩,⟨Z1177,(R Z5080 u86 86),Z1177,Z1177⟩,⟨Z2154,(R (R Z5720 u39 39) u103 103),Z2154,Z2154⟩,⟨(R Z2909 u128 128),(R (R Z6708 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z436,Z4254,(R (R Z7687 u64 64) u128 128),Z436⟩,⟨(R Z1388 u92 92),Z5199,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2313,Z5833,Z2313,Z2313⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z6931 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z742 79),Z4507,Z7821,(R u79 Z742 79)⟩,⟨(R u65 Z1698 65),(R Z5356 u48 48),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,Z6184,Z2602,Z2602⟩,⟨Z3491,(R (R (R Z7127 u64 64) u92 92) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,(R Z7416 u80 80),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),(R Z4656 u48 48),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1968,(R (R (R Z5653 u39 39) u103 103) u106 106),Z1968,Z1968⟩,⟨(R u117 Z2750 117),(R Z6514 u92 92),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z225,(R (R (R Z4145 u39 39) u86 86) u103 103),Z7548,Z225⟩,⟨(R u96 Z1217 96),(R (R Z5128 u86 86) u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2212,(R (R Z5744 u39 39) u103 103),Z2212,Z2212⟩,⟨(R u121 Z2936 121),Z6758,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z525 79),Z4303,(R Z7720 u92 92),(R u79 Z525 79)⟩,⟨(R Z1419 u32 32),Z5249,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2356,Z5958,Z2356,Z2356⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6976,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4530 u39 39) u103 103),(R (R Z7851 u64 64) u128 128),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1762 u106 106),(R Z5376 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2660,Z6274,Z2660,Z2660⟩,⟨Z3550,(R (R Z7169 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3823,(R (R (R (R Z7443 u64 64) u80 80) u92 92) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,Z4685,Z1088,Z1088⟩,⟨(R Z2056 u48 48),Z5677,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2782 117),(R (R Z6568 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z334,(R Z4169 u86 86),(R (R (R Z7587 u64 64) u92 92) u128 128),Z334⟩,⟨Z1291,(R (R Z5151 u86 86) u106 106),Z1291,Z1291⟩,⟨Z2237,(R (R Z5770 u48 48) u106 106),Z2237,Z2237⟩,⟨(R u63 (R u57 Z3000 57) 63),Z6825,(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4342 u48 48),Z7756,(R u4 Z566 4)⟩,⟨(R u29 Z1505 29),(R (R Z5270 u48 48) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2428,(R (R Z6026 u64 64) u128 128),Z2428,Z2428⟩,⟨Z3357,(R (R Z7033 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z864,(R Z4557 u106 106),Z864,Z864⟩,⟨(R u4 Z1822 4),Z5404,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2684,(R Z6340 u80 80),Z2684,Z2684⟩,⟨Z3593,(R (R Z7237 u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3860,(R (R (R Z7478 u64 64) u80 80) u128 128),(R u4 Z154 4)⟩,⟨Z1154,(R Z5057 u86 86),Z1154,Z1154⟩,⟨(R u57 Z2089 57),Z5699,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2865,(R (R Z6650 u64 64) u128 128),Z2865,Z2865⟩⟩,⟨⟨(R u68 Z379 68),(R Z4213 u106 106),(R Z7639 u92 92),(R u68 Z379 68)⟩,⟨(R Z1336 u92 92),(R (R Z5172 u48 48) u86 86),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2276,Z5794,Z2276,Z2276⟩,⟨Z3052,Z6878,Z3052,Z3052⟩⟩,⟨⟨(R u78 Z683 78),Z4481,(R (R Z7793 u64 64) u128 128),(R u78 Z683 78)⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5299,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6126 u92 92),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3422,(R Z7078 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z919,(R Z4580 u106 106),Z919,Z919⟩,⟨(R u68 Z1860 68),(R (R Z5456 u39 39) u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2705,Z6390,Z2705,Z2705⟩,⟨Z3661,(R Z7295 u80 80),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3727,(R (R Z7397 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),Z4630,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1946,Z5484,Z1946,Z1946⟩,⟨(R u117 Z2737 117),Z6482,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3910,(R Z7520 u92 92),(R u1 Z176 1)⟩,⟨Z1182,(R Z5085 u86 86),Z1182,Z1182⟩,⟨(R Z2161 u58 58),(R (R (R Z5725 u39 39) u48 48) u103 103),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u57 Z2921 57),Z6725,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4272 u39 39) u103 103),(R Z7701 u92 92),(R Z462 u14 14)⟩,⟨(R Z1392 u92 92),Z5206,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2320 u61 61),(R Z5841 u48 48),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z6942 u80 80),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4517 u39 39) u103 103),(R (R Z7831 u64 64) u128 128),(R u79 Z746 79)⟩,⟨Z1717,Z5360,Z1717,Z1717⟩,⟨Z2609,Z6210,Z2609,Z2609⟩,⟨Z3500,Z7140,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3782,(R Z7426 u80 80),Z35⟩,⟨(R u53 Z1027 53),(R Z4666 u48 48),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1973,(R (R Z5657 u39 39) u103 103),Z1973,Z1973⟩,⟨(R u53 Z2754 53),(R Z6526 u92 92),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z251,(R (R Z4150 u86 86) u106 106),(R (R Z7556 u64 64) u128 128),Z251⟩,⟨Z1235,(R Z5134 u86 86),Z1235,Z1235⟩,⟨Z2216,(R (R Z5750 u39 39) u103 103),Z2216,Z2216⟩,⟨(R u121 Z2941 121),(R Z6781 u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z4325 u39 39) u103 103),(R Z7727 u92 92),(R u79 Z538 79)⟩,⟨(R u29 Z1450 29),Z5254,(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨(R u78 Z2378 78),Z5974,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3317,(R Z6986 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R (R Z4537 u39 39) u103 103),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R Z1787 u39 39),Z5386,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2665,(R Z6298 u80 80),Z2665,Z2665⟩,⟨Z3569,Z7184,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3829,(R Z7456 u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,Z4693,Z1098,Z1098⟩,⟨Z2071,Z5682,Z2071,Z2071⟩,⟨(R Z2805 u86 86),Z6588,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4178 u86 86),Z7602,(R u4 Z341 4)⟩,⟨Z1302,(R (R Z5155 u86 86) u106 106),Z1302,Z1302⟩,⟨Z2241,(R Z5776 u106 106),Z2241,Z2241⟩,⟨(R u63 (R u57 Z3010 57) 63),(R Z6835 u92 92),(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z4350,(R (R Z7765 u64 64) u128 128),(R (R Z595 u80 80) u92 92)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5275 u106 106),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6050,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3375,(R Z7042 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z882,(R (R Z4564 u48 48) u106 106),Z882,Z882⟩,⟨(R u4 Z1831 4),Z5409,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2692,(R (R (R Z6348 u64 64) u80 80) u128 128),Z2692,Z2692⟩,⟨Z3603,(R (R (R Z7247 u64 64) u92 92) u128 128),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3868,(R (R (R Z7487 u64 64) u80 80) u128 128),(R u68 Z160 68)⟩,⟨Z1158,(R (R Z5063 u86 86) u106 106),Z1158,Z1158⟩,⟨(R u121 Z2123 121),Z5705,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2881 u64 64),(R (R Z6669 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4219,(R (R Z7659 u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R Z1340 u92 92),(R (R Z5176 u48 48) u86 86),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R Z2289 u106 106),Z5805,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R Z3074 u58 58) u64 64),Z6889,(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z4489,Z7799,(R u78 Z687 78)⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),Z5308,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6142,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3428,Z7087,Z3428,Z3428⟩⟩,⟨⟨Z940,Z4589,Z940,Z940⟩,⟨Z1871,(R (R Z5460 u39 39) u103 103),Z1871,Z1871⟩,⟨Z2713,Z6402,Z2713,Z2713⟩,⟨Z3677,(R (R Z7319 u64 64) u128 128),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R Z7404 u80 80),(R u65 Z23 65)⟩,⟨(R u4 Z984 4),Z4638,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1951,(R Z5492 u48 48),Z1951,Z1951⟩,⟨(R u117 Z2741 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z3934 u106 106),Z7527,(R u65 Z206 65)⟩,⟨Z1192,(R (R Z5092 u86 86) u106 106),Z1192,Z1192⟩,⟨Z2194,(R (R Z5730 u39 39) u103 103),Z2194,Z2194⟩,⟨(R u57 Z2928 57),(R Z6733 u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4286 u48 48),(R Z7706 u92 92),(R u78 Z478 78)⟩,⟨Z1403,Z5214,Z1403,Z1403⟩,⟨Z2342,Z5853,Z2342,Z2342⟩,⟨Z3203,Z6955,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4521 u39 39) u103 103),(R (R Z7839 u64 64) u128 128),(R u79 Z750 79)⟩,⟨Z1729,(R (R Z5365 u39 39) u103 103),Z1729,Z1729⟩,⟨Z2623,Z6226,Z2623,Z2623⟩,⟨Z3527,(R (R Z7144 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3787,(R (R (R Z7433 u64 64) u80 80) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1039 53),Z4674,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2030,(R (R Z5665 u48 48) u106 106),Z2030,Z2030⟩,⟨(R u53 Z2758 53),Z6538,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4158 u86 86),(R (R Z7565 u64 64) u128 128),(R Z277 u86 86)⟩,⟨(R u121 Z1265 121),(R (R (R Z5140 u39 39) u86 86) u103 103),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2221,(R (R Z5761 u48 48) u106 106),Z2221,Z2221⟩,⟨(R u121 Z2945 121),(R (R (R Z6792 u64 64) u80 80) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4330 u106 106),(R (R (R Z7732 u64 64) u92 92) u128 128),(R u4 Z551 4)⟩,⟨(R u29 Z1459 29),(R (R Z5259 u39 39) u103 103),(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨Z2388,Z5994,Z2388,Z2388⟩,⟨Z3327,Z6997,Z3327,Z3327⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4542 u39 39) u103 103),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1799,Z5393,Z1799,Z1799⟩,⟨Z2671,(R Z6313 u80 80),Z2671,Z2671⟩,⟨Z3577,(R Z7193 u80 80),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3835,(R Z7463 u80 80),(R u4 Z146 4)⟩,⟨Z1102,Z4701,Z1102,Z1102⟩,⟨(R Z2077 u103 103),(R Z5688 u48 48),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u53 Z2810 53),Z6622,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4184 u86 86),(R (R Z7617 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R Z1312 u58 58),(R Z5161 u86 86),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2256,(R Z5781 u106 106),Z2256,Z2256⟩,⟨(R u57 Z3014 57),Z6850,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4364,Z7772,(R (R Z621 u14 14) u15 15)⟩,⟨(R u78 Z1545 78),(R Z5285 u48 48),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2491,Z6082,Z2491,Z2491⟩,⟨Z3386,(R (R Z7067 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨Z899,(R Z4569 u106 106),Z899,Z899⟩,⟨(R u4 Z1837 4),(R (R Z5443 u39 39) u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2696,Z6362,Z2696,Z2696⟩,⟨Z3635,(R (R Z7264 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3876,(R (R Z7500 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1163,(R Z5067 u86 86),Z1163,Z1163⟩,⟨(R Z2131 u106 106),(R (R (R Z5711 u39 39) u103 103) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2895,Z6678,Z2895,Z2895⟩⟩,⟨⟨(R u1 Z404 1),Z4230,Z7671,(R u1 Z404 1)⟩,⟨Z1347,(R Z5181 u86 86),Z1347,Z1347⟩,⟨Z2293,(R Z5817 u48 48),Z2293,Z2293⟩,⟨Z3092,(R (R Z6900 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u78 Z697 78),Z4494,Z7806,(R u78 Z697 78)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),Z5319,(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128)⟩,⟨Z2560,Z6158,Z2560,Z2560⟩,⟨Z3469,Z7101,Z3469,Z3469⟩⟩,⟨⟨Z952,Z4598,Z952,Z952⟩,⟨(R u117 Z1903 117),(R Z5465 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2718,Z6422,Z2718,Z2718⟩,⟨Z3692,(R (R Z7342 u64 64) u128 128),Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3710,Z7365,(R u1 Z7 1)⟩,⟨Z964,Z4613,Z964,Z964⟩,⟨Z1924,(R Z5474 u48 48),Z1924,Z1924⟩,⟨(R u53 Z2726 53),Z6438,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z169 68),Z3881,Z7510,(R u68 Z169 68)⟩,⟨Z1174,(R (R (R Z5077 u39 39) u86 86) u103 103),Z1174,Z1174⟩,⟨Z2147,(R (R Z5717 u39 39) u103 103),Z2147,Z2147⟩,⟨(R Z2906 u128 128),(R (R Z6697 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4240,Z7682,(R u65 Z424 65)⟩,⟨Z1367,Z5196,Z1367,Z1367⟩,⟨Z2304,Z5826,Z2304,Z2304⟩,⟨(R (R Z3103 u92 92) u128 128),Z6913,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4502,(R (R Z7814 u64 64) u128 128),(R (R u78 Z702 78) u80 80)⟩,⟨(R u65 Z1689 65),(R (R Z5352 u39 39) u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2585 u58 58),(R Z6174 u80 80),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3475,(R Z7122 u92 92),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3750,(R (R (R Z7410 u64 64) u80 80) u128 128),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R Z4651 u48 48),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1963,Z5501,Z1963,Z1963⟩,⟨(R u117 Z2747 117),(R Z6506 u92 92),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4126 u86 86),(R (R Z7538 u64 64) u128 128),(R u65 Z214 65)⟩,⟨(R Z1208 u32 32),(R Z5099 u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2207,(R (R (R Z5736 u39 39) u48 48) u103 103),Z2207,Z2207⟩,⟨(R u121 Z2933 121),Z6745,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z517,Z4298,(R Z7714 u92 92),Z517⟩,⟨(R Z1416 u32 32),Z5220,(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨Z2348,Z5866,Z2348,Z2348⟩,⟨Z3209,(R (R Z6970 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R (R (R Z4527 u39 39) u48 48) u103 103),(R (R Z7847 u64 64) u128 128),(R (R u79 Z755 79) u80 80)⟩,⟨Z1750,(R (R Z5371 u39 39) u103 103),Z1750,Z1750⟩,⟨Z2649,Z6254,Z2649,Z2649⟩,⟨Z3546,Z7160,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z88,Z3801,(R (R Z7440 u80 80) u92 92),Z88⟩,⟨Z1079,Z4682,Z1079,Z1079⟩,⟨(R Z2053 u39 39),(R Z5670 u106 106),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2763 53),Z6562,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4166 u86 86),(R Z7582 u92 92),(R u79 Z315 79)⟩,⟨(R Z1282 u93 93),(R (R Z5148 u86 86) u106 106),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2233,(R Z5766 u106 106),Z2233,Z2233⟩,⟨(R u121 Z2979 121),Z6814,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4339,(R (R Z7747 u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R (R u29 Z1472 29) u61 61),(R (R Z5266 u39 39) u103 103),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨Z2401,Z6018,Z2401,Z2401⟩,⟨Z3352,(R (R Z7026 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4548 u39 39) u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1816 u103 103),(R Z5399 u48 48),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2680,(R Z6333 u80 80),Z2680,Z2680⟩,⟨Z3586,Z7220,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3854,(R (R (R Z7473 u64 64) u80 80) u128 128),(R u4 Z151 4)⟩,⟨Z1150,Z4721,Z1150,Z1150⟩,⟨Z2082,Z5695,Z2082,Z2082⟩,⟨(R u117 Z2836 117),Z6638,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4209 u39 39) u103 103),(R (R Z7631 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1331,(R Z5168 u86 86),Z1331,Z1331⟩,⟨Z2273,Z5790,Z2273,Z2273⟩,⟨(R u121 Z3039 121),(R (R Z6868 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4474 u106 106),Z7788,(R u78 Z634 78)⟩,⟨(R u63 Z1571 63),(R Z5294 u48 48),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6110 u80 80),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3417,(R Z7075 u80 80),Z3417,Z3417⟩⟩,⟨⟨(R Z915 u86 86),(R Z4577 u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1854 68),Z5452,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2701,Z6382,Z2701,Z2701⟩,⟨Z3645,Z7287,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R (R Z7391 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z969,Z4626,Z969,Z969⟩,⟨Z1939,(R Z5481 u48 48),Z1939,Z1939⟩,⟨(R u53 Z2732 53),(R (R Z6448 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3885,(R Z7514 u92 92),(R u68 Z173 68)⟩,⟨Z1178,(R (R Z5081 u48 48) u86 86),Z1178,Z1178⟩,⟨(R Z2157 u58 58),(R (R Z5721 u39 39) u103 103),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R Z2910 u128 128),(R (R Z6710 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z440,Z4266,(R Z7694 u92 92),Z440⟩,⟨(R Z1389 u92 92),Z5200,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2316 u61 61),Z5835,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3158,(R Z6934 u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4513 u39 39) u103 103) u106 106),(R (R Z7822 u64 64) u128 128),(R u79 Z743 79)⟩,⟨(R u65 Z1700 65),Z5357,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2606,Z6188,Z2606,Z2606⟩,⟨Z3493,Z7134,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,(R Z7419 u80 80),(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),(R Z4657 u48 48),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1969,(R (R Z5654 u39 39) u103 103),Z1969,Z1969⟩,⟨(R u117 Z2751 117),(R Z6518 u92 92),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z228,(R (R (R Z4146 u39 39) u86 86) u103 103),(R (R Z7551 u64 64) u128 128),Z228⟩,⟨(R u96 Z1226 96),(R Z5130 u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2213,(R (R Z5745 u39 39) u103 103),Z2213,Z2213⟩,⟨(R u121 Z2937 121),(R (R Z6763 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z526 79),Z4305,(R (R (R Z7722 u64 64) u92 92) u128 128),(R u79 Z526 79)⟩,⟨(R Z1420 u32 32),Z5250,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2365,Z5962,Z2365,Z2365⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6978,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z4532 u39 39) u103 103),(R (R Z7852 u64 64) u128 128),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R Z1763 u106 106),(R Z5378 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2661,(R (R Z6290 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3563,(R (R Z7171 u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3826,(R Z7449 u80 80),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1090,Z4686,Z1090,Z1090⟩,⟨Z2067,Z5678,Z2067,Z2067⟩,⟨(R u117 Z2784 117),Z6578,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4170 u86 86),Z7594,(R u4 Z335 4)⟩,⟨Z1296,(R (R Z5152 u86 86) u106 106),Z1296,Z1296⟩,⟨Z2238,(R (R Z5772 u48 48) u106 106),Z2238,Z2238⟩,⟨(R u57 Z3001 57),(R (R Z6828 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4343 u48 48),(R (R Z7758 u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R u29 Z1507 29),(R Z5271 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u79 Z2431 79),(R (R Z6028 u64 64) u128 128),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3359,(R (R Z7035 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z865,(R Z4558 u106 106),Z865,Z865⟩,⟨(R u4 Z1825 4),Z5405,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2689,(R Z6342 u80 80),Z2689,Z2689⟩,⟨Z3594,(R Z7242 u92 92),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3861,(R (R (R Z7482 u64 64) u80 80) u128 128),(R u4 Z156 4)⟩,⟨Z1155,(R Z5058 u86 86),Z1155,Z1155⟩,⟨(R u57 Z2095 57),Z5700,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2869,(R (R Z6652 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R Z384 u80 80),(R Z4214 u106 106),(R Z7641 u92 92),(R Z384 u80 80)⟩,⟨(R Z1337 u92 92),(R (R Z5173 u48 48) u86 86),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2278,(R Z5796 u48 48),Z2278,Z2278⟩,⟨Z3061,(R (R Z6880 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R u78 Z684 78),Z4482,(R (R Z7795 u64 64) u128 128),(R u78 Z684 78)⟩,⟨(R u79 Z1596 79),Z5301,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6130,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3424,(R Z7079 u80 80),Z3424,Z3424⟩⟩,⟨⟨Z926,(R Z4581 u106 106),Z926,Z926⟩,⟨(R u68 Z1862 68),(R (R (R Z5457 u39 39) u48 48) u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2707,Z6394,Z2707,Z2707⟩,⟨Z3671,(R (R Z7296 u80 80) u92 92),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,(R Z7399 u80 80),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),Z4632,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1948,Z5486,Z1948,Z1948⟩,⟨(R u117 Z2738 117),Z6484,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3914,(R (R (R Z7521 u64 64) u92 92) u128 128),(R u1 Z180 1)⟩,⟨Z1185,(R Z5086 u86 86),Z1185,Z1185⟩,⟨(R Z2162 u58 58),(R (R Z5727 u39 39) u103 103),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u57 Z2922 57),Z6727,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z464,(R Z4274 u106 106),(R Z7702 u92 92),Z464⟩,⟨Z1393,Z5210,Z1393,Z1393⟩,⟨(R Z2321 u61 61),(R Z5843 u48 48),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R (R Z6945 u64 64) u80 80) u128 128),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4518 u39 39) u103 103),(R (R Z7832 u64 64) u128 128),(R u79 Z747 79)⟩,⟨Z1720,Z5361,Z1720,Z1720⟩,⟨Z2610,Z6214,Z2610,Z2610⟩,⟨Z3501,Z7141,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3783,(R Z7428 u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 (R u29 Z1032 29) 53),(R Z4667 u48 48),(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨Z1974,(R (R Z5658 u39 39) u103 103),Z1974,Z1974⟩,⟨(R u53 Z2755 53),(R (R (R Z6530 u64 64) u92 92) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4151 u86 86) u106 106),Z7561,(R Z254 u14 14)⟩,⟨(R u57 Z1239 57),(R Z5135 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2217,(R (R Z5754 u48 48) u106 106),Z2217,Z2217⟩,⟨(R u121 Z2942 121),(R Z6785 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z543,(R (R Z4326 u39 39) u103 103),(R Z7728 u92 92),Z543⟩,⟨(R u29 Z1453 29),Z5255,(R u29 Z1453 29),(R u29 Z1453 29)⟩,⟨Z2382,Z5978,Z2382,Z2382⟩,⟨Z3319,(R Z6988 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z4538 u39 39) u103 103),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R Z1788 u39 39),Z5388,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2666,(R Z6302 u80 80),Z2666,Z2666⟩,⟨Z3570,(R (R Z7187 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3830,(R (R (R Z7460 u64 64) u80 80) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1099,Z4696,Z1099,Z1099⟩,⟨Z2072,Z5684,Z2072,Z2072⟩,⟨Z2806,Z6592,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z345 4),(R Z4181 u86 86),(R (R Z7604 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1305,(R Z5157 u86 86),Z1305,Z1305⟩,⟨Z2242,(R Z5777 u106 106),Z2242,Z2242⟩,⟨(R u63 (R u57 Z3011 57) 63),(R Z6836 u92 92),(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨Z599,Z4354,(R (R Z7767 u64 64) u128 128),Z599⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5277,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2481,Z6074,Z2481,Z2481⟩,⟨Z3382,(R (R Z7052 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z885,(R Z4566 u106 106),Z885,Z885⟩,⟨(R u4 Z1833 4),Z5410,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2693,Z6350,Z2693,Z2693⟩,⟨Z3613,(R (R Z7256 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3873,(R (R (R Z7488 u64 64) u80 80) u128 128),(R u68 Z161 68)⟩,⟨Z1160,(R Z5064 u86 86),Z1160,Z1160⟩,⟨(R u121 Z2125 121),(R (R (R Z5708 u39 39) u103 103) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2883 u64 64),(R (R Z6670 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z395 1),Z4222,Z7662,(R u1 Z395 1)⟩,⟨Z1341,(R Z5178 u86 86),Z1341,Z1341⟩,⟨(R Z2290 u106 106),Z5809,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3075 u58 58) u64 64),(R Z6890 u92 92),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z688 78),Z4490,Z7801,(R u78 Z688 78)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),Z5310,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6146,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3430,Z7091,Z3430,Z3430⟩⟩,⟨⟨Z941,Z4590,Z941,Z941⟩,⟨(R u53 Z1879 53),(R (R Z5461 u39 39) u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2714,(R Z6406 u92 92),Z2714,Z2714⟩,⟨Z3689,Z7328,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R Z7405 u80 80),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),Z4641,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1954,Z5494,Z1954,Z1954⟩,⟨(R u117 Z2742 117),(R (R Z6492 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3958,Z7528,(R u65 Z207 65)⟩,⟨Z1195,(R Z5094 u86 86),Z1195,Z1195⟩,⟨Z2196,(R (R (R Z5732 u39 39) u48 48) u103 103),Z2196,Z2196⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z6734,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z490 u106 106),Z4290,(R Z7707 u92 92),(R Z490 u106 106)⟩,⟨Z1404,(R Z5215 u48 48),Z1404,Z1404⟩,⟨Z2344,Z5855,Z2344,Z2344⟩,⟨(R Z3205 u128 128),Z6956,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4522 u39 39) u103 103),(R (R Z7841 u64 64) u128 128),(R u79 Z751 79)⟩,⟨Z1734,(R (R (R Z5366 u39 39) u48 48) u103 103),Z1734,Z1734⟩,⟨Z2634,(R (R Z6230 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3530,(R (R Z7151 u64 64) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3789,(R (R Z7435 u80 80) u92 92),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 (R u29 Z1043 29) 53),Z4676,(R u53 (R u29 Z1043 29) 53),(R u53 (R u29 Z1043 29) 53)⟩,⟨Z2042,(R Z5666 u106 106),Z2042,Z2042⟩,⟨(R u53 Z2759 53),Z6542,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z281,(R Z4160 u86 86),(R (R Z7566 u64 64) u128 128),Z281⟩,⟨(R u121 Z1270 121),(R (R (R (R Z5141 u39 39) u48 48) u86 86) u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2222,(R Z5762 u106 106),Z2222,Z2222⟩,⟨(R u121 Z2973 121),Z6798,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4331 u106 106),(R (R Z7740 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R u29 Z1461 29),(R (R Z5260 u39 39) u103 103),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u78 Z2389 78),Z6000,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3331,(R (R Z7000 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z833,(R (R Z4544 u39 39) u103 103),Z833,Z833⟩,⟨Z1805,Z5394,Z1805,Z1805⟩,⟨Z2672,(R Z6318 u80 80),Z2672,Z2672⟩,⟨Z3581,(R Z7198 u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3837,(R Z7464 u80 80),(R u4 Z147 4)⟩,⟨Z1129,Z4702,Z1129,Z1129⟩,⟨(R Z2078 u103 103),(R Z5689 u48 48),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u63 (R u53 Z2817 53) 63),(R (R Z6626 u64 64) u128 128),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u4 Z352 4),Z4190,(R (R Z7622 u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R Z1313 u58 58),(R Z5163 u86 86),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2258,(R Z5783 u106 106),Z2258,Z2258⟩,⟨(R u57 Z3015 57),(R (R Z6855 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R (R Z4469 u39 39) u103 103),(R (R Z7775 u64 64) u128 128),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1553,Z5286,Z1553,Z1553⟩,⟨(R Z2501 u128 128),Z6090,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3390,(R Z7068 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z905,(R Z4570 u106 106),Z905,Z905⟩,⟨(R u4 Z1838 4),(R Z5444 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2697,Z6370,Z2697,Z2697⟩,⟨Z3637,(R (R Z7271 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3877,(R Z7501 u92 92),(R u68 Z165 68)⟩,⟨Z1165,(R Z5070 u86 86),Z1165,Z1165⟩,⟨Z2138,(R (R (R Z5712 u39 39) u103 103) u106 106),Z2138,Z2138⟩,⟨Z2897,Z6682,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z415 65),Z4232,(R (R Z7672 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1349,(R Z5184 u86 86),Z1349,Z1349⟩,⟨(R Z2294 u106 106),(R Z5818 u48 48),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3099 u128 128),(R Z6902 u80 80),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u78 Z698 78),Z4496,(R (R Z7807 u64 64) u128 128),(R u78 Z698 78)⟩,⟨Z1659,(R Z5320 u48 48),Z1659,Z1659⟩,⟨Z2576,Z6160,Z2576,Z2576⟩,⟨Z3470,(R (R Z7106 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨Z954,Z4599,Z954,Z954⟩,⟨(R u117 Z1905 117),(R (R Z5466 u48 48) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2721 53),Z6424,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3694,(R Z7347 u92 92),Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3712,(R (R Z7369 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z966,Z4614,Z966,Z966⟩,⟨Z1931,Z5476,Z1931,Z1931⟩,⟨(R u53 Z2728 53),Z6440,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3882,(R (R Z7511 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1175,(R (R Z5078 u86 86) u106 106),Z1175,Z1175⟩,⟨Z2149,(R (R (R Z5718 u39 39) u48 48) u103 103),Z2149,Z2149⟩,⟨(R Z2907 u128 128),(R (R Z6698 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4242,(R (R Z7684 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1381,(R (R Z5197 u39 39) u103 103),Z1381,Z1381⟩,⟨Z2308,Z5829,Z2308,Z2308⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z6916 u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u78 Z703 78),Z4504,(R (R Z7816 u64 64) u128 128),(R u78 Z703 78)⟩,⟨(R u65 Z1692 65),(R Z5353 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2600,Z6178,Z2600,Z2600⟩,⟨Z3485,(R Z7123 u92 92),Z3485,Z3485⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R (R Z7412 u80 80) u92 92),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R Z4652 u48 48),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1965,Z5504,Z1965,Z1965⟩,⟨(R u117 Z2748 117),(R Z6508 u92 92),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4130 u86 86),(R (R Z7545 u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R u96 Z1213 96),(R Z5100 u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2208,(R (R Z5740 u39 39) u103 103),Z2208,Z2208⟩,⟨(R u121 Z2934 121),(R (R Z6747 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z518 u15 15),Z4301,(R (R (R Z7717 u64 64) u92 92) u128 128),(R Z518 u15 15)⟩,⟨(R Z1417 u32 32),(R (R Z5247 u39 39) u103 103),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2353,Z5869,Z2353,Z2353⟩,⟨(R u63 Z3231 63),(R Z6971 u92 92),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R (R (R Z4528 u39 39) u48 48) u103 103),Z7849,(R (R u79 Z756 79) u80 80)⟩,⟨(R Z1760 u106 106),(R Z5373 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2658,Z6266,Z2658,Z2658⟩,⟨Z3547,(R (R Z7162 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3803,(R (R Z7441 u80 80) u92 92),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1082,Z4683,Z1082,Z1082⟩,⟨(R (R Z2054 u39 39) u48 48),(R Z5673 u48 48),(R (R Z2054 u39 39) u48 48),(R (R Z2054 u39 39) u48 48)⟩,⟨(R u117 Z2780 117),(R (R Z6565 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4167 u86 86),(R Z7584 u92 92),(R u79 Z321 79)⟩,⟨Z1288,(R (R Z5149 u86 86) u106 106),Z1288,Z1288⟩,⟨Z2235,(R (R Z5768 u48 48) u106 106),Z2235,Z2235⟩,⟨(R u121 Z2981 121),(R (R Z6817 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4340,Z7751,(R u4 Z563 4)⟩,⟨(R (R u29 Z1473 29) u61 61),(R Z5268 u106 106),(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨(R u63 Z2413 63),Z6020,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3353,(R (R Z7030 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z851 65),(R Z4553 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1817 u103 103),(R Z5401 u48 48),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2681,(R Z6334 u80 80),Z2681,Z2681⟩,⟨Z3589,Z7223,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3858,(R Z7475 u80 80),(R u4 Z152 4)⟩,⟨Z1151,Z4722,Z1151,Z1151⟩,⟨Z2083,Z5696,Z2083,Z2083⟩,⟨(R u117 Z2845 117),Z6642,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4210 u39 39) u103 103),(R (R Z7632 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1334,(R Z5169 u86 86),Z1334,Z1334⟩,⟨Z2274,Z5792,Z2274,Z2274⟩,⟨(R u121 Z3040 121),Z6871,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u79 Z638 79),Z4478,(R (R Z7790 u64 64) u128 128),(R u79 Z638 79)⟩,⟨(R u96 Z1584 96),(R Z5296 u48 48),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6114,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3418,(R Z7076 u80 80),Z3418,Z3418⟩⟩,⟨⟨(R Z916 u86 86),(R Z4578 u106 106),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1857 68),(R (R (R Z5454 u39 39) u103 103) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2703,Z6385,Z2703,Z2703⟩,⟨Z3647,(R (R Z7289 u64 64) u128 128),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3725,Z7392,(R u1 Z13 1)⟩,⟨Z970,Z4628,Z970,Z970⟩,⟨Z1942,Z5482,Z1942,Z1942⟩,⟨(R u53 Z2735 53),(R Z6450 u92 92),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3886,(R Z7516 u92 92),(R u68 Z174 68)⟩,⟨Z1180,(R Z5082 u86 86),Z1180,Z1180⟩,⟨(R Z2159 u58 58),(R (R Z5722 u39 39) u103 103),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z2911 u128 128),(R Z6716 u80 80),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z456,(R (R Z4269 u39 39) u103 103),(R (R (R Z7696 u64 64) u92 92) u128 128),Z456⟩,⟨(R Z1390 u92 92),(R Z5201 u48 48),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2318 u61 61),(R Z5838 u48 48),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R Z6935 u80 80) u92 92),(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4514 u39 39) u103 103) u106 106),Z7827,(R u79 Z744 79)⟩,⟨Z1706,Z5358,Z1706,Z1706⟩,⟨Z2607,(R Z6190 u92 92),Z2607,Z2607⟩,⟨Z3495,(R (R Z7136 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,(R (R (R Z7422 u64 64) u80 80) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R Z4659 u48 48),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1971,(R (R Z5655 u39 39) u103 103),Z1971,Z1971⟩,⟨(R u117 Z2752 117),(R Z6522 u92 92),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4148 u39 39) u86 86) u103 103),Z7553,(R Z249 u14 14)⟩,⟨(R u96 Z1228 96),(R (R Z5131 u48 48) u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2214,(R (R Z5747 u39 39) u103 103),Z2214,Z2214⟩,⟨(R u121 Z2938 121),Z6773,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z531 79),Z4306,(R Z7723 u92 92),(R u79 Z531 79)⟩,⟨(R u29 Z1448 29),(R Z5251 u48 48),(R u29 Z1448 29),(R u29 Z1448 29)⟩,⟨Z2376,Z5966,Z2376,Z2376⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6980,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R Z4534 u39 39) u103 103),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R Z1764 u106 106),(R Z5380 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2662,(R (R Z6292 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3566,(R (R Z7172 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3827,(R Z7450 u80 80),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1093,Z4687,Z1093,Z1093⟩,⟨Z2068,(R Z5680 u48 48),Z2068,Z2068⟩,⟨(R u117 Z2785 117),Z6581,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4174 u86 86),(R (R Z7596 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1299,(R (R Z5153 u86 86) u106 106),Z1299,Z1299⟩,⟨Z2239,(R Z5774 u106 106),Z2239,Z2239⟩,⟨(R u57 Z3002 57),(R Z6831 u92 92),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4344 u48 48),(R (R Z7762 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R u29 Z1509 29),(R Z5273 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u79 Z2434 79),Z6036,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3372,(R (R Z7036 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z875,(R Z4560 u106 106),Z875,Z875⟩,⟨(R u4 Z1827 4),Z5406,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2690,(R (R (R Z6345 u64 64) u80 80) u128 128),Z2690,Z2690⟩,⟨Z3595,(R Z7244 u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3862,(R Z7483 u80 80),(R u4 Z157 4)⟩,⟨Z1156,(R Z5061 u86 86),Z1156,Z1156⟩,⟨(R u57 Z2097 57),Z5702,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2878,Z6654,Z2878,Z2878⟩⟩,⟨⟨Z387,Z4217,(R (R (R Z7642 u64 64) u92 92) u128 128),Z387⟩,⟨(R Z1338 u92 92),(R (R Z5174 u48 48) u86 86),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2285,(R Z5798 u48 48),Z2285,Z2285⟩,⟨Z3072,(R (R Z6882 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u78 Z685 78),(R Z4486 u48 48),(R (R Z7796 u64 64) u128 128),(R u78 Z685 78)⟩,⟨(R u96 Z1634 96),Z5303,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6133,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3425,(R (R (R Z7081 u64 64) u80 80) u128 128),Z3425,Z3425⟩⟩,⟨⟨Z935,(R Z4582 u106 106),Z935,Z935⟩,⟨(R u68 Z1863 68),(R (R Z5458 u39 39) u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2709,(R (R Z6398 u64 64) u128 128),Z2709,Z2709⟩,⟨Z3674,(R (R (R Z7306 u64 64) u80 80) u128 128),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3732,(R (R Z7400 u80 80) u92 92),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),Z4634,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1949,(R Z5488 u48 48),Z1949,Z1949⟩,⟨(R u117 Z2739 117),Z6486,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3915,Z7523,(R u1 Z186 1)⟩,⟨Z1186,(R Z5090 u86 86),Z1186,Z1186⟩,⟨Z2189,(R (R Z5728 u39 39) u103 103),Z2189,Z2189⟩,⟨(R u57 Z2926 57),(R (R Z6730 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4275 u106 106),(R Z7703 u92 92),(R Z466 u14 14)⟩,⟨Z1396,(R (R Z5211 u39 39) u103 103),Z1396,Z1396⟩,⟨Z2323,(R Z5845 u48 48),Z2323,Z2323⟩,⟨(R (R Z3183 u58 58) u61 61),Z6947,(R (R Z3183 u58 58) u61 61),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4519 u39 39) u103 103),(R (R Z7836 u64 64) u128 128),(R u79 Z748 79)⟩,⟨Z1723,(R (R (R Z5363 u39 39) u103 103) u106 106),Z1723,Z1723⟩,⟨Z2611,Z6218,Z2611,Z2611⟩,⟨Z3503,Z7142,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3784,(R Z7430 u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1036 53),(R Z4668 u48 48),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1975,(R (R Z5660 u39 39) u103 103),Z1975,Z1975⟩,⟨(R u53 Z2756 53),(R (R (R Z6532 u64 64) u92 92) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4152 u86 86) u106 106),Z7562,(R u78 Z263 78)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z5136 u86 86),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2219,(R Z5757 u106 106),Z2219,Z2219⟩,⟨(R u121 Z2943 121),(R Z6787 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z546,(R (R Z4328 u39 39) u103 103),(R (R (R Z7729 u64 64) u92 92) u128 128),Z546⟩,⟨(R u29 Z1455 29),Z5256,(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨(R u78 Z2383 78),(R Z5986 u92 92),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3323,(R Z6989 u92 92),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4540 u39 39) u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,(R Z5390 u48 48),Z1789,Z1789⟩,⟨Z2667,(R (R Z6306 u80 80) u92 92),Z2667,Z2667⟩,⟨Z3574,(R Z7190 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3832,(R Z7461 u80 80),(R u4 Z144 4)⟩,⟨Z1100,Z4697,Z1100,Z1100⟩,⟨Z2073,Z5685,Z2073,Z2073⟩,⟨(R u53 Z2807 53),(R (R Z6600 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4182 u86 86),(R (R Z7611 u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R Z1310 u58 58),(R (R Z5158 u48 48) u86 86),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2244,(R Z5779 u106 106),Z2244,Z2244⟩,⟨(R u63 (R u57 Z3012 57) 63),(R (R (R Z6838 u64 64) u92 92) u128 128),(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨(R u29 Z618 29),Z4361,(R (R Z7768 u64 64) u128 128),(R u29 Z618 29)⟩,⟨(R u96 Z1539 96),(R Z5278 u48 48),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2482,Z6076,Z2482,Z2482⟩,⟨Z3384,(R Z7057 u92 92),Z3384,Z3384⟩⟩,⟨⟨Z887,(R Z4567 u106 106),Z887,Z887⟩,⟨(R u4 Z1834 4),Z5412,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2694,Z6354,Z2694,Z2694⟩,⟨Z3620,Z7261,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3874,Z7494,(R u68 Z162 68)⟩,⟨Z1161,(R Z5065 u86 86),Z1161,Z1161⟩,⟨(R u121 Z2126 121),(R (R (R Z5709 u39 39) u103 103) u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2891,(R (R Z6672 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u1 Z396 1),Z4224,(R (R Z7666 u64 64) u128 128),(R u1 Z396 1)⟩,⟨Z1342,(R Z5179 u86 86),Z1342,Z1342⟩,⟨(R Z2291 u106 106),Z5812,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R Z3078 u58 58) u64 64),Z6895,(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z695 78),Z4491,(R (R Z7802 u64 64) u128 128),(R u78 Z695 78)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z5315,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6150,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3441,Z7093,Z3441,Z3441⟩⟩,⟨⟨Z948,(R Z4595 u48 48),Z948,Z948⟩,⟨(R u53 Z1891 53),(R (R Z5462 u39 39) u103 103),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2715,Z6410,Z2715,Z2715⟩,⟨Z3690,(R (R Z7331 u64 64) u128 128),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3738,(R Z7407 u80 80),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),Z4642,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1957,Z5497,Z1957,Z1957⟩,⟨(R u117 Z2743 117),(R Z6494 u92 92),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3967,(R (R Z7530 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1198,(R (R Z5095 u48 48) u86 86),Z1198,Z1198⟩,⟨Z2198,(R (R (R Z5733 u39 39) u48 48) u103 103),Z2198,Z2198⟩,⟨(R u121 Z2930 121),Z6736,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z493,Z4291,(R Z7708 u92 92),Z493⟩,⟨Z1409,Z5217,Z1409,Z1409⟩,⟨Z2345,Z5858,Z2345,Z2345⟩,⟨(R Z3206 u128 128),(R (R Z6958 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R (R Z4524 u39 39) u103 103),(R (R Z7842 u64 64) u128 128),(R (R u79 Z752 79) u80 80)⟩,⟨Z1735,(R (R Z5368 u39 39) u103 103),Z1735,Z1735⟩,⟨Z2635,(R (R Z6232 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3531,Z7152,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3793,(R (R Z7437 u80 80) u92 92),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1065 117),Z4678,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2046,(R Z5667 u106 106),Z2046,Z2046⟩,⟨(R u53 Z2760 53),Z6546,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R (R Z4162 u48 48) u86 86),(R Z7567 u92 92),(R (R Z303 u15 15) u39 39)⟩,⟨(R u121 Z1271 121),(R (R (R Z5142 u39 39) u86 86) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2224,(R Z5763 u106 106),Z2224,Z2224⟩,⟨(R u121 Z2974 121),Z6802,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4332 u106 106),Z7744,(R u4 Z555 4)⟩,⟨(R (R u29 Z1469 29) u61 61),(R (R (R Z5261 u39 39) u48 48) u103 103),(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨(R u78 Z2390 78),Z6002,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3337,(R (R Z7015 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4545 u39 39) u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1813 u103 103),Z5395,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2673,(R Z6322 u80 80),Z2673,Z2673⟩,⟨Z3582,(R (R (R Z7201 u64 64) u80 80) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3839,(R Z7466 u80 80),(R u4 Z148 4)⟩,⟨Z1130,Z4713,Z1130,Z1130⟩,⟨(R Z2079 u103 103),(R Z5691 u48 48),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u53 Z2819 53),(R (R Z6628 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4194,(R (R Z7626 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1319,(R (R Z5165 u48 48) u86 86),Z1319,Z1319⟩,⟨(R Z2264 u48 48),(R Z5784 u106 106),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u121 Z3027 121),Z6860,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R (R Z4470 u39 39) u103 103),(R (R Z7781 u64 64) u128 128),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u29 Z1564 29),Z5287,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2502 u80 80),Z6092,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3412,(R Z7070 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R Z911 u86 86),(R Z4572 u106 106),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u68 Z1848 68),Z5446,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2698,Z6372,Z2698,Z2698⟩,⟨Z3639,Z7274,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3878,Z7505,(R u68 Z166 68)⟩,⟨Z1167,(R Z5071 u86 86),Z1167,Z1167⟩,⟨Z2140,(R (R (R Z5713 u39 39) u103 103) u106 106),Z2140,Z2140⟩,⟨Z2898,(R (R Z6685 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u65 Z418 65),Z4233,Z7674,(R u65 Z418 65)⟩,⟨Z1358,(R Z5185 u86 86),Z1358,Z1358⟩,⟨Z2295,(R Z5821 u48 48),Z2295,Z2295⟩,⟨(R (R Z3100 u92 92) u128 128),Z6904,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4497,Z7808,(R (R u78 Z699 78) u80 80)⟩,⟨(R u1 Z1663 1),Z5322,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2581 u58 58),(R (R Z6166 u64 64) u128 128),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3471,Z7112,Z3471,Z3471⟩⟩,⟨⟨Z956,Z4600,Z956,Z956⟩,⟨(R u117 Z1907 117),(R Z5469 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2722 53),Z6426,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3696,(R Z7349 u92 92),Z3696,Z3696⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33661 ok33661)
