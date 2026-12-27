import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s36940 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391803) (lf 108861718052886) (lf 90117)) (node (lf 10625756950164884652048) (lf 1035941170838618117) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5436416069) (lf 1117019159478976556) (lf 5436416069) (lf 5436416069)) (node (lf 8781695141208057757862) (lf 16845668388) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1384593) (lf 3309929) (lf 990895283120865316) (lf 1384593)) (node (lf 3154485291) (lf 117653515894812) (lf 3154485291) (lf 3154485291)) (node (lf 14027448519) (lf 1008923970718318646) (lf 14027448519) (lf 14027448519)) (node (lf 8523735143) (lf 639588117061419020) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940559) (lf 126452897726492) (lf 120959432949822) (lf 14026940559)) (node (lf 12685041813) (lf 1135032458745249820) (lf 12685041813) (lf 12685041813)) (node (lf 12618104419557713690646) (lf 9298167931624653324364) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 7986667575) (lf 666610814337318926) (lf 7986667575) (lf 7986667575))) (node (node (lf 14564139161) (lf 1035923580733145134) (lf 14564139161) (lf 14564139161)) (node (lf 34638576082975) (lf 8486511167091189219358) (lf 34638576082975) (lf 34638576082975)) (node (lf 17114521759) (lf 1022408384407977998) (lf 17114521759) (lf 17114521759)) (node (lf 3195149) (lf 720657308400746516) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204359) (lf 3211591) (lf 91269800181786) (lf 1204359)) (node (lf 11476983971) (lf 1144031962157006934) (lf 11476983971) (lf 11476983971)) (node (lf 8560262142083443769540) (lf 7600896323561772761134) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835915977) (lf 124806918291512) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403045515) (lf 3449251) (lf 103365233573926) (lf 10403045515)) (node (lf 90673421238059478307651620) (lf 1135002771930857500) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53331750395921) (lf 1144040757645852726) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040927441) (lf 82472767504396) (lf 16040927441) (lf 16040927441))) (node (node (lf 10403094675) (lf 963857190736281630) (lf 14765719640) (lf 10403094675)) (node (lf 34638307581975) (lf 1116979577059901470) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116066455) (lf 9298276019115222040654) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543862660726840) (lf 7969687072256372719630) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 102264984453258) (lf 123154228576310) (lf 102264984453258) (lf 102264984453258)) (node (lf 12349472928) (lf 1116988373152940076) (lf 12349472928) (lf 12349472928)) (node (lf 15101305049) (lf 15234924564) (lf 15101305049) (lf 15101305049)) (node (lf 3162391) (lf 846758097967349780) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1220741) (lf 3359063) (lf 10335272986) (lf 1220741)) (node (lf 88859811120685952419553286) (lf 1144039658738401380) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12249124497688531386380) (lf 9298122879135705120814) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 811051) (lf 124807857881150) (lf 811051) (lf 811051))) (node (node (lf 112159850864772) (lf 3506559) (lf 11811668016) (lf 112159850864772)) (node (lf 97318524477583) (lf 1026922976333217820) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101206673) (lf 9298086856935755857978) (lf 15101206673) (lf 15101206673)) (node (lf 958515) (lf 6936723446222775697420) (lf 958515) (lf 958515))) (node (node (lf 47832447049751) (lf 102258474057733) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622825) (lf 1008893184392478750) (lf 16711622825) (lf 16711622825)) (node (lf 16711885015) (lf 9298276029010826690656) (lf 16711885015) (lf 16711885015)) (node (lf 208915598835772) (lf 7231916388498450808846) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 1302559) (lf 927843786745823290) (lf 1302559) (lf 1302559)) (node (lf 13490495683) (lf 1008908577555300396) (lf 13490495683) (lf 13490495683)) (node (lf 1876195) (lf 137999044558874) (lf 1876195) (lf 1876195)) (node (lf 3522847) (lf 990876590483390486) (lf 3522847) (lf 3522847)))) (node (node (node (lf 204817) (lf 3318163) (lf 972865486348337184) (lf 204817)) (node (lf 7046766629) (lf 86865042718748) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898132676) (lf 1035930175722176566) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1663147) (lf 16846028880) (lf 1663147) (lf 1663147))) (node (node (lf 7600842271574581174406) (lf 8925921308) (lf 114361557975096) (lf 7600842271574581174406)) (node (lf 11879702697) (lf 1117005965339246620) (lf 11879702697) (lf 11879702697)) (node (lf 14832836757) (lf 9150620990736868098106) (lf 14832836757) (lf 14832836757)) (node (lf 1859763) (lf 103363488743436) (lf 1859763) (lf 1859763))) (node (node (lf 5972893719) (lf 138546786959365) (lf 5972893719) (lf 5972893719)) (node (lf 1126003273486385306) (lf 8265060166213724373022) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 23220273178) (lf 1022420478901846028) (lf 23220273178) (lf 23220273178)) (node (lf 3162371) (lf 118756785979406) (lf 3162371) (lf 3162371))) (node (node (lf 88521357582479) (lf 1144016568860000314) (lf 88521357582479) (lf 88521357582479)) (node (lf 127007486189767) (lf 1135020364117164076) (lf 127007486189767) (lf 127007486189767)) (node (lf 1062977070778040484) (lf 137999447212064) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3457327) (lf 7969786155846221561878) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548871) (lf 3522875) (lf 14765178902) (lf 548871)) (node (lf 123705863954585) (lf 1135020364721520718) (lf 123705863954585) (lf 123705863954585)) (node (lf 7047094345) (lf 1144050653250650156) (lf 7047094345) (lf 7047094345)) (node (lf 66527500755045) (lf 137999849865254) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1646761) (lf 3506539) (lf 127554355527716) (lf 1646761)) (node (lf 11745452195) (lf 136347495268380) (lf 11745452195) (lf 11745452195)) (node (lf 14027448463) (lf 1135024762163740726) (lf 14027448463) (lf 14027448463)) (node (lf 8523735087) (lf 5682263784414951669772) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879587985) (lf 138546786828295) (lf 120960238354494) (lf 11879587985)) (node (lf 12416491669) (lf 1144040757645852700) (lf 12416491669) (lf 12416491669)) (node (lf 14564384967) (lf 9298276018015710412876) (lf 14564384967) (lf 14564384967)) (node (lf 17114783975) (lf 5903633721598635327502) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080612379) (lf 1135002772535476270) (lf 2080612379) (lf 2080612379)) (node (lf 69823216672815) (lf 8486529181489698734110) (lf 69823216672815) (lf 69823216672815)) (node (lf 139653010866334) (lf 1022425976594284558) (lf 139653010866334) (lf 139653010866334)) (node (lf 3326221) (lf 87970862596116) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3342663) (lf 96767358402586) (lf 1335435)) (node (lf 55528357437477) (lf 1035951068658057312) (lf 55528357437477) (lf 55528357437477)) (node (lf 647243) (lf 8486340039101441851438) (lf 647243) (lf 647243)) (node (lf 15638241449) (lf 124809335210040) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624369291) (lf 3375485) (lf 120957419634726) (lf 13624369291)) (node (lf 1433647) (lf 113254932594716) (lf 1433647) (lf 1433647)) (node (lf 12396644407632368042000) (lf 7600977394952135344186) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 15906709681) (lf 6936669403027247153164) (lf 15906709681) (lf 15906709681))) (node (node (lf 12013756563) (lf 1035914784640122910) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730988573316399126) (lf 7527055295275178770462) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526963769431) (lf 9298167937122211463254) (lf 66526963769431) (lf 66526963769431)) (node (lf 136904835801273) (lf 6936696425724523053070) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 33537319477275) (lf 125351036895239) (lf 33537319477275) (lf 33537319477275)) (node (lf 5033746499) (lf 112155286749228) (lf 5033746499) (lf 5033746499)) (node (lf 15101272225) (lf 1022418280549646358) (lf 15101272225) (lf 15101272225)) (node (lf 3293463) (lf 972858889278570516) (lf 3293463) (lf 3293463)))) (node (node (node (lf 122887) (lf 3490135) (lf 14765211674) (lf 122887)) (node (lf 783718705347707014) (lf 1135033558995271782) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 121509793849541) (lf 9298167915131978907694) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941731) (lf 1859646) (lf 1941731) (lf 1941731))) (node (node (lf 81605370651179753903570950) (lf 9060139013) (lf 108863462883376) (lf 81605370651179753903570950)) (node (lf 792729753094504590) (lf 1144016568389681180) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 679955) (lf 9150548933142830039098) (lf 679955) (lf 679955)) (node (lf 811091) (lf 8560036924712169029644) (lf 811091) (lf 811091))) (node (node (lf 84023517546408279848181766) (lf 112159246352428) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638710399003) (lf 1144001175226859550) (lf 34638710399003) (lf 34638710399003)) (node (lf 136903762043033) (lf 9372063007504822370404) (lf 136903762043033) (lf 136903762043033)) (node (lf 139105000063164) (lf 7969822180245194080270) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 18144022421519) (lf 1008908580038639674) (lf 18144022421519) (lf 18144022421519)) (node (lf 13758963909) (lf 1135009369000722476) (lf 13758963909) (lf 13758963909)) (node (lf 1876069) (lf 138003474497562) (lf 1876069) (lf 1876069)) (node (lf 3277089) (lf 6936696430122569564182) (lf 3277089) (lf 3277089)))) (node (node (node (lf 598057) (lf 3490145) (lf 7674728328156437577760) (lf 598057)) (node (lf 11342766245) (lf 963857187447488540) (lf 11342766245) (lf 11342766245)) (node (lf 8707854107422429315212) (lf 963882476215304246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693645) (lf 16846094424) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731791) (lf 102258473926663) (lf 120958896029756) (lf 2214731791)) (node (lf 1450153) (lf 1026938369496236060) (lf 1450153) (lf 1450153)) (node (lf 120960776290452) (lf 9372062984415078187066) (lf 120960776290452) (lf 120960776290452)) (node (lf 8121131109) (lf 9395748876) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825475609) (lf 139646903238700) (lf 3825475609) (lf 3825475609)) (node (lf 33539064438813) (lf 7896134291938117009438) (lf 33539064438813) (lf 33539064438813)) (node (lf 16980386013) (lf 1022431474018287628) (lf 16980386013) (lf 16980386013)) (node (lf 3416479) (lf 6789077440436839301140) (lf 3416479) (lf 3416479))) (node (node (lf 10671579279) (lf 1008918475643289676) (lf 10671579279) (lf 10671579279)) (node (lf 127008023044291) (lf 1117010363385823276) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273252903) (lf 1022435873407041568) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244337) (lf 7674674279463350894614) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 990879889286758426) (lf 286739)) (node (lf 15100813465) (lf 1008923973335646294) (lf 15100813465) (lf 15100813465)) (node (lf 14564270279) (lf 963865983540707374) (lf 14564270279) (lf 14564270279)) (node (lf 13282196222757367775272) (lf 1022435873809694758) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1812045835) (lf 3359091) (lf 96768163708966) (lf 1812045835)) (node (lf 12550758539) (lf 837765192095219740) (lf 12550758539) (lf 12550758539)) (node (lf 13893165199) (lf 1135030259721961526) (lf 13893165199) (lf 13893165199)) (node (lf 1958095) (lf 7231790286609372577804) (lf 1958095) (lf 1958095))) (node (node (lf 1204243) (lf 86870478651422) (lf 127558113624126) (lf 1204243)) (node (lf 101167016476820) (lf 783713199668428830) (lf 101167016476820) (lf 101167016476820)) (node (lf 119311441649815) (lf 9150548944137946316878) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 6936651389728249266190) (lf 2039929) (lf 2039929))) (node (node (lf 3959644171) (lf 102263507337270) (lf 3959644171) (lf 3959644171)) (node (lf 12685090993) (lf 9298194927933650157598) (lf 12685090993) (lf 12685090993)) (node (lf 1843297) (lf 15234875406) (lf 1843297) (lf 1843297)) (node (lf 3260687) (lf 7674593213570546450452) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597603) (lf 3440975) (lf 846761396502233114) (lf 1597603)) (node (lf 15369314469) (lf 1135030260460388448) (lf 15369314469) (lf 15369314469)) (node (lf 13758980291) (lf 7896125293534955274286) (lf 13758980291) (lf 13758980291)) (node (lf 9150634525732254580904) (lf 1022425979681292348) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 24740957921293) (lf 3473789) (lf 14765309990) (lf 24740957921293)) (node (lf 34637770711055) (lf 126450682740764) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858316945) (lf 8486421110491804434490) (lf 114912858316945) (lf 114912858316945)) (node (lf 130857723297968) (lf 84671790792716) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10182728842672787832836) (lf 1144001175697211422) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1405154423445192728) (lf 8412499010814847860766) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 66526963769417) (lf 9371981935014948159574) (lf 66526963769417) (lf 66526963769417)) (node (lf 1121531562716496056) (lf 990879888481452046) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 18143888187405) (lf 136348502523958) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 125351036895276) (lf 14161600707) (lf 14161600707)) (node (lf 123709890896033) (lf 1022435872735952918) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244315) (lf 107762072190996) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1171591) (lf 3277145) (lf 91270202834976) (lf 1171591)) (node (lf 1035923583015338118) (lf 1135043454599921784) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323589) (lf 9298276001523035996206) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958115) (lf 16845930564) (lf 1958115) (lf 1958115))) (node (node (lf 96216999387275) (lf 86863432089607) (lf 127555160834096) (lf 96216999387275)) (node (lf 1071953480082833550) (lf 1035940071326973980) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14430134467) (lf 8486511182484352008250) (lf 14430134467) (lf 14430134467)) (node (lf 2056439) (lf 7969786150348663422988) (lf 2056439) (lf 2056439))) (node (node (lf 7895918115861830975622) (lf 123154362794028) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11584834534455803985946) (lf 8264979101420431556638) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 16711885001) (lf 1022395190134030348) (lf 16711885001) (lf 16711885001)) (node (lf 2089087) (lf 103363622961166) (lf 2089087) (lf 2089087))) (node (node (lf 34636696870935) (lf 1035930177802911802) (lf 34636696870935) (lf 34636696870935)) (node (lf 8412634141899923931268) (lf 1026932871938015276) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280612) (lf 1130493677161185312) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227943) (lf 90170020102166) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253511) (lf 3424613) (lf 990906277968871456) (lf 1253511)) (node (lf 11879653541) (lf 1116979577059786780) (lf 11879653541) (lf 11879653541)) (node (lf 43435743043599) (lf 1117004865827602486) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315497005) (lf 2056412) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473613) (lf 113258623778844) (lf 990900782289698876) (lf 3288473613)) (node (lf 1532083) (lf 1144031961552699420) (lf 1532083) (lf 1532083)) (node (lf 1761367) (lf 9298086866831360507980) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 114358605185036) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805780631) (lf 837765192095219717) (lf 10805780631) (lf 10805780631)) (node (lf 1423171021246398492) (lf 9150512888952648220702) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 15101255887) (lf 15234859020) (lf 15101255887) (lf 15101255887)) (node (lf 3383707) (lf 82473304375316) (lf 3383707) (lf 3383707))) (node (node (lf 18144022470681) (lf 1117004866700378188) (lf 18144022470681) (lf 18144022470681)) (node (lf 8486466154191170060422) (lf 1035951066443415596) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777095) (lf 15235022880) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473719) (lf 990895282181341206) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 6789149501329412243482) (lf 1204357)) (node (lf 2617548835) (lf 1117010364258517078) (lf 2617548835) (lf 2617548835)) (node (lf 15638012101) (lf 1116988373153005614) (lf 15638012101) (lf 15638012101)) (node (lf 128108608659657) (lf 1022431476434206768) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 9597722763) (lf 3252619) (lf 8560118003799113007142) (lf 9597722763)) (node (lf 33538393350157) (lf 1008901980485435420) (lf 33538393350157) (lf 33538393350157)) (node (lf 53331750412365) (lf 1135032458745249846) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911023) (lf 6124994649384040972300) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 837756401169678366) (lf 990910678565584966) (lf 5570207763)) (node (lf 34638441930791) (lf 927828389891768350) (lf 34638441930791) (lf 34638441930791)) (node (lf 118211661586583) (lf 9298167932724164952142) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466164312) (lf 990874390923231246) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 837756402512576650) (lf 113258623778870) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103366442483872) (lf 95661135872044) (lf 103366442483872) (lf 103366442483872)) (node (lf 193520556769312) (lf 1022405086275698708) (lf 193520556769312) (lf 193520556769312)) (node (lf 3227925) (lf 96766955749396) (lf 3227925) (lf 3227925)))) (node (node (node (lf 172037) (lf 3211601) (lf 891797393312825370) (lf 172037)) (node (lf 56628540153895) (lf 1117018060839911524) (lf 56628540153895) (lf 56628540153895)) (node (lf 927853687049044106) (lf 9298086850338686091310) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 892971) (lf 1130522266342981692) (lf 892971) (lf 892971))) (node (node (lf 112709673787531) (lf 3383707) (lf 990895283926171696) (lf 112709673787531)) (node (lf 91277957943850287122137102) (lf 918836583665713180) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432137) (lf 7896134307331279798330) (lf 14027432137) (lf 14027432137)) (node (lf 129757943038128) (lf 990879888347234316) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 10268876947) (lf 95666571690028) (lf 10268876947) (lf 10268876947)) (node (lf 1515689) (lf 9371729702649489375262) (lf 1515689) (lf 1515689)) (node (lf 103972048137830297584074776) (lf 8486529217773582450784) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056379) (lf 6789149494732342476814) (lf 2056379) (lf 2056379))) (node (node (lf 10478020867438799962132) (lf 139646903238710) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11953832472922519257092) (lf 139646432886828) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 827491) (lf 16845553686) (lf 827491) (lf 827491)) (node (lf 3473693) (lf 6493947550754970746902) (lf 3473693) (lf 3473693)))) (node (node (node (lf 204807) (lf 3440987) (lf 101165807632416) (lf 204807)) (node (lf 3825541159) (lf 1144052852743716988) (lf 3825541159) (lf 3825541159)) (node (lf 130306960629957) (lf 927843783054671926) (lf 130306960629957) (lf 130306960629957)) (node (lf 1859787) (lf 1022435876628267088) (lf 1859787) (lf 1859787))) (node (node (lf 113811198828687) (lf 2953019399) (lf 936849882932035640) (lf 113811198828687)) (node (lf 26941189365777) (lf 963883575726948380) (lf 26941189365777) (lf 26941189365777)) (node (lf 14832787653) (lf 8486529196882861523002) (lf 14832787653) (lf 14832787653)) (node (lf 2056419) (lf 990893082486964236) (lf 2056419) (lf 2056419))) (node (node (lf 1253401) (lf 126450682658821) (lf 1253401) (lf 1253401)) (node (lf 103916399583387) (lf 9297996769550045495326) (lf 103916399583387) (lf 103916399583387)) (node (lf 9150593986187843141784) (lf 1022405085738827788) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 210015244632126) (lf 107761669537806) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 10551816850382935736334) (lf 1135009369000722437) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 98531217785703672605851654) (lf 963883575726948396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307766132901) (lf 1022418281220735008) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440941) (lf 990883187553255446) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1253509) (lf 3424615) (lf 127554087092256) (lf 1253509)) (node (lf 15637815465) (lf 3624239132) (lf 15637815465) (lf 15637815465)) (node (lf 12322920480632667160590) (lf 1026933971449659446) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16980484325) (lf 5682236762817187397644) (lf 16980484325) (lf 16980484325))) (node (node (lf 5436219409) (lf 123154362794012) (lf 118759872987196) (lf 5436219409)) (node (lf 12550824083) (lf 1135030259721961500) (lf 12550824083) (lf 12550824083)) (node (lf 47834326425623) (lf 9150548943038434689100) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800663) (lf 127552744914956) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393365) (lf 927837189810274350) (lf 12416393365) (lf 12416393365)) (node (lf 2072765) (lf 9150548917749667250206) (lf 2072765) (lf 2072765)) (node (lf 15101190303) (lf 1022401787338113038) (lf 15101190303) (lf 15101190303)) (node (lf 3260681) (lf 990876590349172756) (lf 3260681) (lf 3260681))) (node (node (lf 53328528777233) (lf 963883578881130574) (lf 53328528777233) (lf 53328528777233)) (node (lf 4899528773) (lf 1035953265466703916) (lf 4899528773) (lf 4899528773)) (node (lf 131407143297191) (lf 1022424878559035428) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227961) (lf 120956345892886) (lf 3227961) (lf 3227961)))))) (node (node (node (node (node (lf 155653) (lf 3440955) (lf 990906277297782806) (lf 155653)) (node (lf 10625756950164884619280) (lf 1035941172919189582) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5973286981) (lf 1135033558256893996) (lf 5973286981) (lf 5973286981)) (node (lf 9076843046387410583718) (lf 1022418281623388198) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1646737) (lf 3359083) (lf 103365099356196) (lf 1646737)) (node (lf 3020251171) (lf 123151745122332) (lf 3020251171) (lf 3020251171)) (node (lf 131405666967751) (lf 1026938369496236086) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449927759) (lf 7674485122781442850828) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715085) (lf 136348502523932) (lf 13153894462) (lf 10805715085)) (node (lf 12013838485) (lf 1144039658134208540) (lf 12013838485) (lf 12013838485)) (node (lf 12618104419007622332438) (lf 9371954907919625748556) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114800375) (lf 990873291411587086) (lf 17114800375) (lf 17114800375))) (node (node (lf 7969822190145161576596) (lf 1035923580867362862) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823216705583) (lf 9150593953745941037086) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114456223) (lf 1022413881966198798) (lf 17114456223) (lf 17114456223)) (node (lf 3244301) (lf 7305631310497920057364) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3227975) (lf 792718200973688858) (lf 1335431)) (node (lf 12013854883) (lf 1026943869269082208) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 7896044228741662457902) (lf 1663051) (lf 1663051)) (node (lf 136904835915945) (lf 1022424879901212728) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476787339) (lf 3506553) (lf 891803990382592038) (lf 11476787339)) (node (lf 90673421238059478307651596) (lf 1144009971319816220) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 101553310987325458780586000) (lf 1135043453861691446) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040927409) (lf 5903651734897633214476) (lf 16040927409) (lf 16040927409))) (node (node (lf 10403111059) (lf 1008893187010068510) (lf 15571058792) (lf 10403111059)) (node (lf 93696104730989123407855654) (lf 1134993975837818910) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076770979996205891734) (lf 9372062995410194464846) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775456473) (lf 990876589946519566) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 837756402512576650) (lf 123154362794038) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103366442483872) (lf 1135002771930857516) (lf 103366442483872) (lf 103366442483872)) (node (lf 15101305041) (lf 1022401787874983958) (lf 15101305041) (lf 15101305041)) (node (lf 3211543) (lf 990895282047123476) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1351813) (lf 3408215) (lf 108861986488346) (lf 1351813)) (node (lf 127004935774371) (lf 1117019159478976517) (lf 127004935774371) (lf 127004935774371)) (node (lf 12249124496039062568972) (lf 9371909855430677545006) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 614443) (lf 15235514430) (lf 614443) (lf 614443))) (node (node (lf 1171471) (lf 3539327) (lf 7969876242132420296752) (lf 1171471)) (node (lf 131403519221927) (lf 1035930175722176540) (lf 131403519221927) (lf 131403519221927)) (node (lf 8265082710607389065360) (lf 9371873833230728282170) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974947) (lf 747674508118507532) (lf 974947) (lf 974947))) (node (node (lf 84022336846697872777953286) (lf 102263507337260) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16711622809) (lf 1026907583170396190) (lf 16711622809) (lf 16711622809)) (node (lf 14564384921) (lf 9372063005305799114848) (lf 14564384921) (lf 14564384921)) (node (lf 208915598770236) (lf 7305703364793423233038) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 18144022454295) (lf 927843786880041018) (lf 18144022454295) (lf 18144022454295)) (node (lf 13758931139) (lf 1026922976333217836) (lf 13758931139) (lf 13758931139)) (node (lf 1892579) (lf 1130517866014703642) (lf 1892579) (lf 1892579)) (node (lf 3178785) (lf 84672461881366) (lf 3178785) (lf 3178785)))) (node (node (node (lf 335889) (lf 3375457) (lf 120957016981536) (lf 335889)) (node (lf 3825606697) (lf 837756396002066460) (lf 3825606697) (lf 3825606697)) (node (lf 8117504253868195217548) (lf 1116994970222805046) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023323630321834) (lf 124809335472216) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7600842271574514024582) (lf 9060139036) (lf 990910677626060856) (lf 7600842271574514024582)) (node (lf 11879702673) (lf 1135020364117164060) (lf 11879702673) (lf 11879702673)) (node (lf 14564237461) (lf 9298194943326812946490) (lf 14564237461) (lf 14564237461)) (node (lf 1728691) (lf 936825693676224524) (lf 1728691) (lf 1728691))) (node (node (lf 2214797333) (lf 138547391594540) (lf 2214797333) (lf 2214797333)) (node (lf 9224218816401005428890) (lf 9150503881753393463326) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 190221015138330) (lf 1130506869958737932) (lf 190221015138330) (lf 190221015138330)) (node (lf 3195139) (lf 14765113358) (lf 3195139) (lf 3195139))) (node (node (lf 10805829783) (lf 1144016568994218042) (lf 10805829783) (lf 10805829783)) (node (lf 127008023060679) (lf 1144027563506122796) (lf 127008023060679) (lf 127008023060679)) (node (lf 1044961022799544484) (lf 1022425977802244128) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3522863) (lf 96767089967126) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 155659) (lf 3309885) (lf 6936696432321592819738) (lf 155659)) (node (lf 10805829777) (lf 1135020364855738446) (lf 10805829777) (lf 10805829777)) (node (lf 7047159881) (lf 1144052852273938476) (lf 7047159881) (lf 7047159881)) (node (lf 57731273498665) (lf 1022424878693253158) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7379454317793767374980) (lf 3539307) (lf 6789194543922755797030) (lf 7379454317793767374980)) (node (lf 12550791339) (lf 138546786959388) (lf 12550791339) (lf 12550791339)) (node (lf 13893198023) (lf 1144031961552699446) (lf 13893198023) (lf 13893198023)) (node (lf 7449731119) (lf 5903624713299868942348) (lf 7449731119) (lf 7449731119))) (node (node (lf 14027071633) (lf 138547525812252) (lf 13959299134) (lf 14027071633)) (node (lf 12684927125) (lf 1135043453861691420) (lf 12684927125) (lf 12684927125)) (node (lf 16577667287) (lf 9372062994310682837068) (lf 16577667287) (lf 16577667287)) (node (lf 17114783959) (lf 6051207674188580175886) (lf 17114783959) (lf 17114783959))) (node (node (lf 3959660571) (lf 1135002772669693998) (lf 3959660571) (lf 3959660571)) (node (lf 69823216672799) (lf 9150611968144450551838) (lf 69823216672799) (lf 69823216672799)) (node (lf 139653010800798) (lf 1022431474152505358) (lf 139653010800798) (lf 139653010800798)) (node (lf 3162383) (lf 6493992585651732906004) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3375437) (lf 828746997992718362) (lf 1597579)) (node (lf 10773096719422698307588) (lf 1117015861816655968) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 614467) (lf 9150422825756193669166) (lf 614467) (lf 614467)) (node (lf 136904835899593) (lf 15235219512) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 11140579366) (lf 7453250302387237781643)) (node (lf 34637904994343) (lf 117653515976732) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858317001) (lf 7896125300132025040954) (lf 114912858317001) (lf 114912858317001)) (node (lf 15906513073) (lf 693631312589963276) (lf 15906513073) (lf 15906513073))) (node (node (lf 14161240211) (lf 1035914784774340638) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 7600842271570151194654) (lf 1515577) (lf 1515577)) (node (lf 53332287348761) (lf 9371954913417183887446) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905708339416) (lf 720654009865863182) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 15944730714125) (lf 126452763508790) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 113254932594732) (lf 13356277955) (lf 13356277955)) (node (lf 15101206689) (lf 1022420479572934678) (lf 15101206689) (lf 15101206689)) (node (lf 3326231) (lf 120956211675156) (lf 3326231) (lf 3326231)))) (node (node (node (lf 188423) (lf 3178841) (lf 6789149504627947126816) (lf 188423)) (node (lf 8486285992611741450374) (lf 1144040757645852677) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713566560397) (lf 9371954891426951331886) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056429) (lf 2056254) (lf 2056429) (lf 2056429))) (node (node (lf 81605370723237347941498886) (lf 136348368306183) (lf 114361021104176) (lf 81605370723237347941498886)) (node (lf 1071953480082866342) (lf 927853678659469340) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1761491) (lf 9298122885732774887482) (lf 1761491) (lf 1761491)) (node (lf 811059) (lf 91268860657676) (lf 811059) (lf 811059))) (node (node (lf 118208171548823) (lf 113258623778860) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638576050203) (lf 7527109338470707314718) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272265) (lf 9372081021903331885156) (lf 15101272265) (lf 15101272265)) (node (lf 139104999932092) (lf 101164599672846) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 34636831121431) (lf 1008908580172857402) (lf 34636831121431) (lf 34636831121431)) (node (lf 125907840344261) (lf 1144016568389681196) (lf 125907840344261) (lf 125907840344261)) (node (lf 64328477483077) (lf 15234973722) (lf 64328477483077) (lf 64328477483077)) (node (lf 3424547) (lf 720658407912374294) (lf 3424547) (lf 3424547)))) (node (node (node (lf 79791760605869320014184452) (lf 3514795) (lf 7674737335355692335136) (lf 79791760605869320014184452)) (node (lf 11879653543) (lf 1008893184392282140) (lf 11879653543) (lf 11879653543)) (node (lf 8707854109071898083468) (lf 1008918473160097846) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315693613) (lf 127558584336488) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473615) (lf 102263641554972) (lf 1044938474622795836) (lf 3288473615)) (node (lf 1450129) (lf 1035945568885194780) (lf 1450129) (lf 1450129)) (node (lf 118761350267028) (lf 9372080998813587701818) (lf 118761350267028) (lf 118761350267028)) (node (lf 8389566565) (lf 107761535320076) (lf 8389566565) (lf 8389566565))) (node (node (lf 5972959257) (lf 139647037456428) (lf 5972959257) (lf 5972959257)) (node (lf 68723570860077) (lf 8265069173412979130398) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218701) (lf 1022435872064864268) (lf 139103322218701) (lf 139103322218701)) (node (lf 3482023) (lf 6936651393026784149524) (lf 3482023) (lf 3482023))) (node (node (lf 10671546511) (lf 1026932874152804428) (lf 10671546511) (lf 10671546511)) (node (lf 127008023109831) (lf 1135024762163740716) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798918) (lf 124809335013408) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309873) (lf 990893083158052886) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548883) (lf 3178821) (lf 87971265249306) (lf 548883)) (node (lf 15100813457) (lf 1026938371710943318) (lf 15100813457) (lf 15100813457)) (node (lf 15638012103) (lf 1008901980485500974) (lf 15638012103) (lf 15638012103)) (node (lf 13282196222757233557544) (lf 15235072038) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 2885787659) (lf 3391859) (lf 6936804525309719674918) (lf 2885787659)) (node (lf 837765199679471754) (lf 918829986595848220) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040714383) (lf 1144037459110920246) (lf 16040714383) (lf 16040714383)) (node (lf 1958063) (lf 990873291277369356) (lf 1958063) (lf 1958063))) (node (node (lf 1543675923) (lf 783713205641134110) (lf 1802302) (lf 1543675923)) (node (lf 103366039732372) (lf 86865042833438) (lf 103366039732372) (lf 103366039732372)) (node (lf 135804250415255) (lf 9298122896727891165262) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528306077785) (lf 675618013592076302) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85231410240267290920763402) (lf 102263641554998) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685090977) (lf 9298275992726942973982) (lf 12685090977) (lf 12685090977)) (node (lf 53332287299617) (lf 16845488142) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326223) (lf 91269397528596) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 990895282449776666) (lf 7158066364012550996100)) (node (lf 1026913085091496068) (lf 1144037459715145824) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13758980235) (lf 8265060175009817395246) (lf 13758980235) (lf 13758980235)) (node (lf 909421) (lf 1022431477239513148) (lf 909421) (lf 909421))) (node (node (lf 42334217805837) (lf 3506557) (lf 7969822198936891752496) (lf 42334217805837)) (node (lf 91276186993368266130636814) (lf 136347495350300) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14027448521) (lf 9150503897146556252218) (lf 14027448521) (lf 14027448521)) (node (lf 1071986469257216176) (lf 6936696424625011425292) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1243006692703223812) (lf 1144001175831429150) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11511308765289750265880) (lf 8486285987109820284958) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66526963769369) (lf 9298276023513268551766) (lf 66526963769369) (lf 66526963769369)) (node (lf 136904768684216) (lf 87970459942926) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 33537319477269) (lf 138546787041285) (lf 33537319477269) (lf 33537319477269)) (node (lf 8338874188302428700867) (lf 126450682740780) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709622460577) (lf 124809334931478) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277083) (lf 108861583835156) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1237127) (lf 3342681) (lf 990888685782564896) (lf 1237127)) (node (lf 1384489) (lf 1144050653720461432) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 9372062977818008420398) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056431) (lf 1044959921408114758) (lf 2056431) (lf 2056431))) (node (node (lf 96217938927759) (lf 86870478536732) (lf 846777889176649784) (lf 96217938927759)) (node (lf 1071952929991475342) (lf 1117004865827602460) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430134419) (lf 9150593969139103825978) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 990888684440387596) (lf 2023651) (lf 2023651))) (node (node (lf 963853893275631750) (lf 125351036813317) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11584825526706189451290) (lf 8412553054010376405022) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 16711884953) (lf 1022398488668962828) (lf 16711884953) (lf 16711884953)) (node (lf 210015244697710) (lf 972855590743687182) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 34636696870927) (lf 1035930177937129530) (lf 34636696870927) (lf 34636696870927)) (node (lf 1630279) (lf 1117004865827602476) (lf 1630279) (lf 1630279)) (node (lf 107598382910851810972958756) (lf 1022408385615937568) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3260711) (lf 6936723451720333836310) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1384583) (lf 3457381) (lf 114359947362336) (lf 1384583)) (node (lf 12416524453) (lf 1134993975837704220) (lf 12416524453) (lf 12416524453)) (node (lf 12322920481182758551622) (lf 1135019264605519926) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1941733) (lf 15571116136) (lf 1941733) (lf 1941733))) (node (node (lf 5435957261) (lf 113258757996572) (lf 108864268189756) (lf 5435957261)) (node (lf 1466531) (lf 1026943867054456860) (lf 1466531) (lf 1466531)) (node (lf 48934106587207) (lf 9371873843126332932172) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 118756651761676) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416393367) (lf 837765197128482862) (lf 12416393367) (lf 12416393367)) (node (lf 1548475) (lf 9298086841542593069086) (lf 1548475) (lf 1548475)) (node (lf 17114603735) (lf 16845471756) (lf 17114603735) (lf 17114603735)) (node (lf 3178761) (lf 5903651739295679725588) (lf 3178761) (lf 3178761))) (node (node (lf 18144022470673) (lf 1135019265209892940) (lf 18144022470673) (lf 18144022470673)) (node (lf 8486466157489772093574) (lf 1117015860944044076) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407277777063) (lf 16845635616) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522871) (lf 103364159832086) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 6936723453919357091866) (lf 1335429)) (node (lf 87650737709102135901454371) (lf 1135024762768031830) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14564335817) (lf 1135002771930923054) (lf 14564335817) (lf 14564335817)) (node (lf 16712016103) (lf 124809335144496) (lf 16712016103) (lf 16712016103))) (node (node (lf 10403029131) (lf 3375481) (lf 101166210285606) (lf 10403029131)) (node (lf 59927477755949) (lf 1026916379263352860) (lf 59927477755949) (lf 59927477755949)) (node (lf 53331750412361) (lf 1144039658134208566) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718415) (lf 6493929530858903093260) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812127763) (lf 918821194462494750) (lf 14765572166) (lf 1812127763)) (node (lf 34638441930775) (lf 1008893184392396830) (lf 34638441930775) (lf 34638441930775)) (node (lf 16577650887) (lf 9150611994532729618510) (lf 16577650887) (lf 16577650887)) (node (lf 13872496543863466164280) (lf 82472901722126) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 86871821664394) (lf 113258757996598) (lf 86871821664394) (lf 86871821664394)) (node (lf 12617973936) (lf 837765192095219756) (lf 12617973936) (lf 12617973936)) (node (lf 193520556703776) (lf 1022431474555158548) (lf 193520556703776) (lf 193520556703776)) (node (lf 3277077) (lf 828743699457835028) (lf 3277077) (lf 3277077)))) (node (node (node (lf 303109) (lf 3244369) (lf 936833390257618970) (lf 303109)) (node (lf 56628540203047) (lf 1135032459349426276) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679437) (lf 9371873826633658515502) (lf 1679437) (lf 1679437)) (node (lf 909387) (lf 138003474776124) (lf 909387) (lf 909387))) (node (node (lf 79174300680324) (lf 3408255) (lf 103365904662576) (lf 79174300680324)) (node (lf 91277957943849737030778894) (lf 927843783054671900) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101206733) (lf 8265069188806141919290) (lf 15101206733) (lf 15101206733)) (node (lf 974965) (lf 87970325725196) (lf 974965) (lf 974965))) (node (node (lf 1220755) (lf 3624239109) (lf 1220755) (lf 1220755)) (node (lf 1515673) (lf 837756396002263070) (lf 1515673) (lf 1515673)) (node (lf 12691900407449987383320) (lf 9371972933313251541088) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2072701) (lf 747675607630135310) (lf 2072701) (lf 2072701))) (node (node (lf 10478020867438799962124) (lf 139647037456438) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11953940559313576148996) (lf 918836583665713196) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 843875) (lf 1022405086678351898) (lf 843875) (lf 843875)) (node (lf 3490077) (lf 6936669408524805292054) (lf 3490077) (lf 3490077)))) (node (node (node (lf 598023) (lf 3473755) (lf 846764695037116448) (lf 598023)) (node (lf 7046766631) (lf 1144052852877934716) (lf 7046766631) (lf 7046766631)) (node (lf 121509793800333) (lf 963872580610506806) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859755) (lf 124809335406672) (lf 1859755) (lf 1859755))) (node (node (lf 6420178585566483398790) (lf 9060057116) (lf 972878680487870520) (lf 6420178585566483398790)) (node (lf 11215841098488869093392) (lf 1008919572671741980) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14832787605) (lf 9150611983537613340730) (lf 14832787605) (lf 14832787605)) (node (lf 2056403) (lf 101164465455116) (lf 2056403) (lf 2056403))) (node (node (lf 1677910037) (lf 126452763508780) (lf 1677910037) (lf 1677910037)) (node (lf 102816351084699) (lf 9371783745845017919518) (lf 102816351084699) (lf 102816351084699)) (node (lf 5570650139) (lf 1022407284762116108) (lf 5570650139) (lf 5570650139)) (node (lf 1720444884563640382) (lf 108861181181966) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 88521357615255) (lf 1135009369605242938) (lf 88521357615255) (lf 88521357615255)) (node (lf 98531217821732469624815622) (lf 1008919572671741996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108474179749) (lf 1022420480244023328) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457325) (lf 91269531746326) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1384581) (lf 3457383) (lf 7305658340891777351716) (lf 1384581)) (node (lf 15637881001) (lf 102258474057756) (lf 15637881001) (lf 15637881001)) (node (lf 114912858300615) (lf 1117005965339246646) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906676941) (lf 5903597691702104670220) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731956877) (lf 125353251864604) (lf 1044956072446328892) (lf 9731956877)) (node (lf 12685090995) (lf 1144037459110920220) (lf 12685090995) (lf 12685090995)) (node (lf 12618104419557713788998) (lf 9298122895628379537484) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523800631) (lf 5534689832924518449166) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563877013) (lf 963865986829303854) (lf 14563877013) (lf 14563877013)) (node (lf 34638576148527) (lf 9298122870339612098590) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114603679) (lf 1022405085873045518) (lf 17114603679) (lf 17114603679)) (node (lf 3293449) (lf 84672327663636) (lf 3293449) (lf 3293449))) (node (node (lf 10625473221738958618640) (lf 963883579015348302) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5436416071) (lf 1117018059967332396) (lf 5436416071) (lf 5436416071)) (node (lf 135805189808295) (lf 1022425978070679588) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277113) (lf 10066837526) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 90119) (lf 3473723) (lf 114359276273686) (lf 90119)) (node (lf 10625756950164750401552) (lf 1035941173053407310) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 7047028805) (lf 1144040757645852716) (lf 7047028805) (lf 7047028805)) (node (lf 9076870067985174806694) (lf 1022420480646676518) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1384601) (lf 3391851) (lf 11006361636) (lf 1384601)) (node (lf 3959791659) (lf 125351036813340) (lf 3959791659) (lf 3959791659)) (node (lf 114912858267791) (lf 1035945568885194806) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449927727) (lf 990869992742436876) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456909) (lf 138546786828293) (lf 120959567183934) (lf 11879456909)) (node (lf 12685090981) (lf 1117019159478976540) (lf 12685090981) (lf 12685090981)) (node (lf 14564384979) (lf 9371972922318135263308) (lf 14564384979) (lf 14564384979)) (node (lf 16712130791) (lf 81373390077966) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 1116988374025961518) (lf 1269787) (lf 1269787)) (node (lf 69823216705567) (lf 9298167906335885885470) (lf 69823216705567) (lf 69823216705567)) (node (lf 139653010866382) (lf 1022418280012775438) (lf 139653010866382) (lf 139653010866382)) (node (lf 3260685) (lf 7674566191972782178324) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3260743) (lf 7969786158045244817434) (lf 1597575)) (node (lf 8338730055520019054755) (lf 1026943869403299936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302231115) (lf 8264979110216524578862) (lf 5302231115) (lf 5302231115)) (node (lf 16712016101) (lf 1022431476971077688) (lf 16712016101) (lf 16712016101))) (node (node (lf 13624270987) (lf 3187075) (lf 936839987327385638) (lf 13624270987)) (node (lf 90673421238057828838834188) (lf 102258474139676) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12396576851988690042896) (lf 1144050653250650166) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040730801) (lf 6125012663782550487052) (lf 16040730801) (lf 16040730801))) (node (node (lf 12013723795) (lf 1026907585385365534) (lf 12013723795) (lf 12013723795)) (node (lf 93696104703966975552176150) (lf 1144001175226777630) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777753) (lf 9372081009808703979598) (lf 1777753) (lf 1777753)) (node (lf 136905775456441) (lf 84671925010446) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 18143888236565) (lf 125351036895237) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 1144009971319816236) (lf 1597507) (lf 1597507)) (node (lf 15101304993) (lf 1022405086409916438) (lf 15101304993) (lf 15101304993)) (node (lf 3227927) (lf 103364025614356) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1613957) (lf 3424599) (lf 114359544709146) (lf 1613957)) (node (lf 127005338443943) (lf 1135033558256893957) (lf 127005338443943) (lf 127005338443943)) (node (lf 121510062301387) (lf 8486511175887282241582) (lf 121510062301387) (lf 121510062301387)) (node (lf 13355938164704931299370) (lf 16846127166) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 43433863667727) (lf 9059926021) (lf 107763951239216) (lf 43433863667727)) (node (lf 131403519221903) (lf 1116994970222805020) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728595) (lf 8265105217603160948794) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 7674593209172499939340) (lf 974931) (lf 974931))) (node (node (lf 84023517438318590189256710) (lf 102263641554988) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1531963) (lf 1116979577059983390) (lf 1531963) (lf 1531963)) (node (lf 123709622509769) (lf 9372081019704308629600) (lf 123709622509769) (lf 123709622509769)) (node (lf 1711436585663037500) (lf 990888684574605326) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 18144022454287) (lf 963872583764852794) (lf 18144022454287) (lf 18144022454287)) (node (lf 125907840311491) (lf 1035930175722176556) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859779) (lf 1130522264061280282) (lf 1859779) (lf 1859779)) (node (lf 3211553) (lf 6125039690877872898070) (lf 3211553) (lf 3211553)))) (node (node (node (lf 598033) (lf 3408225) (lf 10737926176) (lf 598033)) (node (lf 7046832169) (lf 918821190502694940) (lf 7046832169) (lf 7046832169)) (node (lf 8707800064226900869260) (lf 1135009369000722486) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 1044959922616074328) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 102258473926661) (lf 118759604551736) (lf 1187857)) (node (lf 1450159) (lf 1144027563506122780) (lf 1450159) (lf 1450159)) (node (lf 14832672917) (lf 9371981919621785370682) (lf 14832672917) (lf 14832672917)) (node (lf 1126035161941164210) (lf 972854491232059404) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 3825410069) (lf 138547525812268) (lf 3825410069) (lf 3825410069)) (node (lf 1126002723126591642) (lf 9298077834343338311710) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 190221015138330) (lf 124803965501452) (lf 190221015138330) (lf 190221015138330)) (node (lf 3227907) (lf 127552879132686) (lf 3227907) (lf 3227907))) (node (node (lf 10805829775) (lf 927853682484691020) (lf 10805829775) (lf 10805829775)) (node (lf 118211393151171) (lf 1008923970718318636) (lf 118211393151171) (lf 118211393151171)) (node (lf 1062975421309026468) (lf 1022431475360464928) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3178801) (lf 6936804516513626652694) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286731) (lf 3309887) (lf 720660606935629850) (lf 286731)) (node (lf 123705863954577) (lf 1144027563976278094) (lf 123705863954577) (lf 123705863954577)) (node (lf 13490512069) (lf 837765192095285294) (lf 13490512069) (lf 13490512069)) (node (lf 66527500754985) (lf 1022425978204897318) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1138699) (lf 3285391) (lf 990888686185218086) (lf 1138699)) (node (lf 11745452171) (lf 139646432804892) (lf 11745452171) (lf 11745452171)) (node (lf 13893197967) (lf 1026943867054456886) (lf 13893197967) (lf 13893197967)) (node (lf 1958119) (lf 6936642381429482881036) (lf 1958119) (lf 1958119))) (node (node (lf 14027202705) (lf 139646903238684) (lf 120960775290942) (lf 14027202705)) (node (lf 103366442500260) (lf 1144050653250650140) (lf 103366442500260) (lf 103366442500260)) (node (lf 14564384919) (lf 9372081008709192351820) (lf 14564384919) (lf 14564384919)) (node (lf 16577781975) (lf 6124994650483552600078) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959676955) (lf 1144009971790233646) (lf 3959676955) (lf 3959676955)) (node (lf 69823216607263) (lf 9298185920734395400222) (lf 69823216607263) (lf 69823216607263)) (node (lf 1144037465017401502) (lf 124809334865934) (lf 1144037465017401502) (lf 1144037465017401502)) (node (lf 3211535) (lf 738671706910261268) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3457357) (lf 990893083426488346) (lf 1335443)) (node (lf 11342749859) (lf 1117015861950873696) (lf 11342749859) (lf 11342749859)) (node (lf 614411) (lf 9297996778346138517550) (lf 614411) (lf 614411)) (node (lf 16712016073) (lf 16845832248) (lf 16712016073) (lf 16712016073))) (node (node (lf 1155085) (lf 3416479) (lf 114360350015526) (lf 1155085)) (node (lf 26941189316623) (lf 123151745204252) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085573325) (lf 8265060181606887161914) (lf 123709085573325) (lf 123709085573325)) (node (lf 15638077617) (lf 7969687071156861091852) (lf 15638077617) (lf 15638077617))) (node (node (lf 7748434236364146507923) (lf 1134993976442454046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 7895990176750040891422) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426882121) (lf 9371972927815693402198) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905708339384) (lf 7674566188674247294990) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 33537051025429) (lf 126452897726518) (lf 33537051025429) (lf 33537051025429)) (node (lf 13624713411) (lf 117653515976748) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961617) (lf 124804636590102) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162395) (lf 9932619796) (lf 3162395) (lf 3162395)))) (node (node (node (lf 319495) (lf 3211609) (lf 7231871362397781671968) (lf 319495)) (node (lf 1035920284480454790) (lf 1144040758250029158) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121509793849485) (lf 9150620984139798331438) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941707) (lf 1022425980218163268) (lf 1941707) (lf 1941707))) (node (node (lf 81605370723245044590043142) (lf 138547525812229) (lf 118759067680816) (lf 81605370723245044590043142)) (node (lf 8781442908838841073806) (lf 963882476215304220) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728707) (lf 9371909862027747311674) (lf 1728707) (lf 1728707)) (node (lf 679987) (lf 6789194529629104635916) (lf 679987) (lf 679987))) (node (node (lf 118208171532435) (lf 113258757996588) (lf 118208171532435) (lf 118208171532435)) (node (lf 11584834534455804051498) (lf 7600896314765679738910) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 16711950553) (lf 9372081023002843512934) (lf 16711950553) (lf 16711950553)) (node (lf 1139548160517701820) (lf 846754799432466446) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 34636831121423) (lf 1026922978548154426) (lf 34636831121423) (lf 34636831121423)) (node (lf 15369576645) (lf 963882476215304236) (lf 15369576645) (lf 15369576645)) (node (lf 57731139018789) (lf 16845586458) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195173) (lf 990879889018322966) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1106053) (lf 3539297) (lf 990900780410650656) (lf 1106053)) (node (lf 12416524455) (lf 1026907583170199580) (lf 12416524455) (lf 12416524455)) (node (lf 1695823) (lf 1026932871938015286) (lf 1695823) (lf 1695823)) (node (lf 8389501005) (lf 1802339) (lf 8389501005) (lf 8389501005))) (node (node (lf 5435957263) (lf 112159112134684) (lf 12616974396) (lf 5435957263)) (node (lf 1466419) (lf 1117010363385823260) (lf 1466419) (lf 1466419)) (node (lf 120960373522580) (lf 7896134317226884448332) (lf 120960373522580) (lf 120960373522580)) (node (lf 2023543) (lf 990900779068473356) (lf 2023543) (lf 2023543))) (node (node (lf 5973155865) (lf 95666437537838) (lf 5973155865) (lf 5973155865)) (node (lf 68723570860061) (lf 8412643126002923978782) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980353229) (lf 124809334849548) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 675621312126959636) (lf 3514795) (lf 3514795))) (node (node (lf 720663361889681550) (lf 1035940071326973957) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 7896134315035445444742) (lf 1144031961552699436) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563847118798886) (lf 138003474546720) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408183) (lf 101165136543766) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 738675005445144602) (lf 77978150488493595035746308)) (node (lf 1008894837821472912) (lf 1035945568885194757) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14027399365) (lf 1026916379263418414) (lf 14027399365) (lf 14027399365)) (node (lf 15638257893) (lf 16845684774) (lf 15638257893) (lf 15638257893))) (node (node (lf 1812062219) (lf 3424627) (lf 7674674288259443916838) (lf 1812062219)) (node (lf 33538393350181) (lf 927837185984806940) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781587041621250719886) (lf 1035953265466703926) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718439) (lf 81373255860236) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812111379) (lf 86870344515614) (lf 15570108478) (lf 1812111379)) (node (lf 103366442385556) (lf 837756396002181150) (lf 103366442385556) (lf 103366442385556)) (node (lf 14430134471) (lf 9371909873022863589454) (lf 14430134471) (lf 14430134471)) (node (lf 66528305946681) (lf 7305586271203111387150) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 102815008776339) (lf 112159112134710) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685025441) (lf 9372062969021915398174) (lf 12685025441) (lf 12685025441)) (node (lf 193520556769360) (lf 1022401787740766228) (lf 193520556769360) (lf 193520556769360)) (node (lf 3178773) (lf 792714902438805524) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1089541) (lf 3490127) (lf 103364428267546) (lf 1089541)) (node (lf 1368103) (lf 1035953265466703877) (lf 1368103) (lf 1368103)) (node (lf 13893198019) (lf 7896134300734210031662) (lf 13893198019) (lf 13893198019)) (node (lf 893027) (lf 1130517868296405052) (lf 893027) (lf 893027))) (node (node (lf 80999653353768227677749252) (lf 3539325) (lf 8560118009296671146032) (lf 80999653353768227677749252)) (node (lf 91277957943850287122169894) (lf 138546787041308) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101206735) (lf 9298077849736501100602) (lf 15101206735) (lf 15101206735)) (node (lf 130857723101360) (lf 720652910354235404) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1243008891726479364) (lf 95660598984709) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 11511308765289750265880) (lf 9150368773764572102686) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12691792317210438467608) (lf 9372062999808240975958) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2072827) (lf 6125057700878335901710) (lf 2072827) (lf 2072827))) (node (node (lf 33537319477261) (lf 138547391594550) (lf 33537319477261) (lf 33537319477261)) (node (lf 1613893) (lf 136347495350316) (lf 1613893) (lf 1613893)) (node (lf 1013430876934635680) (lf 1044959918186889238) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3375389) (lf 114359142055956) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1368199) (lf 3359067) (lf 96767761055776) (lf 1368199)) (node (lf 2751782949) (lf 1144050653854679160) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301325) (lf 9372080992216517935150) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958091) (lf 15235334214) (lf 1958091) (lf 1958091))) (node (node (lf 113811198713999) (lf 2953019397) (lf 990895284463042616) (lf 113811198713999)) (node (lf 1450033) (lf 1135019264605519900) (lf 1450033) (lf 1450033)) (node (lf 14564352197) (lf 9298167921729048674362) (lf 14564352197) (lf 14564352197)) (node (lf 2023635) (lf 96766418878476) (lf 2023635) (lf 2023635))) (node (node (lf 963857191877664902) (lf 125353251864620) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11584834533905444192282) (lf 8486340030305348829214) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 136904298930377) (lf 1022399588180606988) (lf 136904298930377) (lf 136904298930377)) (node (lf 1720444884563640382) (lf 120955809021966) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 34636696838159) (lf 1116994971095728186) (lf 34636696838159) (lf 34636696838159)) (node (lf 56630687948871) (lf 1135019264605519916) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076771388835266596) (lf 1022413883174158368) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309863) (lf 747680005676646422) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646727) (lf 3359079) (lf 118757993938976) (lf 1646727)) (node (lf 15637749925) (lf 1144001175226662940) (lf 15637749925) (lf 15637749925)) (node (lf 12322920481182758551566) (lf 963883575726948406) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2072813) (lf 16846225512) (lf 2072813) (lf 2072813))) (node (node (lf 3288604689) (lf 117656670355484) (lf 114361826410556) (lf 3288604689)) (node (lf 1466515) (lf 1035951066443415580) (lf 1466515) (lf 1466515)) (node (lf 48934106587159) (lf 8412679180088710447180) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147447) (lf 1044956069225103372) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563877015) (lf 837765197262700590) (lf 14563877015) (lf 14563877015)) (node (lf 16980091067) (lf 9371873817837565493278) (lf 16980091067) (lf 16980091067)) (node (lf 15101255839) (lf 675618016075104270) (lf 15101255839) (lf 15101255839)) (node (lf 3211529) (lf 6936669407425293664276) (lf 3211529) (lf 3211529))) (node (node (lf 53328528793629) (lf 1135019265344110668) (lf 53328528793629) (lf 53328528793629)) (node (lf 8486466157489704943750) (lf 1135030259721961516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805324288167) (lf 1022408385884373028) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178809) (lf 936831191234363414) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 747682204699901978) (lf 1597573)) (node (lf 11208532131) (lf 1135024762902249558) (lf 11208532131) (lf 11208532131)) (node (lf 15638077641) (lf 1144009971319881774) (lf 15638077641) (lf 15638077641)) (node (lf 15638257865) (lf 15235153968) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476770955) (lf 3408249) (lf 846767993571999782) (lf 11476770955)) (node (lf 33538124849165) (lf 1035923578652311580) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750412305) (lf 1117019159478976566) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718383) (lf 6936651388628737638412) (lf 17114718383) (lf 17114718383))) (node (node (lf 5570224147) (lf 927828393717252126) (lf 127556637229126) (lf 5570224147)) (node (lf 31339772698647) (lf 1026907583170314270) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430036119) (lf 9371972923417646891086) (lf 14430036119) (lf 14430036119)) (node (lf 13872496543863466033208) (lf 6493947546356924235790) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 102265185853586) (lf 117656670355510) (lf 102265185853586) (lf 102265185853586)) (node (lf 12617973920) (lf 1008901980485435436) (lf 12617973920) (lf 12617973920)) (node (lf 1585320401054597152) (lf 1022435872601735188) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293461) (lf 990893083023835156) (lf 3293461) (lf 3293461)))) (node (node (node (lf 565253) (lf 3260753) (lf 972862187813453850) (lf 565253)) (node (lf 88858040197222780681601030) (lf 1135032459483644004) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388872717) (lf 8265105211006091182126) (lf 44535388872717) (lf 44535388872717)) (node (lf 909355) (lf 15235252284) (lf 909355) (lf 909355))) (node (node (lf 918813498284261508) (lf 3441023) (lf 972874282441359408) (lf 918813498284261508)) (node (lf 97318524510375) (lf 963872580610506780) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027432081) (lf 8486430117691059191866) (lf 14027432081) (lf 14027432081)) (node (lf 958563) (lf 7231862344203410636812) (lf 958563) (lf 958563))) (node (node (lf 1253525) (lf 8925921324) (lf 1253525) (lf 1253525)) (node (lf 2039993) (lf 918821190502891550) (lf 2039993) (lf 2039993)) (node (lf 15101272279) (lf 9150621011627589025888) (lf 15101272279) (lf 15101272279)) (node (lf 208915598835820) (lf 990883187016384526) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10478020865789331144716) (lf 918836587491065914) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11953940561512800755716) (lf 927843783054671916) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 811075) (lf 1022420479841370138) (lf 811075) (lf 811075)) (node (lf 3522845) (lf 693636810148102166) (lf 3522845) (lf 3522845)))) (node (node (node (lf 139269) (lf 3490139) (lf 990895282852429856) (lf 139269)) (node (lf 3288670245) (lf 86864371630108) (lf 3288670245) (lf 3288670245)) (node (lf 130305886822541) (lf 1008908577555300406) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056395) (lf 1044959922079203408) (lf 2056395) (lf 2056395))) (node (node (lf 7600770206283894702214) (lf 95666437472284) (lf 120958627594296) (lf 7600770206283894702214)) (node (lf 1369121227842846736) (lf 1026933971449659420) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14161584277) (lf 9298185936127558189114) (lf 14161584277) (lf 14161584277)) (node (lf 2056371) (lf 846753699920838668) (lf 2056371) (lf 2056371))) (node (node (lf 2214797335) (lf 136348368306220) (lf 2214797335) (lf 2214797335)) (node (lf 1126003273486450858) (lf 7600977379558972555294) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 23220338762) (lf 1022408384273760268) (lf 23220338762) (lf 23220338762)) (node (lf 17114783983) (lf 114358739402766) (lf 17114783983) (lf 17114783983))) (node (node (lf 88521357615247) (lf 1135009369739460666) (lf 88521357615247) (lf 88521357615247)) (node (lf 98531217821735768226848774) (lf 1026933971449659436) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130307497435301) (lf 1130506871300915232) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522861) (lf 7231916392896497319958) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1646725) (lf 3506535) (lf 8560036937906308562980) (lf 1646725)) (node (lf 8560118009301034123428) (lf 112155286667292) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027448523) (lf 1135020364117164086) (lf 14027448523) (lf 14027448523)) (node (lf 16980484301) (lf 6124958620587021942796) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805715087) (lf 125353386082332) (lf 14765490236) (lf 10805715087)) (node (lf 12416606357) (lf 1035953265466703900) (lf 12416606357) (lf 12416606357)) (node (lf 12618104419557713788950) (lf 9371909871923351961676) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986798679) (lf 5903624714399380570126) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416458905) (lf 1008901983103090734) (lf 12416458905) (lf 12416458905)) (node (lf 34638576148511) (lf 9371909846634584522782) (lf 34638576148511) (lf 34638576148511)) (node (lf 17114521807) (lf 1130491476929937422) (lf 17114521807) (lf 17114521807)) (node (lf 3326217) (lf 6789122476433113088020) (lf 3326217) (lf 3326217))) (node (node (lf 87046200935750735069642768) (lf 1008919575154917454) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5973286983) (lf 1135032458745249836) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266394310) (lf 1022431475628900388) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309881) (lf 107762206408726) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 155655) (lf 3506491) (lf 118757322850326) (lf 155655)) (node (lf 10805829785) (lf 1117005966212005966) (lf 10805829785) (lf 10805829785)) (node (lf 5973352521) (lf 1135043453861691436) (lf 5973352521) (lf 5973352521)) (node (lf 1908841) (lf 124805710331942) (lf 1908841) (lf 1908841))) (node (node (lf 1646745) (lf 3457387) (lf 14765293604) (lf 1646745)) (node (lf 3959808043) (lf 126450682658844) (lf 3959808043) (lf 3959808043)) (node (lf 16040730831) (lf 1117010363385823286) (lf 16040730831) (lf 16040730831)) (node (lf 8523735119) (lf 78074720927756) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940557) (lf 138547391594524) (lf 13288128574) (lf 14026940557)) (node (lf 12685090965) (lf 1135033558256893980) (lf 12685090965) (lf 12685090965)) (node (lf 119311441748167) (lf 9371981929517390020684) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130775) (lf 5682272792713718054926) (lf 16712130775) (lf 16712130775))) (node (node (lf 32437673631771) (lf 1116988374160179246) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638307647519) (lf 9371954882630858309662) (lf 34638307647519) (lf 34638307647519)) (node (lf 123159665295518) (lf 1022420479036063758) (lf 123159665295518) (lf 123159665295518)) (node (lf 3293453) (lf 990879888884105236) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3293511) (lf 990888685379911706) (lf 1204363)) (node (lf 1351717) (lf 1035951068523839584) (lf 1351717) (lf 1351717)) (node (lf 630859) (lf 8412553062806469427246) (lf 630859) (lf 630859)) (node (lf 15638241481) (lf 1022435875017654328) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476885643) (lf 3219847) (lf 972868784883220518) (lf 11476885643)) (node (lf 90673421238059478307602444) (lf 112155286749212) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12396644407632502259728) (lf 1144052852273938486) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15906709713) (lf 6493947545257412608012) (lf 15906709713) (lf 15906709713))) (node (node (lf 14161207443) (lf 1035914782559158277) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 6862972508620426952734) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348809) (lf 8486511197877514797142) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905775325369) (lf 6125039686479826386958) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 18143888236557) (lf 125353251864630) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 102258474139692) (lf 4765294659) (lf 4765294659)) (node (lf 15101272273) (lf 1022408384944848918) (lf 15101272273) (lf 15101272273)) (node (lf 3277079) (lf 936830091722735636) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1105927) (lf 3473751) (lf 118757591285786) (lf 1105927)) (node (lf 127005338427555) (lf 1135033558861054054) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724082829) (lf 9150593962542034059310) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958125) (lf 127558583386174) (lf 1958125) (lf 1958125))) (node (node (lf 81604190059559036492267526) (lf 9060057093) (lf 7969885249331675054128) (lf 81604190059559036492267526)) (node (lf 131403384938639) (lf 1135009369000722460) (lf 131403384938639) (lf 131403384938639)) (node (lf 712787) (lf 8486466146488078221370) (lf 712787) (lf 712787)) (node (lf 974899) (lf 990883186882166796) (lf 974899) (lf 974899))) (node (node (lf 84023517546404981246148614) (lf 112159112134700) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638710399027) (lf 1134993975837900830) (lf 34638710399027) (lf 34638710399027)) (node (lf 136904298930391) (lf 9371981942711529554020) (lf 136904298930391) (lf 136904298930391)) (node (lf 139105000063196) (lf 96766553096206) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 34636831121435) (lf 963872583899070522) (lf 34636831121435) (lf 34636831121435)) (node (lf 15369543875) (lf 1116994970222805036) (lf 15369543875) (lf 15369543875)) (node (lf 1859747) (lf 124809334964250) (lf 1859747) (lf 1859747)) (node (lf 3244321) (lf 6789122477532624715798) (lf 3244321) (lf 3244321)))) (node (node (node (lf 335897) (lf 3473761) (lf 7305793446681575456800) (lf 335897)) (node (lf 7046897705) (lf 927828389891653660) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898132620) (lf 1144016568389681206) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501029) (lf 15235481688) (lf 8389501029) (lf 8389501029))) (node (node (lf 1140973581) (lf 102263507337244) (lf 14765457464) (lf 1140973581)) (node (lf 11879702673) (lf 1008923970718318620) (lf 11879702673) (lf 11879702673)) (node (lf 120960776290500) (lf 9298276008120105762874) (lf 120960776290500) (lf 120960776290500)) (node (lf 8389599349) (lf 120955674804236) (lf 8389599349) (lf 8389599349))) (node (node (lf 5972893717) (lf 139646432804869) (lf 5972893717) (lf 5972893717)) (node (lf 1548349) (lf 9371864810638310735902) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 1022425976460066828) (lf 15101305037) (lf 15101305037)) (node (lf 3260675) (lf 5903633724897170210836) (lf 3260675) (lf 3260675))) (node (node (lf 10671579287) (lf 963882479369502796) (lf 10671579287) (lf 10671579287)) (node (lf 127007486173379) (lf 1026938369496236076) (lf 127007486173379) (lf 127007486173379)) (node (lf 1892455) (lf 1130517866417356832) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 828744798969462806) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548875) (lf 3350935) (lf 7969714100451206758426) (lf 548875)) (node (lf 15100813471) (lf 1008923973201428566) (lf 15100813471) (lf 15100813471)) (node (lf 14027399367) (lf 927837185984872494) (lf 14027399367) (lf 14027399367)) (node (lf 66527500738601) (lf 1022431475763118118) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1006739467) (lf 3482023) (lf 8560081975002093977638) (lf 1006739467)) (node (lf 12550758563) (lf 95661135872028) (lf 12550758563) (lf 12550758563)) (node (lf 16040714439) (lf 1117015860944044086) (lf 16040714439) (lf 16040714439)) (node (lf 2089199) (lf 666609714825691148) (lf 2089199) (lf 2089199))) (node (node (lf 7674638256168252850316) (lf 139647037456412) (lf 14496235582) (lf 7674638256168252850316)) (node (lf 103366442500244) (lf 1144052852273938460) (lf 103366442500244) (lf 103366442500244)) (node (lf 135804250415303) (lf 8265105228598277226574) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050661371723990) (lf 6493929531958414721038) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 3959644179) (lf 1144009971924451374) (lf 3959644179) (lf 3959644179)) (node (lf 11732412989545260630046) (lf 9150620975343705309214) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 139652339712158) (lf 1044959917650018318) (lf 139652339712158) (lf 139652339712158)) (node (lf 3244303) (lf 6789149498030877360148) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3408207) (lf 101165404979226) (lf 1597587)) (node (lf 15369281699) (lf 1135030260326170720) (lf 15369281699) (lf 15369281699)) (node (lf 13893214411) (lf 9371783754641110941742) (lf 13893214411) (lf 13893214411)) (node (lf 16712016041) (lf 1022424880169648188) (lf 16712016041) (lf 16712016041))) (node (node (lf 24740957888523) (lf 3441021) (lf 118758396592166) (lf 24740957888523)) (node (lf 34637904994319) (lf 125351036895260) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027448525) (lf 8412634134196832010298) (lf 14027448525) (lf 14027448525)) (node (lf 130857723298000) (lf 990876589812301836) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1220629) (lf 1134993976576671774) (lf 1220629) (lf 1220629)) (node (lf 66524279136281) (lf 8264925058224903012382) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526426882073) (lf 9298194958719975735382) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905708208312) (lf 7969714093854136991758) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 33537051025421) (lf 136348368306230) (lf 33537051025421) (lf 33537051025421)) (node (lf 13624729795) (lf 123151745204268) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961569) (lf 1022425977131155478) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195163) (lf 990899680093700116) (lf 3195163) (lf 3195163)))) (node (node (node (lf 581639) (lf 3227993) (lf 7674593220167616217120) (lf 581639)) (node (lf 1035923583082487942) (lf 1135043454465704056) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 121510062301381) (lf 9298194936729743179822) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941675) (lf 15235317828) (lf 1941675) (lf 1941675))) (node (node (lf 81605370723245044522893318) (lf 86863432089605) (lf 14765391920) (lf 81605370723245044522893318)) (node (lf 1071953480082866318) (lf 1008918473160097820) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1728659) (lf 8412724206189379584058) (lf 1728659) (lf 1728659)) (node (lf 13651122103079349665842) (lf 792710504392294412) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 711652314142883974) (lf 117656670355500) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11584834534455804051482) (lf 7896044219945569435678) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101272217) (lf 9372081032898448162936) (lf 15101272217) (lf 15101272217)) (node (lf 1139548160517701820) (lf 990895281644470286) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 17044242358287) (lf 1026922978682372154) (lf 17044242358287) (lf 17044242358287)) (node (lf 15369609413) (lf 1008918473160097836) (lf 15369609413) (lf 15369609413)) (node (lf 107598678076773038304280644) (lf 1022407286104293408) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162407) (lf 87970996813846) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1187975) (lf 3391845) (lf 108862389141536) (lf 1187975)) (node (lf 15637749927) (lf 1035914782559158300) (lf 15637749927) (lf 15637749927)) (node (lf 44535523106831) (lf 1035940071326974006) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389500973) (lf 1859804) (lf 8389500973) (lf 8389500973))) (node (node (lf 2214731789) (lf 112159246352412) (lf 107764756545596) (lf 2214731789)) (node (lf 3959873587) (lf 1135024762163740700) (lf 3959873587) (lf 3959873587)) (node (lf 120960776175764) (lf 9150512914241415659596) (lf 120960776175764) (lf 120960776175764)) (node (lf 8523817079) (lf 108861046964236) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268893333) (lf 95666571755566) (lf 10268893333) (lf 10268893333)) (node (lf 68723570745373) (lf 8486430102297896402974) (lf 68723570745373) (lf 68723570745373)) (node (lf 138553499295948) (lf 1044959917515800588) (lf 138553499295948) (lf 138553499295948)) (node (lf 3547567) (lf 7674521155976508391444) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 1035940073541779532) (lf 1318945) (lf 1318945)) (node (lf 8486430125394151096454) (lf 1026943867054456876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563297027211302) (lf 1044959918857977888) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424567) (lf 846759197478977558) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 90170288537626) (lf 1138821)) (node (lf 1335331) (lf 1035945571099918422) (lf 1335331) (lf 1335331)) (node (lf 14564270277) (lf 1035923578652377134) (lf 14564270277) (lf 14564270277)) (node (lf 136904835916005) (lf 1022425978875985968) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5033287691) (lf 3506547) (lf 990893084231794726) (lf 5033287691)) (node (lf 26941055082509) (lf 963865983540641820) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 1117018059967332406) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 5682272791614206427148) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422724115) (lf 86870478733342) (lf 14765555780) (lf 3422724115)) (node (lf 31339772796951) (lf 918821190502809630) (lf 31339772796951) (lf 31339772796951)) (node (lf 14430134423) (lf 9150593980134220103758) (lf 14430134423) (lf 14430134423)) (node (lf 66527500640313) (lf 7969669057857863204878) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 102815008776331) (lf 112159246352438) (lf 102815008776331) (lf 102815008776331)) (node (lf 12416589985) (lf 9372080983420424912926) (lf 12416589985) (lf 12416589985)) (node (lf 1585320401054597152) (lf 720657310883774484) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195157) (lf 990888684977258516) (lf 3195157) (lf 3195157)))) (node (node (node (lf 106501) (lf 3178833) (lf 882790193923866650) (lf 106501)) (node (lf 30239724216359) (lf 1035953267547095140) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893197963) (lf 9150512897748741242926) (lf 13893197963) (lf 13893197963)) (node (lf 893003) (lf 1022435875286089788) (lf 893003) (lf 893003))) (node (node (lf 81000833945388945089052676) (lf 3359103) (lf 101166881374256) (lf 81000833945388945089052676)) (node (lf 91277957943850287122169870) (lf 139646432886812) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448465) (lf 9371864826031473524794) (lf 14027448465) (lf 14027448465)) (node (lf 130857454665904) (lf 7674566187574735667212) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 1243008891927830532) (lf 95666437472300) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1405189058262794264) (lf 9297942726354516951070) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 12691900403601495359512) (lf 9372081014206750490710) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2089211) (lf 90169483231246) (lf 2089211) (lf 2089211))) (node (node (lf 33537050976269) (lf 138547525812278) (lf 33537050976269) (lf 33537050976269)) (node (lf 55530505150531) (lf 138546787041324) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859683) (lf 15234940950) (lf 1859683) (lf 1859683)) (node (lf 3391773) (lf 14765162516) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1630343) (lf 3391835) (lf 828750296527601696) (lf 1630343)) (node (lf 3288670247) (lf 1144052852273938437) (lf 3288670247) (lf 3288670247)) (node (lf 130306155323533) (lf 918836583665713206) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958059) (lf 16845946950) (lf 1958059) (lf 1958059))) (node (node (lf 96217938911371) (lf 8925839388) (lf 103366441533496) (lf 96217938911371)) (node (lf 26941189365801) (lf 1144026463994478620) (lf 26941189365801) (lf 26941189365801)) (node (lf 14564352149) (lf 9371954898024021098554) (lf 14564352149) (lf 14564352149)) (node (lf 2023603) (lf 828739301411323916) (lf 2023603) (lf 2023603))) (node (node (lf 963857191810515078) (lf 125351036813319) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 103916399648923) (lf 9150422816960100646942) (lf 103916399648923) (lf 103916399648923)) (node (lf 136904298930329) (lf 1022401787203895308) (lf 136904298930329) (lf 136904298930329)) (node (lf 210015244697662) (lf 9529966606) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 10551816850933027094542) (lf 1116994971229945914) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 98530627489893313900199942) (lf 1144026463994478636) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307766132933) (lf 1130500274231050272) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375405) (lf 7674593214670058078230) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1187973) (lf 3408231) (lf 14765260832) (lf 1187973)) (node (lf 12416589993) (lf 95660598984732) (lf 12416589993) (lf 12416589993)) (node (lf 12322920481182758518798) (lf 1008919572671742006) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1941709) (lf 5534662810227242549260) (lf 1941709) (lf 1941709))) (node (node (lf 5436088337) (lf 117656804573212) (lf 990910677894496316) (lf 5436088337)) (node (lf 12550824099) (lf 1117015860944044060) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 8486466156383682871372) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 14765096972) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780629) (lf 918829990555516974) (lf 10805780629) (lf 10805780629)) (node (lf 16980091067) (lf 8265105202209998159902) (lf 16980091067) (lf 16980091067)) (node (lf 17114603727) (lf 1022399588314824718) (lf 17114603727) (lf 17114603727)) (node (lf 3227913) (lf 693635710636474388) (lf 3227913) (lf 3227913))) (node (node (lf 53328528777241) (lf 1144026464464650316) (lf 53328528777241) (lf 53328528777241)) (node (lf 1646665) (lf 1144037459110920236) (lf 1646665) (lf 1646665)) (node (lf 128108608413863) (lf 1022420480512458788) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211577) (lf 972859988790198294) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 990883187821690906) (lf 1138823)) (node (lf 11476967587) (lf 1144031962022789206) (lf 11476967587) (lf 11476967587)) (node (lf 15638143177) (lf 7527109347266800336942) (lf 15638143177) (lf 15638143177)) (node (lf 15638257833) (lf 16845766704) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624254603) (lf 3424633) (lf 990895283255083046) (lf 13624254603)) (node (lf 90671650296583557193433100) (lf 1116988373152940060) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 53331750395977) (lf 1135033558256894006) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040714415) (lf 675616914080448524) (lf 16040714415) (lf 16040714415))) (node (node (lf 10134659219) (lf 963857190602063902) (lf 14765654096) (lf 10134659219)) (node (lf 34638307680279) (lf 1035914782559272990) (lf 34638307680279) (lf 34638307680279)) (node (lf 16577650839) (lf 9298194954321929224270) (lf 16577650839) (lf 16577650839)) (node (lf 113643491687329514818043960) (lf 693632412101591054) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 102265185853578) (lf 117656804573238) (lf 102265185853578) (lf 102265185853578)) (node (lf 12617908384) (lf 1026916379263352876) (lf 12617908384) (lf 12617908384)) (node (lf 1585320401054597152) (lf 124809334915092) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326229) (lf 101165002326036) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1155205) (lf 3342673) (lf 120956614328346) (lf 1155205)) (node (lf 88859811120682653817520134) (lf 1144039658604183652) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124497688531386436) (lf 9150548926545760272430) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 811083) (lf 16845865020) (lf 811083) (lf 811083))) (node (node (lf 112159649513604) (lf 3473791) (lf 120958090723376) (lf 112159649513604)) (node (lf 97318524510351) (lf 1008908577555300380) (lf 97318524510351) (lf 97318524510351)) (node (lf 15101206729) (lf 9150512904345811009594) (lf 15101206729) (lf 15101206729)) (node (lf 958547) (lf 90169349013516) (lf 958547) (lf 958547))) (node (node (lf 1237015) (lf 9060139052) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 927828389891850270) (lf 16711622809) (lf 16711622809)) (node (lf 14564384969) (lf 9298194964217533874272) (lf 14564384969) (lf 14564384969)) (node (lf 1711436585663037500) (lf 91268994875406) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10478020867438799912972) (lf 918836587625283642) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 112713432342723) (lf 963872580610506796) (lf 112713432342723) (lf 112713432342723)) (node (lf 811043) (lf 1130506870898262042) (lf 811043) (lf 811043)) (node (lf 3408159) (lf 7969687076654419230742) (lf 3408159) (lf 3408159)))) (node (node (node (lf 335877) (lf 3539291) (lf 103364830920736) (lf 335877)) (node (lf 3825541157) (lf 783713199668314140) (lf 3825541157) (lf 3825541157)) (node (lf 130306960629901) (lf 1026922976333217846) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056363) (lf 15235416144) (lf 2056363) (lf 2056363))) (node (node (lf 7600842263877932630150) (lf 95666571690012) (lf 12348538936) (lf 7600842263877932630150)) (node (lf 1369121227708629008) (lf 1035941170838618140) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14832836805) (lf 9371972912422530613306) (lf 14832836805) (lf 14832836805)) (node (lf 1859795) (lf 990895281510252556) (lf 1859795) (lf 1859795))) (node (node (lf 3825410071) (lf 136348502523948) (lf 3825410071) (lf 3825410071)) (node (lf 1126003273486450842) (lf 7896125284738862252062) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 23220338714) (lf 1022418279878557708) (lf 23220338714) (lf 23220338714)) (node (lf 140204511772910) (lf 990910674807488526) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 10805829787) (lf 1144016568389681157) (lf 10805829787) (lf 10805829787)) (node (lf 118211393167559) (lf 1117005965339246636) (lf 118211393167559) (lf 118211393167559)) (node (lf 1062977070778040516) (lf 124805307678752) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3408175) (lf 7305703369191469744150) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1253521) (lf 3539303) (lf 96768029491236) (lf 1253521)) (node (lf 1400875) (lf 113254932512796) (lf 1400875) (lf 1400875)) (node (lf 114912858300559) (lf 1144027563506122806) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 6789041407241773760524) (lf 1957999) (lf 1957999))) (node (node (lf 11879456911) (lf 126450682527749) (lf 127555966140476) (lf 11879456911)) (node (lf 12685041829) (lf 1117018059967332380) (lf 12685041829) (lf 12685041829)) (node (lf 103367511405016791359471638) (lf 9150593979034708475980) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986798647) (lf 6051198666989325418510) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563942553) (lf 1026916381478387758) (lf 14563942553) (lf 14563942553)) (node (lf 69823216705591) (lf 8412724190796216795166) (lf 69823216705591) (lf 69823216705591)) (node (lf 14430101663) (lf 1022407284896333838) (lf 14430101663) (lf 14430101663)) (node (lf 3178765) (lf 6936696429023057936404) (lf 3178765) (lf 3178765))) (node (node (lf 10625756950164884652056) (lf 1026933973664432206) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 7047028807) (lf 1144039658134208556) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266394278) (lf 15235055652) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359035) (lf 990900779739562006) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p36940 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ad2950c9cf139a4a1a3f6d14b0fd94a7e29d877980d61de4428529ba5361dda94ec40702d6164c29d84a9109e4a6e44c883aa533398432e8045007e11947288d73087a27aa94bc3910d614a5632f8653235a022c02882d2a52728fc520808aa5231b4432986250d620e44396528f8202022a946c18101154a2e17283a090bb1be4263855f10ba21ac40388c106a2067e31e875a833b067c013819ca513392c39c8cdd0e6e352c1bf8c98a50f0bac174808aa50b1a4c16752838c6e1cf22b2c35124fa15921d8c3b10756139a940c2f905ee48028c8c737232149fe177818d22ae157c93ec8091022217a93dc7370e121a543af527986fe48aa8bad17510a9475639a91d4a4ef193c3258647247b48f43af52759142211241ac86b106949ce0c0827724e30434045526f8316463a936c811101149ae447887aa4d30dfc8ed526785de0df41a6526587d617f2931c8b70ffe1d54930c6c70699497e8be88a8a4bb06342b0525b915a21928f2c5bb23c9496637b86810ea5495e1ea85eaa3f721a48fd525585ee139c1e18032a4a707a4050819a8e9319d43a452518ce202cc8b8524f895e1252926c4190115492e2149249898e15723d6c8a50f59491e3e492458ef201aa3fcc8990ff11ff643087fca487131c27e52418cee1aba91fc7710ea548f636b835ca4771a4c35a4887910e19123b4c76911551dc645b88bb0ee21da4454885723bb477491cc6370e8547be213866d23dd48de1458662a46b21a4459921123f548ce1e78460a41f21a48fd88550ea61dc435d920ea46322e442a51fb8ac2157c31d91faa45f020c0438214a45b1a1c3ac522b8df61d5a434c8b711761dc43b488a910ae48aa3b6c76d10d148ae2b0855f0c6e1afc39e52298246055a8f6c66f23d9489e26684cf00650d9639c8364a44b0e1c11d8fd4886f1a2437d83890ea910d621b84350065488e39e92219002487e37b86810ea917be2dd85eea43b170c34b83eb0e1a181290dc26f04d2178290cc5c30b8e092a90bd1310ea5220e3b888830c8948563a28645115222e4441521385ca0e7a908c76d10b9483e454873ca41b19b4905d2070e7a4826454877110aa22dc8b0520788521a1c35d86bf0ea648168b9855ca40722b442b5201886610c40195173a2e6215a8ffc02f033547f68f388bca3f71b143a951f98b8a171c01951f78df21d4a8fac8b1105b223c41651d1a3a2110a8f9c6eb0e7d47c6375873ca3df22ec3b48857116e1dc4454873d0d7e15728f6c74323d722a43b888b70ea547a68328fad03623ba2899c0d905160b3a400d1cd116d1f8e2dd91328ed716ec40088050ed21dac3ef8877110e0aec2f784710c891dbe3b787e2a3cf228443c4885910a19128f2c3d50bdd211e43d888f108d478e3ad91cb056947862b091df8c8a216c4478886a2d345a43ad51dd8aba1afc3a051db85de0d328ecc2bb0c8611d28ebc28705de0d528eac5690e8d474e2ae844123a3215445c882aa39f21548e6c8b911511f8644787e0a3971f8444788bea393038c070802700fe05428e3c2490d3209328e2c33500d61fec3bcc88d0ef1470e1d583ee8be701542f982c3049547063cb91bf914e1f128dec0ef03f546ee031805f012202d28dcc2f106b902ee34980c1017619dc04f828d0cc546de2d586b48a0b141428586e4a36b01040bc808aa36717dc20991a8a0d70874119506980ae0ebc21783eca0cf419c1fd83f920d1419e835840120cd122e24583af07d946c689391b107e60fc424083ab08c146c6206840f08c1449e2459126a35f060420f91aca35301548d451ad80aa09b404551ab84c60cc23f3c25d001a000414a822b0fce0b6a8d4c24d00620fc28d3c51b0a2a1b928d2c0570826022a8d1c5c30e6e1c2437251a1807e02ea3f3c7e70f9b229c3e6519d80aa46728cfc26900aa0874126519d849a006c045519b80aa09ac1275199801e0014000806b07ae1dcc40fc8a5103d465e39b870323211efe1aa81d9100222b43df51958ee222a43a251938ffe201c3b8876d115221742af85610d7e18dc3a251918d3a1d7a8c7c353231b1b342b1518b8e6a19e43a4518986820d0c04551878df60e2c3ad5185883a022a31ac6350e8a22a43b887ff11220d3432086ce8c6b18d431c86cf069a460e44a88a1100546061c2917922bd45fe8a38643088545f645c87fea2f70bbc37d835522f345343aa5177a2aa16528bac8b910c545ce3b488baa2e312642128440a2df12642cd516d9002201c3b4876d117621743a9863b0ac1451e3389146a2d70e0c34482870eb245a68a68350a2cf0bc418951658b82177a8b1c7a511321e3a8b0c68708521d4c362855ca2bf0e148aec18706d20a141a8515b867a0c3a8acc4170e55455e0c68354a2ab44a4431474b8e6a1d2a8a9c5c1079e17928a8c7570eb21aec319873ea29f061c8a4d1490ee222a43a086bb0d821d5c1a7914d9176452e4568800a2931ffc45b834f0d8e1d5a8a3c0b30549451639a8748a28712642ca514183de167289fc85510ae1dc43b488a9117644f639e913b8c661d4a89cc18d050e44e42af474d8cfa1cd42b6874ca2731b341aa48378f16229441b5137884e158289ac689050244ce3aa91318c8a22ec442c8ad110944be373866d0e7d44b61778352a25706341a85129917222da893c3af07e9449621283d508e5) (ReplayFast.packedGroup 6 0x26e2984c93d126e0dec4a1487ba5be19bc9838285069a1ffc40288b9111e22a443d930923e625fa984d1f3134e28dc97fc5bb0d0a1bfc97f53078cde27344b9899113a216e4375823b0d0a1bfc2f69195a32a21d296fc95b127a24dc4a185bb0d0a1bfc11d828725bd4c16375828725fb0e0c97e525ba4b622aa981c20f07414c0614292e6a5ff08ec2f652fd8d12402a97dc16523894bce020804525e54be61789298a5ef1bac97ac6670e7d40662e190188fb7223c3ed52f38a9a13ba978c03f008a12ec23552ef835636ea825c6910d61406630d8705116d3e3e80c8f8f034a412a976cf891d7606ac80952eb8d2212d435a52e98c36498e34686b0a39b131c2af500b8e7e47349314833911e20ca759cea91d6606ac8054ea9834a06c475452e7869a4b768ca87fe8a0f141c37252998082010c94c447188e2186c96e869305ca291c8cb8a590d021bdc03c80770082010c03d807d067a0c544da919d06ce0dcc16589db04fe4b96934837f22f14b8e143837b06994b86461921ea5bb11c430d8a4713121a143038045258e28ec2dc804100860cf418a8311136a0d9c1b982ed0dfe08ec4b189db0bda0a041bd92dca5bf17b496ed2b906994b5e32b86b4a3071f84402507ba3061b3a238c471008637fc2388045258e28ec72785cd1ce53cd634884b50d5d22de34685fe88e3213c2388a5910ab1c0c3f1c68f0ebd11c62388a090d221abc24b84b5145e1f8c36a86ed0e0a291c3408753116e22e44318041008a13ac29285948fc711c450486910d5e125c25a84af0e56150450d852513e628bc21384c70aba215445c88630b2911c6238876b8d260b943584471808a4b1c51d806d003601ec4b18471148e1c1434682490bfd11c6335801708da01b403b80df1312006c03d85e704961dac4da807d003a11b403685e707de1bdc1408687007e010c1c4823b08e2478c14a82971d811dae37b866b13120a043438367136a0e2411d876b24d20dcc4ed44718dee1a1c1c4823b1e6a41ec23887e2a58f1704963487990f2228441852c78c4a177a94cc33d062121ce4478872909f213c0208043008a4a6436e86db09d61ca4188529b8a9a13aa70ac7c90405382634085ea8eef22643bb806a9a73129c51ed29b00d5213e96b8d39253218bc32992c70d6a28f47048e150c0e1b74427872905d6022c0bd86eb0cce16e4188830f044e0d9c2e8873f25b721c445088ae909f398436892d51be603dc3888e69080e05ac2c984a710762264427853aa5b305cc04552d788da28f494c8e09258e385432986b51a721cdc36882eb250e462439785490aae161296ad2af1cae1cba968c84b0f4322943d052cd8aae022a955d26b10b5395e0be92aa9c2b194c333865d00a2015c24a8e150e524b3472b92d0912722b444986ce9caf398472b846f1b254b4636d805300ae1b4429189fb1cd213dc72b52cd80a636e270ac65d00a2194c02b849500a61cdc9668db91c2a0c747164e1580aa3852966c99b241626ea963d2991a724b3436892c70e5e1ab49689188a5a707f4950d2a10f494b467348e1f0db61b4432f865300a6014402a80571b72364c70a82cd1cae148c15684f712f54b3e4268797914e1e5a966c4c1097a15bc73852cb909e2264964c7c704094b1e96384c1096e150439b8584a58f1ca4356862f0aa6022c32980510cbe015416680531c5a387c6dc8d931c2a0c74156896ea583044c0a24e09a53218bc69c86531c121ad419e92c0a37f05d40a747f985ba0cd43f4c7f90fd11e068df8780a58b155c961c4c101154b06368872f1c964b04961808b02fe0e82961c10b07414a9e63292a7194d4b0639b873914b627741bf89b6a57f1bdc37f8ca68fdf22843f748959142225436752bd9132213a95dc7c30f1722943c552b7909e4a8644c87c69c134a6469c86d125421cbc1a18e08a52b1bdc340852307a61d6c8fe85ea9c1318bc368872f1c120b9c94a4e098c361b4439792b70e724a1c8cd89dd1492262c4db83831c114ae69358804a56f1cdc52d92ad86864a1a950d2990d5a186c3178607147a16e469c87370cba194c29292a114b6353495685410aa634dc2c2808b098e03fc173849518aa0f4c3428846a56b0dec65348478dfa13ec42385eaa567229c3c052a1a5321ab430d8607147a16e469c865d0ca61ce49508553250d4ac618e91c4a55f05fc955c10901154aa61bf92a78706306a950c05100ae277452484950d021bdc4db8a0b06fe1d6c45f888f10f6495c2a08a1ca5331b449444e098476382251ec6d1147a4a463129289867a1cb269cc6d10ca618b4357841b0e5528f619e8a3c9483042c0454a3d9a722904368872d0c5e18b471f8a3d0ca61ce44e789cd25424a440454a3d8dba194c1878041251228f4045928725231ad408583a2a5130dac1b68a849a73290436e86d106861cbc0bd830e94831b4419e872f25224a243298a41254e4aa435a9299255634e2956c5a11ce134e6368872f0e5a186c1b3854d1a721a0437b923ea5571b44396862d0c5e1cbc39b865d0ca616442a0858505d6022c8d2805109294aa673885ad0a8239c439b8585095e15ba953c6d1067a4a8e2a9872e94831b4419e872f0aa61cdc94886d1067a1cb4317862d2526290451f872f0ca64a8c94386b5096e4a962a08584a5471cdc5208a3f0ca6155c94992870982)) (q (ReplayFast.packedGroup 6 0x4d762a68732a6b31bf445f935911794d6e17182e101154d669359275110e13ec30385250e6545d62af91750b314d5e336873ca4df19ec93753558e1646429a9d1cf0e81223e24c888ea6a30dd48c5534f8dce4d3633693312697473c39e5349a4be0d429a3c10101c14d16419885aa68719f42b68746a683042c10a53398a121562999c76d0b294cc6263931d884e157290ac28706da485296fc499223d4b1679981cb1e354b060f783a0a53b098c8e2527f88521572937c3cf22c90b7e3ba87eb05bd495e3369222a4ab14a438c523d850e0d52418c83124ea13ea8ebc0ff01c1472e1408870a3930eac1f851b18c121c628bdc42710e145a698492dea29f0be492a5139809e4cca892c38122713aa614293389caf014499848478b76211a704c4bf258922e6213926e915b0df493f40bb807e02ea453c3872395177e2e085de914b03dc94e48a18dfa495a44fc7372479226602b91b0912f0db48a7489186fe45ea447c68322492236222931c88ff16ec23f488b83663aa2444c04b2581221e2dd8e08910309dc72b487580a64722437c37b23ad173e2dc85ce8bd716ec2f5422b807608aa1dcc03d07710eee01e83ba816b00dc05a40b7806e02da0a3c04b028d051602581448293012c0a441438096050a099c0390265031e02480c68197012406540c980920322067c049019d033602480cc847f013411f423d809a08f209bc039026d0ef601e83bc848301341204135807204d2098c03902610f6602783d887b7013c1ed43d7809e0f5a1eec04f07b917b62dd85ec8f6f22b43db486b915a21ba3bec8b90ef9210645c8874907b22e44204015911a005240cc88d10311f4e44687d28f0b22343c24791911a1e42412c88d1079208e44688248ecb22643b248179132205a3e8c8990fa11e9644c87a48f3322643cc48119132208a3f9c8110fe51f7640887dc8f8320443e047bd90221ef2424c86b10911eee43587ba90e3223c443421b9142086a430c8a1113d20764508870901f203c40e4853901e214a41fc80f107d20a64078828902b2184440480d90c22032405c86110151fae43087ea8fab21843ea4763914e1d8a3e7c8a710291ebe45387ae8ec322943b047cb914a1f3a367c8970d9d1df644886ce8c8b222c322477b9112191210dc7cb043501ae3be806a8eeb1dec03547738eea01aa3b3c77300d500563b380148ecb1d9400a47638ec6005242bc3830d12062c14391688d8f0e140c6834f0d9a0d4432186c70c7a1d5445d88ad10ae158a2e8c5b90ba1174e2dc85d28bab16e42ea43af80ae0eba98cc05126314bd62e292f4a37f014c8df48558e6e21523f1c7370fc522de2e188b692b719dc4ad52f18cee4bc2427c735109d1d2639a87488be709ac2f951c780aa471a99fc1052341486e2e0921aa387015c8e151338d3e44ca914c05324514cf634391f6a3731ce48dc512780ae449a245c057091541ae134906aa36709bc8d9533b81364682124c0550491092e02a824a849b0154126425180aa09421f8c05707e10fd602b83f487df015c1f743ed80ae0fb21f9c05707e51d7e39b875e849f01541274233808608ca05fc03f017d08962e38224876717141d940df80a2037a071c05101c518162e1860482a3014c0a8415380a6054a0abc05302ad0556029815481c3014407040db80a2036a06ec05101b902f601f80bc818300fc060414f80a6053a2f0c5c10bc1178e2e085e28c07170c30146018b8618022ffc5c30bfd17f62e185fc87a301141e8435d8e720d721afc73906bd0d8639c836086c71ce41b145e58b8217923a7c7350e9d1d1e39a874688f7014423d52c78ce64b1a90cc05524314ce61b5818d232644aa99bc299052a3afa99ac7370e061d7a3b0c76100294cce07c9332908b228442284c709f54cce1fd8d38a663036c05180a5814a198a997c719265b2274455c8ad11561cf2995d0d1219a1c5c85b53298dca04b499053278cb60a4414786e5264b13442698032a647417c87a859321f14c8632d8659015647e298fd0f10bd2427a98ec47d0b46130a23fc6810bd911ee080847f26310ebe23d83af07dd4c6e369872aa633029406e531780a2015416651cb8d1203148c391cb05754c56312872aa4cb1c1c34885c30c3649923adc6850dee1d6a989c425093211d2697c6f70df234ba8accf57055a42aa2efd1590bbd4c4681481a71da94c3e7cf81a5205d4c3638385410e5d313e3448681189d4c1e26584eaa5f33b9c7d581b120c54bd6208841707654b362aa92cca5c306940d88eae9f0b05d40b9872e9f073e1477e846f1f053f368088fcd039e3cc2910c01f0042066a4adc691095e1ad243dc5510e55202634884b70d6911c6021804108e21ffe1b38745867a0c52238c07d00f601dc03c887b0ed6186c97c919708e20114963929905da256c3a289cd134e28dc51f828506fe49a4404881125c11d1633791970dd6488414287450ffe49a41a9818b11c11ffe37592dc8e8b24343a288a911721ffc0c58352a44301f403d807700f24be48cb89d113c21bdc34091ec92b70114963895b128625544b4893d0dd60dfc9108045258e4bd44aa52f985ca1a4c145919d059521ee2388045258e0104036801b008601ec42792f9067a4a6418a82ed0dae09241b3872d2032181c43d885526124c1c985896d06fe2632985c38306f6) (q (ReplayFast.packedGroup 6 0x2a6c9da88bb0ed21d0c1b392c70c4a544c178833d0e66138c18753b58dd62a6c3738a9f24b22a7430b8673276a4062a8fca932a3e4d0c550551f8dce1bac54f8a9b2a3b0f3c96355038c0e49ba9e7c6e32a064f3c1b1551b917e22f4439939190c2174438d82272721546636b830ca84f49d4a13551789961562a8ac36f1735544e548836b14ed450624b9140a64f1ce499347f3a5fe08ec43f87f30651544630d83f2aa1f042c2d98214aa1b03a40e281faaa17054c093c127024a1b92a84c09901f64682414c013001611bc06483d70f2720a43c95507822604ca235c6470caa1192231c46b0c9a118aa82c45f089a198aa81c2f7051e0d8a3cec7fd0f3954061fc83a70262537c1dc54ff806e03cc3b354fd8bae11441e854fb8c9e198423354f9805a00a40d046a18d4e1a8433154f7836204c2965c115034a04c2033c06900ce018c9658534a9eb1ca420f863129ea1792a68c4190cee5342a7ac72929e719cc31854f18b5a1ad2a77c8290f5553b61d383b88f130ee44078788a9d702142ac54e980fe1562a73c143002208f2a72c41307e5538e36a84e8a9c3191c32a8466a9bf203c3cf54dd82fe1562a6dc123237d53660a09495200d535e19c8398a9ab111c22b8662a9a7097c01d804b02be491226ac4d50dc90d5e094809b06ae0682a68c5d707a1533e3cc878ea99b04a437254cb822604c2a64c2690491531e08a81ab02615316240851d07d9530e04d80bca983029c0cd54bf811e032405b92b30f1952f60989491028952ee385875ea973026407d80dca96f1d54a5ad14d069952ce0e4815d2956046c3c787a502894936022924ca9631bcc29484faa95f489c27554ad8c661d5296dd2db0b9d52ae04a80c8a953101c20090c2a94f1dd440a8612a39310348e454a58df6512216fc26305bd528e3ac91550b35528611d88a6a93f0dbca4ec66f0e85526e2378502a93302cc0df447787a611daa4bc103018152560b88154a92703f407054918f2e1e8aa47c09b0335523607d80c0a9171a243aa4f2b839e3caaa44c2612489521e14591910dae0d92a42c6e70e81520e1af83610dae195c3af54818f0a1e6aa3fc28b06c951f62138442a8f34914a3c547b8dde1d5aa3cc8510a6d51de37c8756a8eb19b43a1547382460542a38c6c50c761572a37c8c111661d643ab863328db1aec39e512b850e44aaa35c6ef2891478e34491e2a8d31a5c38683eb0bf9519e1c5922aa8cb452c8ab5463871a1d5aa30c38d0d121d6293bc37524ee4512a2fc6f1112951760848214a8b70de48a2545987020a1c8ab5457831a0d4aa2ac70310f94c9e17893272371514e1ab86e4a8a345cc2b0544f886a198aa26c0c5084a0aec3b78644a8971b9ca24c73d10021d5aa23c36d03164feaa22d32706c5510e2a39430a88318fc2ae543f813200caa1ec66f0e7950ee1bf836d10bb062c42e54398e0a50a2a1bc373073950d61b99433867a0e72a18c707285150be2658522a85b1a1c8c3542b8e0650a29b6c66d26d950a619e872ea84f05041ea8502a84b44fc8fd54238df6062c1bf9416a84305bc0a7475b8eb6507e8fe92fea83b1c342ff541b85e20d7aa0cc2f70491505e4348756a3971a2c8e5541585220d82a09c28b27915046142836b24cd503e062868b056d500e0c682ef280550360ab9229024a0d7aa05c36d23261d0489688a90c8648c42b05247a48e07eaa04c7770f1d4fde0c5836d27ed501e11d90aaa62703143459312a80b1b9c9ab5403915a157c320938ea80305043809242a7ff10a4062868b08e94ff6177834ea7f7464c1a753f982ea05529fbd19310dd4fd62178586a7e709b412753f18102021410a53ef8d3a0a2c44f53ed847642729f5c4cb09d14fa68e78560a7cf0bc418753e5892e166a9f1c171029d4f863cb8772a7bf1a7c33153dda2aa16629edc4ed02fe105c2ac4897870a225a9ecc2f10dc94f5e1428352947b28f425253d5a42223043ab53c38dde4f0a455c8ab117547c633391f0a7a7028c07153d1851e4f3e1489226a79b02748d053cba78216629e4c37323714f1e30b926ea78b131c37c93c38dce47ae89f855d0c6e18ec8f5873ca78321944318769225244f29dfd1290aba18ec3a953bd818a3d5a9dad21b276a09229ddc5250e314ee6400873ea76f1a642fe53b5843a17829d9c3ab07d94ec69ab8499275f4ccc45953ad838613f29d5c73f24be0d3a33ed2310ab915ae2b5867ca753199c90553a78996139a9d2c1c31ff5034614680d1059d4e8e0a78522a743088c9cfc26f04914e76459873ca737088c12453998772203c03553978cf21d1a9cac83511412106420889aa72741d483784f71f9d18ae3b488428bbf18ac2ef43cb8cf60f2c8b2539186560c329c7d2110d9d4e3605080daa717154439753898ed222729c3c42524294e16091938382e6053a9c0c6e90c121c6a9bfd3730b0d4df6430885890fb153439548358852131c43b887d240620d4424856308f2073c281537b859e0b44144824ca6f313ec93a8858a6ef0a2c1ae5375a6da15829b9c69b26694dc605080e28fd71dd43f582dca6df159c2da536da39e1cfa9b5c66f0e7d4da6133825908fd45d60fa818922e94d9e3b1878ca6cb051c3d08766a6c7159c1e784cb0a7a139a919c4ad085e19ec2b39232a6c319ec919467d8cfa1d1a9afc0a101b9) (ReplayFast.packedGroup 6 0x164c10156398822022ab1bc0952bb158d60d3803701ee57a60ae95e8ac6703f4af7563183a65762b17c1e3042955de0f59576ac5b103c24283ecac5712440f294b8a59f04c49678536ac53114c05e5627a48a1f240fe5593820e564ab12c48902020372b11c0912c0152be0138021003200b4a575621828e587ea7783daac3b458c0a1561b82fe5732b0cc5db0c61585e2f3824cac2b009c8d05613aaca14d2b08c5f70499583e9508202ac1b06acaff560b88260fc2711ce2303f5582608180bcac0f04c4b02d1c103f5580e08191a0ac0303cc21e80b6abff024405b52d382ba070c9698144abfb09ec04555fb82be099cafcc1432bef0cd4ad9c7fd0f5156960ad95b32b4957d604780e7019157ce31286730d6124ce0938150926324cc498808aabe3106c2d98558abdf0064010808aabdb005c00f808a8f3b079ca6d41378f3a04daaf5c07f0106545aaf4c04b0386491aaf3c3ad07a1579644988770bdd578e02783a72731578613d8630a597058c96555df813a027c33155dd8bb60f42aedc2b1018d576623780c8abaf073c15680c6abab073ca5555d3810a0552ad0c0392b41574601c8167080e5682ae7c5690e95573601f81030115572e373873e9e6b19cc79a42bf857e0b14331547383ce51caae4c4f70289568e08a8130854f0964ad1429f853e18e415352b783fa4adc29a55c78b4a0852ae2c7752b871ff4198423f8faa08faae0c03b02c2012c2059488ab7f04c49678534ab7b123498c55bb84be0c6c19855b989220fb2adbc49126bd56d6265854109d556cea4881309ecb03d47b255b1898619dc23455af81460afc06f55ad83fa470409855ab881a12449d95185821a4612acfc2c1049600a406f54b3807a100c9224e89812a031a445c88b1d1206a474652b194ea298c1c18a5ea3f3567c0da81a91aad36d627b8db49c8f02848fc4e0781d252ca6d6ce471aca38847038dad04ce00dc0778169256156a60b28130ab4f056cad2c1130285568e18c83308457004411555a1a48a1e6c098559f9b7a069c6b0559da48a1c5c3fd8336ab3703e40758d8aab3315b41e8559783ca0b4aacac1010132564e22a80bcab2300f401d8df8ab1f03bc07b8d68ab1b007c03780bcab17026406f5571882255c2ac4c14525a34b4429a558781ce4912ac2c78b018d38963c081fc9c471f0c3d081429abf3894711843d1abd560e01380bcab0305740a2557f90321e9a6d7c04f009636baabec6d30dbe170c2e2852309020fbaabdce731cce1c5c71555798c86158aabbc489297155d60c591ccaae7107cab755718b86171428483f091bb237446f808aaadf399c72f85931be155b6227956b882a0f422fcc0410bf155a6035880f0779559e22984e6a35335b40d88d9ea27309341654f658eee558a465c10709851de623791388bf3048404d91f88a3310a42b040078096001c78d405b8ef214d202cc6470c9e0b3a003c04f1eb614740268f3f009e3d6c003851902e605d48d48f4b1ec217dc38b8f64800f001c02c8519027a016c782884d0a431e5c09945198a32013479f804f1eb6364c6c888ca80b7016402d817102ea3ccc7b085f90a75146628c804f1eb61044206808709d6132c26781528a33021c0278f5b1b26364408f85211e960bf428c4521809e3d6c2088089010e020c290556590322142465c153005e049c2fd83f08a43013479f804f1eb6364c6c88521049a00b411185198a32054a290cf61009a3cfc0278f5b00a6364c6c885f70bf655747b281270e2e054c46583e30115146628c85210dc9558e3e38202a353021c04291a8aac309b4126555f823e05bc0a9555d8bee17ec39545f9809a3cfc0278f5b1b2636442c885931eba103c24094c50a3a122c1f9802f006217dc2fc8153010a01fc12484c30cee1ac415e954aa963131ca584ec19d820c8474e555b85ee0a3c1ae55598c0a4e7c2fe55578bca09d48b25555821604341cf55538cee554625e810308cd0efe33b84b9077e1192aa7c0fd2719552e35586a50cc5551635b83970e6554ee8c4808b0c5e1cca9cad53b2a964e5454b95451546237446f9259153a1c341b99326a8631504a18554d8d1a186c357554b953622ec3b4943d14ed55262e1870d2a5d551e275845b09d155169ca8a972a871c2c3f1552f89961b929cad39514be54bc551857b0b062a6454a84c724fe216493a84c710aa49ec54f8a9d07aa52c2aa0c6f9098e47aa9b6d36d266154fe9dc8752aa7b131ca9a552f953654bc26391eb2a772a84a9cc3750e911ae694386b78d72191c35b55378cee12ec35748a18b7622829cad5371527549c5508a9b098e4d34549867709764e5455186f923d54e5634785770d5e2a543f1927b0c0e1bb454e8683272954de0e084f115362a642c385890d3649dc5508855269a2a7c5498677095e29dc357866f0c0e54caa9ac73d239e49fa9cac5bb0aee15ec54a8a5f07aa4e52a99c6f30a524cbaa98d3890e3154be3808a8eaa5b05cc0aa52c98eee4b22420c719108217aaa95c7550c7a0d32a94c6150d1a1abaa93c5692a25549620c83d0aa4349fc9dad21111661d0a54dd52115421bac54d93b515461b9c54f95238e064a42a90d3b51546516c323867915361ba499a8a9eaa270de43a553b5a76a2a8433a9512aa3f109c21f5513a76a516c55053b5aa3e1b9c375866d153e)))) (q (q (ReplayFast.packedGroup 6 0x5d4e3399164a95b52b439e43c5878a0ecaba8c6870ea55d3e304847e910716ec44145ef8d0217ba97ec36b050a19bc97e574d8706522a9a4d3490e8144ae0c691932255567e135959eae9703f406e512b870244aaba4d0f921fe1c5c86b5747ad2e5d16b6e86b4ae871c2c3725267850a499aba0c2ff0dc95cfe021804106255cf6149866282a305bc0a8573b87d61c3434b9558ae731a249dc57378c2a51a2b9ac0d905915cce11d85eeae631a4425786b2ae5f4f548e65711895e5c44b8f5075a0ea401c0e19046ae5b45cc93f572b8d2648dab94c5bb0852220ab93c7370d3a48dab92d0771f6e06c477b456583161592b91c3590cc55c8630a86b2ae3f19dc25796ee96d707042c18b6aae3b12bcb8dc42f08c95bdeb3a96f69d4706dc75157198d2a17f2b8bc04500861792b8ac5bb0d0610a4438545f8b76517a683c6091a0d5c4e36d86df2cd15c46a84849490771e6441d570fabbe02faa4dc6410d960d3241cc7cf107107660a0870129360762b86c1c31c495c2e178947eae131c142fe5707884a21c29c3c66d0d164e1ab82c68b10e15c0e02a80570c091f4e11e87d30f4d5c062dd91ca9c4b024407781a71c495b2637e85bb08520f54b64877aab0701fcac156ff81a6043ab7ec5bb0d0621c2441c68311055bee2b1864306a15be604d81a0adef53340d0480d901a1ea231fc5630c7e2252b7ac6950e1217fab79c85910be2254936864106a95bc61ea883511415bbe2178466addb02cc33882a2add73e8c76f81b120b95ba63388870adcf06dc82e43ad875a10e2b72c4290ac55b8e5c88b4704762cda22ecf97204e06ac769444b8896117433156e1884e158ab6fd5df01795b7608280c0adb7191c32a84608e9f1d3c1b156d99e9e41740e48ff0a3ff00ac8ff56d7abbe4cfa7cecf9d205a06ac76c43e980ae0fa401956d5a3be158ab69c10726755b46054809b08cd5b3e01580dcad9b0bdcb588364ad971a0c1ea88350bdd579638085bb07aa579436783212d9321242814645884e1914438926d10b622e2902d1f7098e4812b63c09b017d1fc614382ef04760c8c15a87e10fe15b16842829d1dd15b0e195871aad830a2c8dc56bfa6e2038c051836282a3047c0a856bdaa5a05540b7830ea0f70bbc0c684c720f64ff2b5dc2272d6d5ae630382d50d6d5ade33386eb0ba1499e39f925f24cd5ad60c491faad67182497f56b1805200b40cd5375884e4dd23eec7dd11694ee69dc8754a58712fc9615613841e0e7aa26c68b289957962dd95e4a9b30704a6c54458e72511294ac5bb2529453e371914eaa23169ca8855ad8806584a967c1632b59059e0b392ceabc70fe4af155f982be57e28e9c42723a54b9637d92e4aacb0ff4ab2569382da5a4ab41c40b2d0558760e7961ca5a7046c96955bb82ba56eab18c0ed2c615936377964cabaf0254aeb482981da20a2a86c1692a19508608f9420a9eb09eca7a47f38dfe1fcab52c2ef2d4959fe021967e9483014c52055a382ca568ab1bc0ed2c6d576607695d8ab930584ae456af83be571aacfc0ff2b3d53de0b194f6a97f039ca5f550f82ee543aa76c3fd29d95ab60b09506a7031bc49c0421b8b7e086ab0cc2752c3153f620e94fc8907104c2414451882a1142af8c17f2be152be09d94aeabbb1064aee561184de58421dfc431077d56de0f495b691431a0c45055298ce654a2a62c40f29895aae1388232a6d31bdc9b4447f8dee11fa444c15b1111221e37b8886ab0b03ac16e87e5ab0a1f92548d395152156be07f95ae800f0124003558b81f6562a9d9c40d27650ebe20783ae909f192c42751c3881a470a835c04320d55aa634f80d905a55a9e8bc9268ad4b0a141bf834cad4716ec898921eace70bd4b3955bf82ce56fa1e5c62707955a860c58560ad3f1584b4ed1730ea95a6e3198639296d5a6622a86b4a51b09dc946556582c20e9c27b83bb2aca14dab4bc10701815a56207848107e5586620c961889bb137437256938e2e0cd2b48c70d0c055a3e0448087049200b40a9568d809605843bb568ba2ca08cab44c0ff01be56bc05242c7851a0b1c05256878ace162a9afc101091207a49af56858d3e1252b41c2672d0305b43bb567f879641aab3ec03d102e1ddc00483b8acf7041499d483781fe4e32251c83709451e063c091bcacf3041c22a94c2aa23120428495110ab159de0e28e88a30b09e48c256758152029c33144838be2120c1f75629820e58a2b39c2f30065114622885dd07a159c62848586acdf00c411954c9843a5322b36c4892cd7040426156698d2210bcb33c6770cc5547e336951e948305c452047ed85de0ca43f6834cac27584c1dc53d98e724f62b32c2bf2cc703fc72b443f884a10fab30c6d50e5d597e20783eeac3b575408d961ca9d31e2c3d080c91a1f002c0a142d1810653a2164c2d10cae0b225b5cb6916d616046874b698af615cc2bb8b688e9f193c3a7565d91861d62b2dc36b157d596645888730ba916768aa859cacaf03f49af565585ca4a12b29c4f721e55946081933aac9f19dc13c86ad249a1182b26c6e72a7d592e1438890ac93468423156478daa1caaad2c1132b49532e0ad94caac8b14740a84539a48a214429c56438ce61782a66c12b299959060479640a2a719ec8a9564181ce02dab1fc219047958f601e84012489389671280b6ac77) (q (ReplayFast.packedGroup 6 0x5b1c1488362a71f4cc4263938e9d93182411d8ec8afab19dca3f86e125025caa9efc28b27bd5ca6b9488a8afa70614a3f551f8806101ca8f411d823a517abd2c6772f495f4608995a0ae571ce4b9556e783625b9ab66c28f2d995a4e1339692ac630254b1855d781d6575a414c3fb105154360d4950ca95b19cca5657cf8df25e9a2f7c6f70bdd5c7633b971caf9b19d4a2d551b8dd2546ab90c3392e415f2e33b86b0af931854937480385de200c8b657c186fa2ce2bdfc2e507355ef61428c0aaf6f106c26157198e125c62bd2c4bb0d69190642c885f112a49b43208352af0b19dc357964f0d695c8613a8314ae2f19bc933570784e20e8ab51c5c30d1a5b5c3595579a406492227fc04f009613fa33cc6792e2d540e03f84c2a97b126421f544f90ca16529fed25f22d94b8e33c945a8edf1dbc15d516d85de4b8a46cc11329791c86143834c8ba30eac1e8455ba296480cabc432f8f32532a09ad279065e5f2c1bf86f505de22fc45e88bb229645b4545828506aa455c09a95030b721ba43358895098e156c4388687289d04d637a837f2f9604d419788bb2406452c177916d15160a148ab8a730ba2242c48388bd10c249d445f926b27fa454c93782310c0e2364b838aef0a52490c390831d065611fc58386192d452366be588bb22960cbc37a837f24060bbc8b68a8b050a455c53985d124de181c45f926b11b24bfc30a8b06ae0f5f2c45d914b065e132c37a837f05de45b4545828522ae29ccb9092072e0d5c8617786f506fe5f2c19788bb229645b4545828522ae29cc90185d124de181c8a98231079e242c48388bd10c21c6429284eb027a1a4c17283cb0c2a080404545d195aa4cc42e88aef2e0f15fc57156a3873a0e6c957910eac971a4424a558981b207b2a81d16d1601513e57197c114e523668b68aa0865f5f3cbdb836d11b2236c46a88d70dce04d49fe837f0dea505cbea818d289229f452e91eb2782513c33384c5065e2a141e5852522a60f3c11884eb027a0c24943808b04160e62a56c68d2e410cbe37a87190e3a1c5c2cc859501ee1024197544f913a226c3b4912929594eee93783cf0c0e4eec2734d978d22513a68fc1612b1107fe27384e9079207fa09ac1351a3e5edc1b697cf1505347e37a837f0dce5f54bdb836d2f9e1bd446b88db14fa159c25d8677247629dcbc2964b117a06344308a5d041e16d4292854b0a9e1c6494397a4912319b4b834135af9604d4be48af8826b5f2c37a8d972f964ff41bf86f505de0a144488d1f117e22ec935914b2f06455c53996132fa22a8409a97d315aa540c97f4135af060a141bf84270ce204d4b518ae32f7a2c1a6cbc37f05de2a2c0c592791176452c6cb4891af964ff41bf82ef050a2244b0992791176452cbc1915714e52246be6828527fa0dfc37a8aa103165e0c1b497bb112238fc62097bf2f355f3637a82ef296e5e14b258369117e22f458085b90dd219ac44a855b2f99347e3398755243e1a1cbe882e51a3d5f5633694489a3f5d749758d1eafa72c1c56a84bb2a515f46bcd97bd189d5f3e1b597b6af9b1a241438870af974ff43a4432f865e0cb492357c986fe1bd4177916d831645b46cb57c7876a1494273572d882e13b22e8c6872f4e5ba42e888beadd35cb4bd3569faeba467a6cbc3550c7a190cb4f45d18d925ba22dfcb912a522e322dec27b0d6d07fe09e808a83230ed4276418f8dd219a42e841358d0e242c4828909120e0dfc17782852dd20d548ab85b90b7616f42df8191031e29cc5808b07002a083cbae95290f921e6c17492c303fe04d409e8d96af8b10a4b5053fd86ce5edc1bc93fd24f15f0e2948594af8315fc57757bf989e5cec1799548a7fb22ec8a593fca6070b9498157bd8c2a3cd2bddd26d1186201c90884c70eaa5ee631d8562a7fb0d9cb5293fd15155eae25d97aaaf6f1bd4bdb53e1a7c204cabdbc6e724d15ecebd996a4af6b062cb7057b3a4da230c93c57b18eda450abbdc6912ef55ebe33a876a8c7f062c31f56a7850e5a9abd6c37f10b94ff61bf93fcaf4f1a1c3aa579b8d125e9a934c2ef06fe5a6c39f92692f355eae33b923aaf5306bc75d57a78d0e30e2bd2c6070d6d5e8e25d86b6af431a34300579f8c3a1c3434683e30bf9584e1729612ac971a24b25579d969a51a45aa579bad364ee2934c8a90c7a45f49345799831241229d5c18727554ff60c593fcaf2f1a3438686150bf95e5640091f0af2704940ab526786d6499abaec68d2eb95e461f48604aedb0e1c2dd976caf1f079ca06578d84ee46d2bc5c33b06724a1c04584bd0d690f961f283b2af1305f410a578780a601440f657858712522ab61c8612d855e0e1b496a4af030a1497248038476200c3f78322aeff181c3b5577d805a0662100c08101a64dea0ffc1ff00c20802af2c6832bc95dee2579240aef321bc95c92feaeef1dacbbac2c904de4deabb9c28129415dc60b98152aebb19ccbae576f883a130abb6c23b289955e6abc8354a88322bc454889524625102b74c285084a5ba2bb5c26f049d5bce1be82ef031a5bcabb4c689239a45cc8fb477b8cd61deabb3c2e512b55d96b3a81a0aec7026cb04523b85ca48eaa5bc3830d120a1ca5b5761acea0662bafc8c128c55d7630a86b0ae0b10a4b82575b8ebe1a6c2c3575985ca0b22babd2a102915d5633786892c99) (ReplayFast.packedGroup 6 0x2fcc6a08af7031647949088675305e1d1a647c8a90e852fce5f98c8f15ed4b7696e8352991f323c5158cd3031619bc1b58285302e44b231ac6c90d7a1b0c3658634b02f49b445a874286a30a1c1a857b98b861704318552bb02e22a2a5ac8b511864542805d00b2a561b04a5a552b8eaa1aec80553ed86d65a928f2caf71456334c5f9836927da201c51591e519a54fb65158cd305de323a9ebc6fb2a5547de1b5866f050a201c459818b23e71cfc3608352a3cb2fcc0c593d6a30719a48f9477b8b720a143bd50578d821cfa6a1c37b22da08ec8c182b4945728ac69ec373283533fea64824904da0c32623c27504652e0e76b81a720ad28b67f981c91ea128ae67f8d4306e649dc6a08bf315ee0dbc5c18a2d1456556c17894132792323c62393d1234634f412893ec99ff2e0c8f288bb240606148fd85611a82109c67f83750e9947969158c8ea3a744a491884c72f7247da68bc68323c92e0ea098c4705e22fccc1a8d410cde60e45c18c8f0712350c3f187090b0634f468b85bb0d0610a48e95839a82660e2c1dc4c7112960e66238387191d60de1729132b06b49dc6a19835188e0e24647583586ea5b02c19c68f113d60c604d8032a7ab4f542b0582f8ac2109c2b68cfea2f31b34362838322f248f2c16c3850ea960ae0218041062160a692f8352a4831a3c9205457831a515cc13c6cd0abd516692f92f6a31b06342149705100a216c8c6945890831bcc1ea8683108160961b6873ea4ab1bcc92a55598d1a5562c11c41307dd60362dc980cb043199c96d91f0ad330dcc0ce409d8cae19dc04e933f2d31607e35786b1021a130ac0ec66108c1606eaef91a09ebf3cc42d48f5eacaf0774b2b4c75826a31d2c0cc8b1115e49ac430974f06324e02420c6091081605e8948436a77f48c49df5815a2e65d42c09ccc1026a31f2c08c13518e5603e8c394631835603633591caaf2b5e5492c580b871a0e245305809969a504c59558078d0e1a24610534b85ca4d2ac02c369176d600e09a8ab4b00304d45a357ff8ed247c2bfed41327295fee5ac9413166d5fde0c591faafd31a24bf452698df22bb21a8c38106a147861b59268a3a74f248e9827f030a4782bf9cc1906fe30aabf8c105298522161408884a4c31d643ab863d24c15c161439704afdf2fa4bc18c86afd710dc64357e987061d62b78d211118250b465147bf82821efab4ec6fd2de151be0b19606a24b48c48be9124a8571aa4331534b896a1ada98ac389280d49ce2cc859502d203dcae251d386e60d7a672c6772e55338e0af95c499c31fec1984cd1ad3a473265ec54d0e5d32c631286b698c31a3c38185de978b10441f84b558cda1b1435d934b26392b0e65e8cb123a633446308b55158606745e281f5031202cc80994971d61331e8f7946f0eae4844362931c8bbf19cc31295f3262a177c35792730e5932f66308b55158606246638ce1197a3394377934319c645d63739424997b331c6708c6116aa2b0c0c48cbd242222ccbf7934319c532f62b08cbd0abd331e6308b55158606249a18ce3198e33948fd921111665fda663c33d23a633446308b5528564c342928cc7098e45d265ec429098e32f29cec86923f6505c3ac92110d7618cc9ce57e78142068a928c54d2855474e92891d2afcb12ec2315251a4a2338c6308b550ace2b0c65881890cda109c2b0921111661d0c1b78bc4abfb1074afe4cbd998e15f465e52518ad2474e6308b55158633660ce979898c318ecbf28cd09853109c90249d38ce202cc8e9463ba4a2331c6148cbd0b0633944e99331084e48145e2885b0fb618cc31e84c70d2218ec33a914515860d9c05996ed2fd6474a614d251198e274c24c93312462218c2ca921111824cf4672852910aa33824e9ccb1268618eebf28cd124a2331cbf885250a52338431d97f319c65f9466897e719ca494466386f913a2274cbf4859b03de3184bfc8cd90dd6199c8f8944911520e248948c29267a1a4c1728201197a0e842599188aff31894956c33d0e6518ee6708ce313a2274c31d88a923e2336496386250d6e1ccc1e692acafe7338cbf28cd10c7622a48f897f319b15fc667197e519a25f9c6729251198e1be4bf485950c7622a48f88cd92fe25fce33984970c4a1abc3488cbd09325474658463bafce33949288cc70df248c489487530c764922bf4c863278244a437386eb0ea6338466c867f0d1257cc1728c28afcf338cbf9885519c21b9c39e88a924625f9c2c18cbcafcf49449258cc6afcb5f942bd8ce4afcb5f942bc8cbcafcb4944663936388521a1c9025251afca4944668858119ca5f9c66c97e919c648349b18cb08a8f1c1c2a39314afeb1bbc3a957e7afce5fa6928952719a15f9e67186670b02339490597e4a4a35f94bf48ce30b023394bf38c610df61d4c45f882d2a2615b46588ac324a22f12bf4d7e72fd232c42c08ce52fea3384bfb88a922521d4c37d8c60afef47c4a8e8cd8afeb160467297e70dde1d4c45d87692fdd5fce3378bc4afd35fa490697e4afe33384bf7c6e7287a2f12bf6c7070a824c52bf5c49705aa1ad2bf4c58119c95f9e2c08ce50d0e5f962bf8cbcafc709ac11082bd0491539e3d287d129cd5f8604780c6afbf05540a78707024d1106213867101661104200947cafbb1e6c09957db885e12bc23057d990b620b4a3e57d7817e))) (q (ReplayFast.packedGroup 6 0x329c1ca83670b82326c37586670b6e329473586ad3096107cab78c930af21cfc63f9705ae0a22c2735d57b09c239aac38c2e530dd32862e18ca10b82326c4c786d30c0e18243968ca4b0df170c2e3986f04a2341c60e586f8ca2196c32482cb30db618c35858558b82263c3709854b0d736940e78d7ab0d32b240c48b5ab0cf01042e385c5014204840195865831a062c53a577f8c925dfac31c5c30b8e6186137824cb0bf1f0c0fd585d8b8261562e39567ad560c32949d2f71a9937de1288e1294ab3814546498f9bee39cc6fb86510c92263c35847f18dfe1a141bd87f0931f09dcab3898f030237dc32886e10b8219242e1833d2e7e1abc175841b250e295494957918ca21ac2ab3cdf7252d341e70998551c91263e3708df7252e196c32486510d620d74357810d05d21d243b586d30e561b7c2e085c330ba13acab3898f097239ccbc8928f1a0e02cc7028d60931f39348da8057131d61766fb86490ca21abc358810d05d21dac72686df0b82170c2e284152ada0f44274977b236a0fbc4c7585b8aea5082c2cd8591bc555b62e085c52ad961666e985e91bdd29365268e72acb3199c375965923e139362e185c72ac1384627b85389bf739342e68dfa949b384c2f48e54944339cc72785cd1bfd263e2e18053137629344c7957d047628847088da709ee3832c2bc2e5059561561558e1c9bef0cf46fb538984f61b4c96a98229bef170c2e0827b264e18c4c2397cd083e104c1fb93890b8e0934328865b0dc2192435a8c47072e55bc1ae8df72b2338146058a8d1c6f0db45e54e05b0aa33ac1b78ac89bef56446ed8e371c6637dc7028e3102d603dc026825500d634e441f846f0952361ca848e2eb0ab0dac1b48b0eb0a70414c28d5ed234155ceab9984ab09f107cc2552efa5de36560d881a71b29613613d9326b09709e4bdc57918b82170cbc88bfe9a0f17042e18d071a0937e66fe8d5b087a37e2c24c6590b8219242e2959908ce0f426d1cda30e7d611e328864907221ad294bc6510c924a5a9c4c5c10b8609ec9c45845aa8e0f42c11c6510c921ad2717cd611c5e10f47195389883218c26d1d389270135e66d18d79039236eac0fc26f04954bbe9778d98afff473c8f255678ca21b7c324974708aa559abd8c5c30b8e0ba4172824aaf2b1b4c3974e0b88a60f426facdf50b9a382a683cd071a155e46604860918092956526860914a95bfe2b383d0ad931bf42f656919bfe387414b8d70a9ef09bc90c544f8b861714c1153c38b82171cb5553b1898e5b229cbd54729194cce00594f69c8f048c7235327883a5ee2947cb0d16061824584524f8c9e195c35851d5ae7e4c9a838c0ef02c606c40fd506d88364a3a6a0cd411175275e83b91210b26447a4e7c5410e5526fe10596fe8c7718b4317808a83471264801944e80db18ec4e186910a4a068c4e5863b13865f344ee8fb5137e015c02a8021003e01b4011805123de400c4328595092e12544e788a924624cc44e3857d0a165e444f192591585273ea0291f113ae273c312847ca007480c3b4931d0d7e4d5a7dac69100ae0144217924e8c7718ec7da81a3139614942a089c720da400c2ca506d893254744df500390ca480c9254fb58c76068c4e5852513ae3ed44ee86e7276226fc937860720061c6444e876911d647944a250038dde1bc44f18fff15853ed603a846d139601bc010801f272e4d0c27089bf0986563447581a109323bc482281ab1f6918ee31d900313b918ee4e786eb00ae0154292907113c618ec83689d70dde4a9445e88610e32181c3049691158541b64e78055203241b4561463b88da068c03a89cf139601c402a85590b1a4064836863aa0e3273c33386eb20e2125c8ea85412a7a271a8eacfff15861bac0d189cb0a4a275c37886090e324ccc4515071939e149480189dd0dd641c44eb91d5115e22a44309129254a278c7ff8ac323631bc48d852a58d0e5fd28ead1f1139d41c64e7900313ba015480c8ac320da1bac0d189cb0a4a4ec44df92410c0e5ffc43b88a10a82271a836d79513c5400e0d1900313c621547ff846d00e601d431893430cea1a3cc0f50038d0e068c4e585252006275c37793430ea626fcbd888c0a0071d4423681a325493ffe34a87092e05068e2d485a10b4e015c02885250346270c2b88577138e278c263984515861a5cb8184950e0a19344eb91d5278627720d1c1a3123215ec2ba89e326c6271a7afc4292409068e2d385a11ffe16a402b8021003e014429281c120063d7c0e181a31e45400e0e4906d08de41c27ffc05700a2014c7ff900308de3c62c22c6fd0042007c02880530af215dc48c81a313c63f3434098450eaa334445e9275275961160e581c71f8111f6348864d08fa1abac21c61b2e1122163378884b08300bc1f6583f84da0922c1ed2ff1585395e15f8e56b0730bf4aa4563980ae58e21f2c42f07860f9260ccc1907160e2459a4c1998320e345a247bf85de1efa3fcc2630ff160d62149249305f4aac51542b982e651ca159c2b90c7a0aca6a1c6851a855eee1b5828507065b96344900aa71b0dd4ae751e58cde0dbc39f51478502451a6a0d2030a31156e0d88edc86ab036c9c69414833f131cbdd855b06aa22ec0cf4d17898e5b92669d21f23fa11fa5f9c40f07e12bde0a087ec94571bf468b48038dfe200a3a3ca2b19a6) (q (ReplayFast.packedGroup 6 0x137c271989b008a196432484670b52040c0bf85c70b8a364402880990066085436f86e103c20774096479983ca03f436985c3238603848c8986e865f014494340cb9c9e6204065832f0b86393c23691c30da6194432c86df0b8219242e2879915be138c0bb84e51b520f4423381031c2e58bc291988e9c2f36a456f84e509c6192432c85c10b8a0f4423386510d5e083c96a4da98832625a56fc46d0dbe2b7c27485a51b52627c2c54da98186011436986df0dc21b640f181df1c82385c6d480712651390636986df0dc21b640378103265136a632d86e10b8611b48e181df06ca2b7c36f86d303c6148c06180450db2385c994807500e624044758da911ee237447183d506f6390270bcadf308a625a56fc46d15bd382e72e846f1ca52b7e2d484df0cb219242e085c5082e0f442338adf020605fc36986510cb61b843f1989106ca16dc2a097851b3323ac481813511c52b7e2e191c3306261f23ccce4f0f321b7cab684e915be105408585b30b8217141e88e0b1c2e366246cc15b11b1385e039846d0dbe13a42d986511c2e4c141ca97cb2f721504c4853058dc20c3a70bc6510c924c9c1cb86b09bdf19ac1b593049b331b7c06180450da61b8436c932903be07fa56fc5b308da078cc4947999c9e382c061804502ee1e64029811f30f64c823ccce4f08da138c2e191c30dbe1b4c29185ab0fc61612197c5c308da470c02286d30dbe17042e28de308de379420a956d1c160f446ac843b006e039cb2087830f324af419784e31bd20ff456f8da50a4613dcb46816115d6094c29b860d0e225ee46f74adf8186014c08f932103ce5082197c6d30ca21b7c6cc84e92996169c6d2850d311d032ec408e4f01962b7c6f18e170b82171420683d10b86472428e8da5065e116c6f5432f887619643248d5908ce59042728783065e366270bce171bc52b7e72785c10b8a2b7c20a956d0216382c1e8843b1c2e359ca5f81c129ed385e2e085c5082a0f442e184af23852b7e72780450b82170cc4b841915be015c8e191c90ae215fc9f8863127124c3256fc0c30ca219642e0849515ba196432880c3092a170472798970832011436985c311e62b7c31893892546393c20c88f30c0e5734c2498a295bf030c328865b04f209bc70b8e0d059a0ab454a40cbb102393c56f80cb1cbe5a042e085c5082a0f4421d94bf0382042cab685ab03fd61ee08585ab30f55f460ad97d0ad03382c6b854f7897607fe0ff82148eff0ff4b4040cb8b8217146f284152ada382c1e88d59087600dc04780e7016e52fc3c1877f03821e2c06582a9311a53dc6e982ad0d5a3752c46c799102201246f783ff311a37a42718d9929963694c538dd902ca099c3bb58a79c9a37bc1ff83d330b20f74278952cb11b0ffc02486df0a4a5a0c2748dd90612373c130968d2842369256fc3d33102030c3288659092e1254c468e4f1bd60f4c2e085c515ba2b7c30384192b32628ec108ae295bf170c56f86510c926164bd886b2b11b393cc4698a2b14b15cc2c08214b147393cc40865907a619440618497092a1b4cc5198a503be16943af858ab14b170432886590c92171423383d108321abac51c65907a619440618497092a393c47980450c924c84c5198a508ce626ac52ce4f07a6196432880c3092e125447980452642628c36986df0dc21b64994817114fe17042e381e3313216949f8810904665a42c51c3d30da61b7c271811f0a462b642728e6309ee36cac50c36b0e7d626e36f85c10b8a0f4420b84e8b12714342c358819c9e6204c49989b1bd617042e2845b07a2020c060589b9ab24bbc2728deab1276204c498e4f018639bcc4d98a10cb255b432884950da61694c4758a18cb255b4328989b092a137c36986df0b82171429181e30b4a48bc1e89687313f1b4cc4ec6510ebd626e02286df0dc2170c02b91c92642139428e812cb1331694b1758978ca21924357589584be016a0ffc0450dbe17042e28087010a01c403f817f03fe0f42c49ce4f311b040cc468e6eb1231b4c328988f8ebe161296ac103008a19443248419308a4b540bb91b70429623622d80c0b1171944324984b0d69622618d95fa9c1717042e284151c1560863759820b063014c0919830b10f169c0ef98858216620e0bf8214b10337c40ef819d06e6196c370835cb0fb077c36986df0b821714c3e83d13102148c27485a50b0d620632c864909be16a40bf846730ff040c10a52d582121b4c13c984b25aa01c410a8397197961f636f8083010e105cb5784e8b08b1b7c2e085c508326112c3dc1db042961e636986df00a6015c2915877864225baa1fc051287d61d61c99794ab0b0abcac2587382f661c620d8558b0df1b4c36f858b0b0a07ac291586d820e61ae22a80c0b0cf0144c334bf38b8617145f9586381fa0852c18c5c70b8a00fcc18521984d60b0490c58578b82171c623532784f61ca4993585581324cfa11ec259063a08f2bbfc2d32f620b3aa2dc6510c925ec4c364e6b84de4c9a6fbd86b038607146bb4da98ca2196c4c7c05100aa0b4a2dbc98f1c5616dc72483190b86171c6fb977f1ce6194432d986330ad32861908da88b6f16dc324945a8b6f61bc4dc89bb131e1b84c2a93c305d60c4465083730b6e319a650c6d30e5a1cbc0bd863a8b6f3924c388c1d07022d24650986f30aa4f0c4c786e10622) (ReplayFast.packedGroup 6 0xb943a292a513fe1d144d3813528ce27348998924921b243430386770ed527de6c2920a921b1d149a1804322a600fc022971d121a28e452793a9140d243601f80452e3a4d0c0219153121a36144fb920b13f927de0219153268600fc022971d121a361437386ef141a1c6429289f6941b1b9c99649f78086454c6c286e70082011439e88af115221848949255254a25a698389f8921b1bbc0208045145e28ec50486e9254a22f4430871924aa14949838a1a917301e4020804500fa398a3a2cdf50e8a294c7278a3f0dd225a401f8045117227dcb8e8a0d08523a3452c890d287a22a491885612f8a0614b8589e09d1b01e4020804500fa549c2b68e6389de545c27648b99bea22e4be68a58917337d47278a3f12d219ac3a28a530dd2504c4f0836b31420a14454923122fa22e44864e4f8086011450fc6730bc91d166fa89b90e8a27dc6fa804322a628fc02280412b6a287c38084c7268629643758667121a4a64a0982ed13c25104c124745808a0104727843b0086398c276856f06f21d12731c6e32531393e6fa8045008256d450f84c725e64a6c2b385690dc624344fb8a591c9e4844459973f06ce51d2727cdf52f6a5b84be989e09beb37d472786d50fc5393e8cb80790082011403e84eb2a861562723c4c72a4137d6020804523221b546fa85a109d5388e92e864328ad386633693749bf71b8c2764df5808201146f1c6d509d9375637184ea9b3b40347958fca9b23157c2b084c7084e279a6c6c18b1d61362e7468f7f034e3dd26c2c6670cde25526c1c6e72a65360633793009aff0104022853d09dd35ee02a80510cc2195416945d1881a17426bbc0370092561a6b5c4090fd5359e076963c9acb070c0ae8e229aa34a840fd4ca189ae1b92413d80316150cbe8f88ac0847f49ec5614061847e0184a84969708aa0cbc030823f2d2e115407291a1003e35ac01f80cb076a1b7c273841b02fe4a1a398c31d2bf50cbe70d80eb1b1908fe6b5806101ca0cbcb0a86e10b82171c11f87312d560e54186432f9ad60184197823f072e1cc6acd8d8301da3862197c06101ca585211fc03f0b8e1714a1f40619ae23594197806101e2039c6c18d511baa039403281771add019606583b50dbe13aa030cd510e620184bd883971b4a374c1908dde80c31cc46b880e71aa2018490c83971af501863988d670d5a0cbc6ae8bf31aa201840328063019632841cb8de91ba661646f183a709ee0f6cb108827002208fa650c7311aa20e5c6d247319ace0cbc65097b10da61ab43988d5d17e64f0cabd85c10b86325c64e8c871bea36a2650d7b1194236dc18e8e1299435ec46504d5d8da61b7c6ae85229acf359c6b8432f9ae203cc72f8d651ae203c407380e51ad60cbc6c1817f1adf079410a432f9ad635c4073832f1bf63642197c3971ade1ab4bd88d77065e363c6c485e91b0135de370982a9adf1ab420d86e12f620e5c6b7982b065f05fc20d832e9adf032c2e085c31aee363c6c08d85063a26b464a89ab0b9a4abc1388d7e9ad735446f84d659ae235446b28d670b6616b46f54d6781e6397a6b2cd7101e61b4c36f8d650a4615c496a8e5e9acb35c46a88d651ace35bc6b58da50b6236ca6b7cde90b62398a6b5c59101e2039c6a8806100ca032c6b58d7b1baa378c3569219074e13dcc2c83db103e212c29a4d6b8b6239ba6b3cd7101e635446f285a51cb535966b880e701e6170c2e28bf307ea12446c54d5d881e55f26adc177042935560bb95c69aa3019407280cb01de03a46ce8e4f2b1e354435692191ade35746fd8d67074e17a46b28d5526be355c08d81c31ab635ac1ed94ef2b0135ae6fd8d6701960ed432c84f71ad612242d3841b09c256c26adce4f01de35946aa80652b1e03a46a88d9d243235743568d6f1bf6359c2f4935f1aae070c6ad80cb074e014407286e11aa6391c27b8d6b08364a349e183109c8f587c4444d6581de393c6ce958f0d5a35bc0748d51243235746fd8d670bd2356c0288e471ac9356e06585c10b86010c51b85cd1ab535960778e4f1aae36749e18e4f01de36740748d51243235746ad80cb2b1e1ab46b785cd1bf6359c2f485c10b8635940e381eb1711393e0748e4f1b2137ee24292d49beb032c1da8dfb0bd237d20cfc6fb05de067a96ac5c30b8a597a727d8551b39389e1d383d68fa71f4c0a14d9d81ea3872065ce4f0196137c7374d9ba5661e5c96a4d6981de4b2ca408e5c914b0fec92241ff87fe4912065c0cb1c9e17042e28e6f2ada389c20c83d109ca10ec22d933304f207fc6b488a51b3a06c46b541ff9c9e39bcab68e270832170406581ef2ade1714acc81ff0c0e366a999ce4f1cde55b4c114d9b95e6608457c4d699ad206c46cd5327a2c6569a982c1c127054b5699980b6a36b1dcc9598e5c9ccb0704a964e5d834e57fa720c1a5022a5682713ce4f1cde55b4c4b4e2184f649326cfcdc7034a367a452d7b90e22229270bc1c3025936c60b5815d1b61383627b805a9c07013c0268e0c9b6b05a47134da99cca36d47294ca19c0632847104adf955604d455e412d8236347a065c0cb025a37c23ccc27b236904b67278adf025a1b4c32886df1b2203f40f28799042a12440b885230ebe162256fc5a51cdd07fe2e085c508325bfa096c4e309be626c56f812d0b6636340f281fe95bf19643249550825b))))) (q (q (q (ReplayFast.packedGroup 6 0x19e600b87450cf20d9c1418d85126e4c24451c2872dc919e60208043062a24f419e867891370e0c80547ff9c9e005c3a287ff107b25fc4b9896d0dd601e23ffce4f0cde1d4401f80450d120a043ff971d107a4c2c43ec36b201520f690589c08fff27ac6f789bc8efb010402187fe8e8b0104021837322cd19e6020804312ba04d4141916712850a0e1b9894280f31bec8f040358086011433d85e480331bac9b64017802e010402280192b6a01e401a867914264d0c4f584270cf2005c3a292050d021df451b4079802e011496389a6806b011400b8019006a4b1c51d4035803200d400b8045258e255201ac0190e8a19bc01a93ed06d6605a01ac017008a4b1c01a401d80965f4200cc283003a006203bc61b0e55007600b874500820114ada92f32536159c2b486d523e2286c4f98427240a1a04523861b10f9006614180190e8a011400b80412b6a26748f889b5268626544708427098e481434089ab0cea24f4aa6849713a500660228017008256d43a28019141e47c4517934313d2109c90286810efa289a00cc0790032011400b80412b6a054c00e88bb1182480c3b691f100ee005c9a18045008256d441e88ed266223d241ec045002e0104ada8d91030a00fc0c5883d09d614942cc8845834e069474a483d898a1b8c98e947f137901de0228017008256d450d9203098e492c2af8907141206140c5818913b624b4145913306c203641ca81ec803b01dc34c8017008a0104ada801d00fa610c30d82e50ed60fb435b848500b11df630d97ae89931bac9ab42839152005c3a28041008a0a0c37d84c9253613149df4765a77e22a2264c283115244a4264807780f201dc03d807d233a1d1437d875324b21d943438a028ecb1d1493c946724b224a44e884ff85165aa2264c28300f200640228017008256d40a987050c361324292872a899300fc022807d003a005c02095b50d26610c1f6971d0992005c02280412b6a283c3a288b30eda22a4894923128ce16646c8891f03de0614ac444c9802e1a4cc2183d30e8a1bec42288ae8507005c02280412b6a22a489492310e8a00fc4ce933d13325c749988994806b504c4e6401789fe132400b80350e89005e00b84c9050624943a24017802e1d9414184c90efa181c3a2920d278a4d2c4fc477d8c0e005c3b2877d09fe0a0c50d82e5098e1adc24b89d3120d1d9602080450ec91df63a284c909fe258c00b8283241a252c9e28571129d13fea9380168993005c3a28041008a13242b48a4f09fe28643b2c4cb0a7a13aa27fc6f9098e47ac37589fe899327fc00b84c92a4e293a264c283002e35fc50c83b78dd64d32141c01705060edc4f84283802e0a0c1db8e4f13d50a0e00b8283076f159c97842838dd216e43a286ef0506149429e83b71152549c4a389f30cd61cf21dbc9e70e8a44a441e84c724861d5c3be831f13290a0e020804509de15a44f993c5260e279a00bc90d002e28343a28995026a504c4de409380964d9201ac9b5026a504c4ed401791f619a450686e90e8a1bbc2dc890d002e0074213803501261494141843913fa1a1c952920d117e22f451786930cea21c4430873504fe1c6433186090b86289a141c07900fa23ec50680350126156426585250dd21d1437782830e32226c89483b7144e170c38689a1026a4f644e443b7a4b21d12141c6070c1251a451340938e8a024c4fe8041008a13ac37189a1026a288c4e44093808201142138687240a4c1c5074035884e23ec3348a0d0b721d14154803509fe228c29285290a6214cc45c868709324a9445f88bb118220b4419887124061db48b8843f08e611d4049931d0ac245bc0d380ef076e013cb3b84c90f1e1e343b2877725660a0c8dd48b9808201144b448a3802e243400e84ff08721d1447d8a0d117200fc00c88a31412252c47889c5034202cc6c689c0938b19d4021804500f601f4b9597b91441228e8a19155254913fe45c842711f6283437487450dde01040228a531e5613fc3038a3f11461c6429284eb0e8a132c4e248a38e8a283437780790082011403e889d1136228c90193bf0eda158426284eb0a4a15642cc81c72f9a15fc4964a3fa6624df492a44ff9e561d1447d8a0d11721ba437785b9006a3a3498e93bf10b24844431889b24ea22544609259147e37d429492432962495438e859509fe0c7c1fd860f24e528fe47d85c9147d3a363a28a0d0dde23ec2e484c5098e37d47ba8e8d24b228fa746c8bd10c23a327baca0d11f617243048a3e9e571d1447d8a0d11721bbc2e48757117a22ec4309203263a4cc42628e8d0c0e18246fa8a3e9d1b1ba402080450e32398e29284ea9beb1d14a3489c5938a04d44ce4a5385e2288e1458019002e288c1b24a3f80f601f431897af148d288ec1b819a91731cec486856f1171283647d87452f9a293c8f888a9246244a48fd8185135e49e4b8589d4940f0fac31848fb91f627fe7278a3891f723ec7278a2291f7393c47d49258dde010402286e7280a22bc454886124621c6429284eb098a4c7247dca07121a01ec03e89eb124a18c44aa803f0032005c4ff8a3b0e9223ec1ba80b3139a06846c649ff8e8a1bbc03c80190dce501445788a910c244a438c9255254a149450989ff09961c341f5857f2745281e3038925808a010c2f18a39121a27ac49297af14752496a0288a92252) (ReplayFast.packedGroup 6 0x5c21a4e0d802e48026fac017244d37be00b91ac9b47005c8d74d9b802e4692019c0170065022e00b808a9b231ce40ce4d8d82c238326c2c689144d35fe375925694b308ec52c4d6782be27aa5decbbd17c20db453f4d659dc20a5c8414d43afe60e241c18c62887302a421c41918dbe06440654cd98cce1ba48f898192445334639b974294b328ac8fe97ce94a7093c9f9826f0e65293e00b841b24e1291e96281d5039a3f3a51fc15f02851efe1be87be9477070466c4a398d064ec2452c04f1149269e33789a692e705fc4b94a3781de366a517c11b1ac91dfe027877e90831ba44204a278df233424fbc69113ed288e39c93de943f01246b34a1b8cde628250cc1712c5d26fe0b8989885c70b8c4df4a138d1245e2507c68730592836341969c90070dec401499d822a2672504c3f91c4d280e12a963e89a303a4b3b43e589a20f924ffc0e72fc126d626589b493fb0774aa749f98df24eb24fbc42f2e2127ce27894d893e31074a8849eb807a578a00dc017083e09e4957400f84c63d92002c43d2cfa1e0c05b8005001e006a4f4c12124a5229607b88a493cf10f449e49e186da4d224edc7072a5d2756a95935686a3061c1a849d1921623bca028902939f40240e78f62939b071478c49c9838640224e2c70d2e052706037801f234126f6265854109d126e6323864d092926d602b80530a821c1c29149af82d605a438e49ab88320f3c318488fa6624d1444749a7850a0dac8f949a1aef612bc21786910b8a170c065960b076a1254a84971c933b06b4ad449998a1a4fe24cac173029e055428f81269323475c2499662807f19dc45c90190b86213c974954d007e5f8c834954a931b187c9314989813258224c2c0172311260623d80e101ba130c05186932ccd25fe00b95fc92e748bc2ac496d806e46d24b4c1c30289258e76d8ef90e2e3bca1ebc7911046032400783d692bb05941984955874e0fe41dd494f806e03cc3ba480d880200f407b81690ee50e3e0a1880d071d252e24894b8928f1ce4178954892870f54a5848798bd621e4239493d81de397249bc6090d0a5b22496c2af055a42a2494cf451e7a0aac7aa49158e0e273a483c0170dba4a0491b48fb9f4a06c477048ed805600bc0d048d788060ee23a2c16102be438a38fcb8716820dfc5a846798076522201ac1a7006917860b08144898b201c9369211116a48e42b14471802e022c94682790e590a0e00b810d230a4a34396407d8ce618942f0407b802e014c96c404581da11bc06640438636569a020d1091dce10f4880403f8cee1a3425c861d0d5d00d601b80ef2bd1006e01e843d08024e6200bc6790e8a010400b892913c1005e02082ed30565cfc1c8807b002e006c1248471006a17243a2803f008601f493d8631008a0bbc4b989d505062b0c304823b1d9241f414b908e808b00d423889af00820bb4c15973f24f626ac1958367120e1bac3338da28083241c01a86eb0cce16e433c8017008201144dc896d050e131439f92e7115e0e0448a87e30b021bb4c1d899c898b0114020890706d624f2022c041120e13141b58044898b011402088d7120d01160208035120e4bdc454917d008a22bc43088ed065601ec00b801b04921bac8b686f511f61c6a022c471002e26148b689ae8083010448391f1006901063a2899108e2275437a801712e619e44f088ed065601ec00d8249120e00d437585b90082011445888af24d6218444a96b3098a2b0cb7a86071cc61c7a476c7450cf260ac36b88ed0fc62782476c04300820c541b38907006a23b4496982b0dae005c33c89370fc6263249bd82b0dae1f8c985492da8b20d323bed45922d911c633c801708e221544c645e5a5fe4ae48b644718086010419e831506ce4a641768471050e241c01a86eb0cce215498592e688e301ec00b801b0492241c01a86eb0cce1d1433c8041008627844b989910e060cf439683150c0e0d9c80c8ac3232a4bfa01ac7450086011401a8a1f139900d649b89070086011449680350bca25541b589a722da49b445a877d08e228e23bed5cb120d00d649b89071286255401a893d128e1df44ae894b11af0db446b494ba2da497c897477d927a0bbc02180450bc6181c3a280170efa185c8b44943925a241c1b589371286605c8b649438ce6269a49bc0170086011450f897e925b241c02180450cca17946c2492985de26e2492c7db123f22c43a149078e8a5f3400b898913b626d4483916d100a49ac33c8a591c9e28ec48f87090e06291cb598a4e923f5f3433c87e314b1241ebe689db12c60da44834471af9a11c2486c66108c923ee33c8017131a181c30496f5130123d685d8ed5053a41fa478c2871a8523b600b8287050a24da473c6f3271d228e11d8a2a913719d434786b08acb0e0c1438564907b06ac8144679907a0d9c3a4883d06ce19e40208043062a459c4da833d13b604d4527483daf9a20f444d82810d1219e43a289b525ca276a44dc67911361d244b1489b8cf2258c1b3883d0d120ddc4a1828725ca24f241ec679002e5f344c447ff8706228a33cc0171c9e1d1433c883d126d19e63ff8e4f0e8a19b4344867912aa2734140836b113519e672787450cf21bac97e88ed06de239a476c6eb25fa4bdc4549129086e2642470c6f92a7d1ffe3ff8947007e0114b8e894b1c9e27da45cc68d3085)) (q (ReplayFast.packedGroup 6 0x2e9a421c84312a52ff601e803b006e3af25fdcbfb19ae324c1bd8c4a97f72fec612838918b92fee1c1837f18252fe65ee8c67071a2cea5f7cc2f164e0e2c6064be786fe5f025eec38306f60e045a44bd187aa2f6a5e1c17503d92ec6af695ef03412e7eae6801f2c052e6631b8560963b0a143388644950b216c998495787fa1faa4a9cbb906f62e92421c38306fe2e622ead14b2406062cb50855f0c8617523efd2ff150d1d3e25d936e86ef0bc41bb874e8f83081c105863a8ab7156c7d0467d870a06349ce41d785e608ca070cbb103ae2f0c0708bff06fe19f40708bff1ad62a1233eca851b2e2ff20ebc1d717fa2ec433e80e117fe1beca0b838928262e7a0ebc1d7176116ce3738555a27e19f48fd450384260844281863b0aaa16cc35c45eb86ce50ca281c21304223dd431d84bf2a890dd626084bf130a1ccc35683a083af1d241ba8bc3150a03845ff837f1ad503860eb870b01c246445cf41d783ae2f9a193d005292a41ca0ebc32717de15ec2bb81d6864f2ec40708b9f232e2fec294832717ba160c58e94011086480c998976717a111e6303977a864f03845cf919717f614a48c8870917f2131c341888f07aa2f442398847092e0ace303924081c32ec407085810b062f9c5ee8ec703b308ecc1a40e197622c741c380e117ba15dc2be8b1d17622f9c0a085eb20ca52547fd40e1963a49ec5fc8bb104760e1c154846d018a42ac0708f5681c708ec342838703b1038607180e10052020412441d9850e0bbc15d94650fbd075e2788587163a2f742818b9f018a1a2c263842912a6255c2c88eed10b6216442f87e110661fbc93a87c127fe11e41fd83d307aa2fe438486950c0a08d45d8838702821c04a0081d90566075c193816d031203e413192c89ddb492c5ee450397ba2c749258bb110b249d48cb8bfb0de6131c0a0850307aa3b1e93d8bf89b2f062c1b6914906fe2ec26b5c18b26862f442138561242224ea64fc59b24b61d0a3dfc18d0f7d31f637284e7076a032a2f5cbef03ea2a12279c6f323ce2184a2f85eb09e61c62630c23306725c1a52cc2f9032a0d7a52bc6852e652076374881d2721292e7c081b51d1d291690d8248940341ac500919e948709d413d831085cf12dc17380d5146b26e435a4a158cda4ed49984a018c2a5d4a4f6d72d09d11f9e24085848fcb150429e874685b70a54075825d055e0b6c3f387e493c319d434786ae93bf4e6c18649db822656a24ecc03701e249124d9c0fd2b6d269e0b083fd09ee14d24b8c2f91b2d1f4e560836b16011e26b00843d0f111d6649d87570eb24844a38400d84ca35aa005c25729ce1e3c063800b001a1f4a4b3c1e302a125860e5831b029125661cd894184e20c32242c40f090a59aa43dc7050c4221ea49dd7cd12750d3e366834e92772304a3d893b11661d5c3ac922b0d7618cc39e8ca292772304459894112b2258491687570eb21aec319873d12752586460947692b323049154941918248ac4608759118222cc319894128da1d5a4a0c8c1243e327a49dcc8924ca31f249ac18b13c1249e8b195f48beb17d48cf49258416081c04548ff8ce21f6c41680b322fd235621883b2918f00c46fa83b290574c7c87d429f86e60a7a1a5c18506c90a7e14f837906ce0d2c4ec896110aa295c340978113650d2e41588d51282231c01d803d2cb2254c1a58c6112cd0d2e1a5868125ca24ea1a5c037007218e41438743126a22a4459919722521eec4b3921f069606f2415c82b0c7a0a141408971232e277c37b91ec905719bc01b803b12491f667768ec70bd23bd23ebc6250d5d083604d819884130824106808a8ba722848fe933c8aaf1894bd183cb1c9e155c2e947b98c4a3cd23a6c38914b119f60c28d3c88871ca41d142a586da0d4214fc8ff053e291415284432a722b0a221c36912b10a9601b8039054a18e431b84431586062c0de87b5246245f48c745d58d9a0d4a221c2a512b20a7c522866b26a228d2152c2a50d7e00dc01e85d513da109c221867d1055175614f934314890a9614f8a45006e00ec01e8039054a06f43dc8873105a1754a3e8a3513da1d342b683cf22a60c2c7d742a5830a062c69e8ac2853f00dc01c829f1402256433788ff06de0a9439f88b30f7654f490581bd142a292c0c48581124d0a964ac88ff06de19bc01b803b0fb22b0c14282a50fae1f6c8be88b10316269a3ecc6e71486256447f836f0cde0a7c500803d01961ce417889db1c8e28522e9c3430e650a7e01b803d22d20a7c4f6866d22a90a7e4ac866f22d200dc01d803d2ef6256c30382d5053e1f643ed881d1162174c39f8a350dce5474521516f806e00f4336947ca2d323fc1b78958924b24941525155884e1d0c8fa8442a29f07440af831b147e56cc8d55143823607440c9506d824207a40cc4831849e0944044803107dd11ce37e83d50d0610a4263883108e5005e00b906c8c77005c31d512f802e58e2630c01718c1177e00b85de8d73005c35c5101802e5f526cbc0171b2d438e00b978a87d3005c1f4507d802e4b0a520c017148141a600b9672a017005c9464f7f802e46127bac0172a753d9600b93d09e8b005c9e74f3d802e5112795c01726493c6600b935a9d93005c9944e8d802e4c82731c0172599397600b92ae9103005c4404e09802e3822727c017250d389e00b914e886b) (q (ReplayFast.packedGroup 6 0xc6cafc519d8e6e16223c4c401074e1e228b8c6490cb2119285ac46f2c6e1e4e3c98a08816f03cc3b387770f161e0cafa8499016d426618186e4a11f423c85a826504ae426285ad08f2116096c85a508f84b2099c131908e9fab426c12b90b6818f07ec95d80c69f67537c4aa4f3b82425d92789d6dd234219ecaef4827904e2b1a784d12f083e4eda3e6c26b049108ae12f831b2b761fd43fb87a10f9a08ac0a14eb382b60c6c0218e8bab660cc26ced4150065362e2949400911722dc0da888a9acb1c342914a45a8a25fd247ac0b328f923ae0d681af1d1522de7598d8a90e33ef480681c91e3d20f641e81d3038e0744784483d9b3a07140e18f1280170ab400547ef855e0c840054761a23e3bdc21e91168bff3d1c23790c88bdf3a1c2378eee8b9f3c142378fb287d3097c131907e800b100400243a991ea4cdc6b2432f9f3e3c147bd8f711f26057c8b84329907a3b52191c2791b35025e178809705db5f34563421b867a32f204bc09705e202ec55283e9159248ac45d87690df6086c19742bb878600ca10dc67314f619bc3b5862528962b1204bc2f1154a0fa45648a910b9e2b0404b86070c2a047692b8ac2812f0bc42e78ac105e60fa456480bb154a48ac45f8a910ce6291434488bd0fde49ac3f086fb11ca23a436b82ed116e590c5618a7b044e16ec11d92ff0bde19bc140821b226a0ca419182b505760ffc1d4936902be0b6404b94a70ece1d84373811c8bc70bf41ce45cf85e202ec55283e91592167e37d86670dd65122280c1411fa90fa69468a9105e22a9405d82f307d21a545618251280d0fa636b875e87cf19bc14084290d160f9c438885b116249fc35f943c87cf1b2435e9534878308ec79d40bb85e202ec55288eb25021b5c3f18ac907122a4417283c1158a0cf439687c107410f0605d82f10dae4a043f18ac914f65f3456393c5157a19bc90583258afe2aea06bc801287902ee36b87e325020bb41f3837b06fe2a8c94c83c106ce0c0417f8379151a2c3c142866f0176167c58686f50dce1cfc96e88b1115e061443987ef24ea218419280d707d2181c8ce43e9921e0bcc17a8033161a1bd437186d70bc6173c27585250e3a1c6418d928f276e0f4c1f4850115e1173e58183b507564abc2e745e3878e178a192cb0d0dea467430383252c864a3a192c60703da04fc37a86d705da1a642ff93b7046a0f4c8f0832515e21c5c280519d961e1b9c37187190a4a13a427583b50ade173c8a98b028b3f02ec1f3837f07820bec1bd8aa3121e1b5c1d0872d0e5e107c2a98f1881770f9c1bf83c1151a0bec48792810dae081c10580bb0c761cb221fc56f21f90f0690983e706fe0dec55182e5151a02ec1d6c33d073502ee1f3837f161a5f3458786e725322bec1bd8aa30d260b94940820b040e07bc17886e10dba381433780bb0e7e22c44598873105a1db495b919d075a0f046068ae5093210fc1da859e875b0bc48ce81ef15f6243c94082f305ea198421a82cf15ca035c24c83ad0b3d0f06178919d161e2c343738afb0d26243c94082f305ea1b8436e8663051a00cc95c83b5078e0f04a5e8b0301162b942e79735048a4a3a95cc90f05e60bd437086930dba198c146803305e2467457d92810dc60ecc2cf849709321acc57296112e69167e2cf85250ade48b295bc693121e0bcc17a86e10dba383433b8663051a00cc1e193e508c9484e1f3837f06f6484c55152afa76e4a3a94dc8c700654a661f3837f25020dec551930305f6584a1f3d7cd156a2adc94083e7154e19b49058aa90afe29e4555836b14290f9e55b8383151e5f3455a869311c64a0417982f50dc21b7470686770cc629e4146836b0cde00cc3a188a92252482c92c8aa9156212bc06c83e72d094a06940929925360e14950c37d156d4a6e53a837f14c14a669409287251b1b5c8c85287a50e0e041be8a8ea50f297c1bd8a60a5030bc436b8a63154a0e1c1c58a9123222b2293ec4c726f2492a82bc36b050a19bc82b834c9c131c04263940286eb0dd425f84c11c12261417483a0a4e705f4085897e920f1b84483487d850a21f2938d17d22520bbc1bf93d6a4c719bcbdd525b850a0dac9725257a83e10da91cc4cb0a7e13aa91bc121291d005e0288016825b101c096522d8dc6139a913c6530cba1252911c6590ca21252900c46f2c621e4c1ec51f58bb659bcaee51f381fa0794adc84912d9d1e6602b84130f3147ae2299696a3c314740f651bb82d64ada8dac5db20d546bea64826f13bd3ee60a08fb8a3031be48c04ec78d3e3b1a8d6d27d239945e67bb900d03623aaa831d0631f56069481f4843908645e28d5c22304994696b63810ea33b2a9c56b837f1571465609f8fcd03860724791518fb0ca2d6a8c4d66109d5461637d86f70df232128bfc593208945e64a98bca9f0306ac0d38f80a2e7081c0c15171863a58728b4d37f0b11458e0d5801ca2ab416c535818b16a1416e0c68189157d3ebe291857f289d3dd6217869709293bd614392e49ddb0154137808a9d8f03649bd400f82d2003a75ec18b2069292e8b997a68ab7156c75a905b036e3e022adc55b0366292a6cbc58503ca26e26b5c2ef050a455a5ffc38915211c7e38f838517fd312e14e85cd01c10b4e12682d2981b036402c4b1d86d22c725ffcc9306fa335a4c7c64f0c8e263a4a9cb9b0712) (ReplayFast.packedGroup 6 0x3ec677581b11f61381e08d8d51028925a608d89689b2737346f98db91c0e364aa44d4212e495206091948ea8ff444c80481d51ec500160798004a8074fcca0152db8cce4b6a5f3c37b17cd35ae1be8d6aa8fb02a40d042e78d260b9a4b0c15d12c141b6050906c92d305744b4495d84be257251bc1b1146d51de37e96caa8e3056ca834f798ca23de2972c15b25c947d60bb987e886309d48fa43c588620f12141c41b0505438e33b90e290f31a0c43c496d81de25b2006c0f9001951b68288fdb03923cfaa33c38d070a2fba6b6c1a71ad950fea1f819ca8cb2a2453d813514f1516608d9888a8af0ecc83454538a1a07b2493cef71f6e3d8c80489271111512e8608fe3063642daa22c5f7106150fe39c9452a83f22243d087c325d13f6618d83191fb150561568ec2a29f3edc87390cf2012444c8248115229d279e07989e6a6cb1b74370930a9a874d947b14ca59a865054674837b194950566a18c529b33366448746478c8e193c1654e3ba79a0d926e4ce3b03523722a01d4c904a20bcc1865401885e26e423053ff82420bc40d052fbacf63da2781c03925f53a167818e8503563c8a9f2d3cd06c14f7e83b8ef7034e41229ebc33d0745002e822800aa5db03b407c8f4680173f5c00550e181e203cc86548fb91f6417a422d2ed108a43847bd53d1962e0da45a553cf836a06cc74a53bfa0923edc0d58ef6a76f5f342b753b58836118a516ca2d20bd4ec6168933aa75b1744af38494a7533f8c0e590c0a74b03a40778e86a74706c476a539d85ee00ca9cdd67b07414d2693d9348a03708841244fbb9f760c8480d5399834a06cc81a539182b605947f6538f885e5a12856d0ad21a13b26c3984e308c537de37086df1d9135e66fb8d78a7130ea452e537f89be11929bec1ab035a3b829bcd50903d943860d88eb0a15b42442f490c88017432c85690e1200a002c7ae4f939f2642ac84d8eb31fb5002e075815f00154dd6190831d21bd4dbe7fd8fdb06323fb29b4c33d06194d96a5f8ef6a08b3d7482281cf2009273e4e79048a6b741dc87e81a9209111c60828470a6a300ac5e252efa5de404c7e781d120c94ce6aaf81eca5df4bbc82081cb1f854bbe0e393a4a5c301d403885589caf123472b51ab8ab206041d05195838a3d5a7e6d34f14e53dce1319246939341dc4e490489b2b3c4482a49cd9b2a46544e68fcc91d723ac83b492d9f6e41dc0d29048925324b44948f73217d3c467cc81a520513bee77d855b0366072c0e68f10a127424c52e866f14e542969e69504a12729c45358a691b0629ca6efc15f1bbd2436327890ca11b10cc055501185e25f5a75cceb920223b7c0d39032a02306a48085053a33e46ac1884ed39da6414a06ed09301b93e5e8528f029da73b4c0d88f969c1b192432c846088d3192432c846883af075c18742bb9c1a0aec94d4d9daab629646ce41d783ae0c527bcc65b2efd3dce158908c9e2b41a41874c858de61bd43788c849d47556c0194ddf863a002a6d6cdad1bbd3a4e0258f149c170bcc1884d95a32a3f026c7c6e3062123ae9708f79034e3a4a45bce0b1b1d222e44588b711d63a8c7b94d57811253aa6a9d2ef1ab236546a981a51aad4c2e1808ca0a02306d47574eb9a0ba3ae40d79010925b24b449451c1aae2488a89cc26b23553e1e1818ca09ed344e47b48f86a2735bac0da81b31d253da6b738eb89e0f3da478350d98e6e5bda1f9c41107e542560d29094a14b06c47424435886a1252849c029014644e27f2cfe521a60c848495095a5d247049654f7d82ea51ca720c1631c813d9e014977c9d2300e401e80371d213c560278f149e0f3c1c7b3815f1ef9423e129824f211d3fd620893389fd310bc24a4fd79fae43647fa831d21493f5e84a8fe906323f5a84ac31b0642425284bc31b0642425a41ec83d26154d2e327981c9e1b012c78653498d3a4dea7b4c1631ed14d160ae975703f51cc608d87308b9b00ec2e684052ad13c3602680491e194cce02a826b0115291e5238f5720ca07247fd532d83ce148a994c64f05125a2a966c26725994c960e88042a643096c4f54fc7a3221d7c32389909e0303dc7804f0782ca058c0ad8fc69c3b387c70e86e493cf1e6c3c2960c90e340a476a89e7218908f602a808a8433086411e483d907a21c40e681cb1e0d478608d91e09e5b2f9c60e4333863a0cca75bc27104ee0c52741ce831d6e03cc0768e7a9d6f3adc0738f2c9d0703bc07b80e91d054c7e1168310865f173c197530ba0263ccc0e78fce9ed305a40ae8f68a5ab014407d808a9e0303a47ae4efba5aa3c0477d507b8e0241ea984c41f0ab14c068c2875487df10641d585d10c2e0fba96dd2f70dd64b6a97ec05101a6022a09bc263026d41ce82290730386401209bc165026e0cda052c28d014a0b32979c057081a022a978d1ab233e0c4a974c16303f53c560248f14a5cb044c0a34d8d8096363296cc0c90f16617a96ac1c9039a3db20ffc04f03fd39fe07580f11cfd4b36205959ca58b0df47544f0183963c02406c79710194b0e28e8156a577046c8a74011802208f295cc6772fb54ade3b582e500b100260b192cb1c821e6c004881907714abe0b181a52596070cb0252998ab213c446c451188221444946c1750ab14a0601e9398a45713dc50b5213872e0c34b5580292c05256619c8958a3c3)))) (q (q (ReplayFast.packedGroup 6 0x5b641ca81e503c6082c3bc80412212365e39186b6808305fc6cb94dd1fea4c249da84950bfa19840204d9782fe365c8a7d38b1dda1cb23bcc3950cae123c34b94e100821b5c88483650ef101068a7874729ba105c6fd836517f60104af7514f9b2e093c137872c9b2f24a49df8a988c475b640f281030b0a453c27193db1b2e188c382949728024d44b2453dbadb6525a884c6d527b51de61ca872317f6423c14f8ff91eaa3eac8829109217e056c3bc4d9783ca16148e0810302fe53747fa84171b2e489ca0096de8c47040c0bf9497085e1254897872d0c462f148e4802b2c91453e0ef81e3072a453ab6cc39510aa5b2eac794dcad530f5493e52f184da4bc2b2dc1c5297d4e96c1f839ca69709641319090a2e34e940738f329e43032c1da917098fb1b8436f8c7c9e2f3c8478b8ff7039e3d4a78bc1d103a63c5a8bfd17f2025418613a81d6a01f18a4313808a9e5f087cb5542bb8576418415d900f03a63cba7dfc091012a3a1a790cf21207a07547df52d988f61aac35296649e3b02540e995849d4f3c7407580e71d4d3c7678e80f11cf1443632686550d6543de20c8eec9d0303c40758e8097f30e1c5fc505d85ca20da392c7250dc93ae632786570d651f1e8098f3303a641921e1c6a507851d2e18d8a3e85770aec81e81c51ea50aee0e381cd1e4103363a580cc8407062c81940cd8576033469e82032a123ae457d8abf0b1216140f580d92cb64432101ca2f20ba43dc0b590331e9e071407482030f861e2ca55846d0b090336b658185057616240e081e70f8e556c2c2846d269643dc82e8ff11e9e43a496c816b01d20c8418d8203213e43543e1826d0f16092415480cca6974d2ca0996a906de2f945fb960d975e597c5ce534b95f62b9c55694132cbe2a62878caf915f6269e9e28ae68f8f079c0e08a2f21ee41747f88f4f21d205ac07482030f861f1c3c592bd134e43c45fd82a9019a583423696c72cf65b4c9d9934b2db60b3a517ca2f2d9f5b3c1b7836d17815b3e5fa836919a95b2e0f48588ad5334a46a2969d99223124b2fc3891b094b6687b905d02d641747f88f4f2db203a496c8202a21b07042448491221240fc8868ff9220a13dc096565b87062a620cfcd2919aa32440c5819eabdf32b4681813518d528be57c965b15051c7e38f8cd716a20e2c62e4107820e28ba15dc9d7073e0aec086839d04ee557c03d841509dd389e05d830e9a8704d454742bb857616240f685850912275a517d697279a5352493d121201213dc88d47e781ee28ba1e1c6ab2bdd0aee15d81e70b110aee4eb8927057616142c481c10242494c3f3846d073a55541cf978d07ee59ccb4e42bb8242026cb6385890342556cb548e2705760f0c1ae87e72695249e2c48585038207a423689270876597c7b48d42acbf5b4c4eb492793ae597c2c2846d0b1207a40e087e72242402488d84f7124d597eb2f89d6ad53556c52c8032ad431744a5691c8ad3b41dc8908f632012446c0b580e903f613dc1eb87c8ad0b1b542735681870648f2b3ec157030559de1c58385154959ce87e9077036a3bdab37d07703663edab2ed2872cb92b7e56f8aecacbb2a44c05965cacd729ec1bf8a78acc70dac54052d9a9d21f0a796c0e925b12fbe7968beea59b05b4966565f820e530ab2eca75070e2adab2ac28b2ca9596652a95b92c3e025ab1fd46b15894ac69588385071a2a42b1cd4290dae456ab18c415081e0ecaa95c66f2a5558be12382ccac4309b480d561f86d65192b06cedf13fe3d3a684d8111a1156e656395b9161551ae373946aabc7578c5c956098df21bec64055ffa2961da482b55fd8cda5932afcc4bd0972022aa81c0872a0557be08396deabdb481caa05545aa8a3352af4ca6d14e21824537531f86724c7aaf3c64d0caa1ad2af1d80116b14ad662a92b519d5561e34884af2b0e256aae6cbf719ae351464982850cde062c37382ef25b9043e25e810ea63f0bcc98f51e38ade137cb8e4f978dde478a798cf971e61572ea6a86b4ab8f3eac81f81ab1dcd56e6c018b0eaa8b55146a255b78e1a5562adacafb2b672ab409a8abea82b505415582af1cf95056a0a8e80ab631944324988b0d5d26060808980ab531744a5691c2ab3b1a4cbbb559b883e106c35955998d1a187c2fe558f883e106c35b53b5882e4ed2729c0cb080a0fe47295545826a3242651cc0719ce5a946514d798cee55126a9c021003e0144029819b1aa635e4469519987f211bc8cc5589a03223c45145587acca1252abec3851d5155b6936965c88d711ac3574fe98d223fa2ab4d2651585554622286b4aa9f19dcb98554588d61ad2a9dd2f70cce5c12904d20724121d02071c0c501c554d633782812e5154ce494897c9b033604973952b8cce0382a73d4e71f3d545e34c96f6a6334c6415f44338ade4f7a06fc43301bd0b1616291d6aa230c6c7cf45ef8a7e150caf645cf8b9e06c42f74be797ce0e245f75159a2b20aac1578f3e9d6742dc7f18f991d664302900c3fb24013e9e7d68ee903564102194c3291f313b8e81d8ee303563e9a7e1d5111f8607440e98f1a9f873c940ea8fc2aa233d5c7fd81cf2081541e5728ae1157604d455454f7874e0fe41ed54eb87f6491aa73c1b11db54e8e9d18f98a9b322241eb87a6a333001c3bb91990ece1e3c40f80c914123d62a53c7c520e1) (q (ReplayFast.packedGroup 6 0x34eca8e94751a0513fe5e084ff008225f45e1c2e50d260cf439983a103ca5dd25e0c041287225f67c087468ceb04bc0de44ff8082582427f8747026a304c9318bae89ff0db4a1c84ff182631143409781173913fe1b687ff296e19b433382ef18d65474646443986da1dc20cfcc9106fe067a020c4ff0e8e010457386f312fa14940bad27b15ea160cb548ada808325f40ba927709fe05d4a89856d09c210e416880410182211221cc4ff02ea25f402094f911da544c2b686750d1e1cdc3f18c330b061b4c17284392cea5cf20bac97d09fe01045e081750b061a3c3f18c330dae2f0c1b24a4fa79a112a0bac97d09fe1d1c3478bc10e6e0b449708d57008214943f1858324f630cc37686d305aa2f0c1728b6b179e112c5e881752abe4c2452788eb248215ba5e8d6cf05ca07b4b44818b0cee335465686e726d9112e06091a1020e54142258677013e11825e7d6cf17a22f3c66a4bc1830a25f427f87470a4a2f040f4858324f63214b2a8c8116d72dac6948c3d17ca349c373953523c932065e78d192d5234fa5e7c4c70dce157c42c921124ea22cc27d91e5179d2f064be818509fe1d1c02085250b0649ec6198c8505aa0b94b678bd1198a2f0465d8cd5184a2b0c263866f08521a2c14085bb2da92f466808bd1190230f44788d269a03324469f88f118912f46263855f10b2484493a91f709f62f3e5e88bf092fb25f427f8bcf0e8e54e4ada4bcf92fa13fc878874692fb2f3c27f80411a0254e402084ff179e3da4680917905ca544c270897ca2f34d0cb6e4d019a0216148f193dea29b12240f64f6989fe01046194d0185a20304a8491a1013e4b846ab81ed02ea14442c295f92c952f0e32795af17863402764c6e72a625212680d2e11aae4c2452786ae979f34043a48d0109fe0b4499d92e100822f3c0ca81972ab600cc6fa96491ed205ec9e485590cc24bd2680d7cd06e62f3a619d58f23552f3e27f82d1267645340208ec909fe0b4499d914d00825c94c3984e302f61d842ac8d03195a34045e7958f24c60b94619514d89fe0b4499d96489f03453409a8f812a89453666293c519a944ce0bd8ff49d933b24b924f81a78a320227fc8552f9a13fc57c8ae70082154c2a8858511f2393c8bc869111f2393c4ad95f3159e00645794dc78e020bbc44a49cba42222cc97b44ffaf9a272c39c8f8109fe19dc2c2869112b65c7c4fb933f2ae2577a27fcf8109fe01049ef95092d2e0304b6e80bf0b0a202435b802b1b8e26e27c0c5530ade16148f18f8112b5272ebe689ca9b8f186c5e249cbad9e01044e54d9f9b3e37aa6b6cdeb1ada371a798cfa520be069481a4f19a6224152769c6d72a1525f65fd8eb489ff06144be8afb15ce3b4c55f85850aa6154427f8a992cbe2ab2769c97d15f62b9c37c81e9030a01042a8855311f2393c1d08729155a4adc177914d153125f6be6897d1a56131c0c28d450abe4844459949f17ed25f6be6897c89ff44cc27f80551e3125f602085eb0b0a07a4020940912f9284690891f692fb15442a98185139659547698e4f12fa268c1c48d8514213b4e1cf83a112b61ca418396c70d6e3cc476992f9096e0abc4be8984a81315bc8f1967b12b5272e19e83a105ca272a319c6330e8545e61b3839ea29b5d348a696809f0304147c0863b2ef65b727c0cfb52b193ad68bc8f811d6a069474753dbacde43f24e5c2eb05aa154c2a88e4f2666268c4be958913954e3e82f93991f4a4dfe27090fca6cb4284301d4c9210501060bf80410c0657c498483970d6d180e0bf820b00820d0489783970e521c9c2a88def130a180c0288a29059242b48ac897ca223554c33b937ea20b3ba486080f1211d377e0758dde81a3471c06850fb8c9a195435750eb8dde215a869c6f910ad365e18789518dae1cb2191c6d50e5901060bf81df00820c8caf8841b2f9a21541cd82e50d5a393c4a8872d146223e436b86ed06de0d7c6cb4fa1a0623e840d58edca11f43047fd8f5721be377c85547318dd65502191c1e502fe423c1918ff5261211f623e964a8647423c2c180410736082c0ef81e503c605fc0e0873106c20d7c32b86610dae1cb419184948e635f341cd8731003628c450889a311f228cca1d89ca8e6305fc1cd90fb2f9a1c441cd817f0aa24ccc5fd8a2f2062434c7f790eb0e624272773cee7035e40fa87dd7cd0e220b84517912f271e15bc87d90e920664354a2c8ff0a11f01040ef817f053e4c242c294830e924904517843e853f21542c2404183be07940f1817f03820e5402095f10216106c9ed88552bde16149b2829f229e1cb4a99863a853f120423686d70e0a1c8c8478e93249e0a7c1b28bfb1dce444481f90bf1ff23d5486e910501e20ffc04880c902be50229b2c04103be57c442a95ef0b0a121c0bf839508364f6c08596d90e5a5b6c22984572dbe4d9471d8bfb1c922fec725981aadbf0644c0d86db09d95b6eac687c0adb31b443698106abdf0104af797cd2c93478c2c255ef821661aa9edc10b03ca0b2477692b6a76b016491d4041adb201049c5c3950b0a5f34884c95b0add39160c58cd69b2f28cc4be885713951de685280c0808301040f296d9072a01642c2869f0d690106b6c858500825b641ca81e523821de46cb96ca8ef34c2c39c8bfb1c89188e889900921ce433c95d904880835b642c281df0c46) (ReplayFast.packedGroup 6 0x3bdc87e81b71f6d18d6601823b176d188695492b487c31a5c1f086212e111876aaf950b0bd71b5427545578dce1c6201fc03f0af20102100c1732a1505d637786f91991034e45796c3074100fe020857b008200fc0ba80d31a6e34946758bcf0316217c9368ca72c260d9cbde912c81a708046658cc1098e277417293032f560cec19c8cb520fa4c7491d86b7276a216c323860701a649ac77688a10c3a2b0a100d61305ca4c0cbd58367067a0cec1828d09175e080421386872f8a217c908926d194604d45db877b193105d60ba85eb199a330c92592111166216cb09855706ce2e6467445ebac260b9498197ab06ce0cf419d8305040217ac9048cb88bd74f1462485658032336a0bac18b0aca0db4b0982e526065eac19e833b060a08040ba8c8b19fa2fb469682ef23060a14c14417583160db426381750c8233cc5f18a112dc115962b2818b06da4c0c19e85eb188a464cbf745eb98ea34422b2c36d031621749e291cd06fe48448fb9303067a2ed2100c6930ce65d74b2182012b3a014480743ad8cce593201fc03f075a33ac66584c70df230b466089cb18c90eb601f83ad18aa34dc6928bcf0316217c936886f194d0eb60c583ad1a2631042148a130aca0da45f543ad8df20eb45e7921111825f3cba6837f18350eb661c8bdb10ad00fe020803f075a17ac6668cc319d2492c3739211116647945e545eb8bd632e461183e7177d17aec0393c51ebe32fa1d6c36d0bd6062c31a8c431a2a34d434584290dce1c4c69683ad270e18fc67e43ad8d921b0c36583ac8c7f1b9c25d95291a6216ec90a866f17d918d631a924b242247dc5f28c088c6b348c373863514362f8a31ac63f18fd17ae1b692090bd6344461a86e7050e0e0c49a45eb86da1be49e28857186d00fe0208635007e3334661924b10b6484445985578aae0dbc5e5455793c64bdc66f92c700fa155c5e583b5044e23fc65b403f8c6a601c01f8cb9184610a462d86fb07125e9cb7488bb0d9222145df403f8c6a1be4107803f098e492cb74885b242220b43ed88b30bd623d461386eb23ca254a47ac975258e155c5cd83b5183e19bc47a45eb871217ac4c992f718be01f42ab8ba7044e451c62b403f8df2601c6108c59098e0e243aa88bf11761f849359203266215746548643097600fc561823b25fe5ae415a463586da2fd46088c431a2a1a2c143820f191645b41bd88050c6a22442a6874f19f93046608836d03162f3c8c9921123ee2ee48b68ba4982330ec263818b182221bc63f4c1186da201c9369211116a5ed497b8cf32a3a34725fac20f06da1534a1c874f230a2fd46358c1103160bbc1bf93fa98d70db442b4645850e0e0c34486350cda19125fac54d28720db46358bf5067a1ccc3038bcf10ba216c1bf926b1142305a635c36d18d65eb46074c6f85de1bac9734c6b86da434a628cc1b026a3142624ccb3195231169528801290930f6377948a9867022c727898c97eb0db41c197cf1176452c8b6872129361b34360938718de0f5419e935897e330ec61b8135181d2f961b68bcf242222cca424bdb86d22ef25d7d8131a4118fe17787010c7d19061b682ef0e02131c0c5924b232644b432082850dce302231fc8a9246222bc263863e973b49c4b4d8c8e97331b9c9a9924a93970e24b7447138b7254ea0bacc7f1936272c92540418082160c0ba953916d62be40208ae7150619bc42a87470dce54f456d417596d62b6c5738041157e2e6457a86fd10aa1d1c55682ef098e492c0ba885b10b249aca2f871311412daebe6804117322dac69f8b9d0b0632440208d291a3207646358c48973b5b3c5b58cd5173234fc020818b19220bbc42a87470b0634a426386fd1a322fd41ea885b10b21904935927511421c4c27d4b6b9732010461e86d716d60d9c1b796cf1a7a4ddc0c28be517e22ebc5ce84c70476160c2af982f17b52dae0208c45187a1c0c3a386e717321d04454923118662dac635d65503d2521a619c4c7186531160208583008230f438187470dce1d044549231188a067c6624c45a462067c9258cba987b1f8c0204b99a4f601021a7d17d2462062c1a796fa833f062c5cc819e986734f40c2855e97ef4f247b293d8833f1cfc4549231031615842af86430d9a4b72020d7cd033e010457d8ae7282634f454c81852ed12f0e9378af28083067c55f8a8315f22bec0209263153101060cf80412b6a2f0c3a34bd18dae1cba1d6c6410ac5067e0cf9539033e34f4020819f17a234ac0c284c717ee35141b993c9075a157c3a392110dce22cc8f24c138852477c9254c0d85161a4c172931722010eb6a1497f9067a0eb4797951897a35f34b048bd1033d2fd66948d171a312f46a098d3d030a2f445fa836f2d3a34a25fad60d17c92f465fa8c0d17a234a2606d23529392fd65fa8b9d0d1248fa5e8d1d311525274b4e44a381da128ca554bcf8316345a0cfd7cd033d21e61ea842910f128ae06c8c0d2b3925f61728a2b114208d430386470ed513fe3698c7c833f13fc0cf8cd7008225f45e1d439178513fe0cf8c2500825b3c66b8c5d086e22ec3b48cd525ee333cbfc897c833f13fc0cf8d4497831a4c17295f289ff13fc1b68bc12b9a1d1a5e0c4ff06da2f044588bcf00fa4b1ca8e8227076a340c47f8bf6979f324c5e088af1a561c041778d3b0b721bacc1d4bc1a5ee))) (q (ReplayFast.packedGroup 6 0x12543af91c90bd538e68bf90469bbb42ac9ba8ffa80bf3cc471c8ddd1f11000602f8000834b41947d681a520813da6ad489950a4513561da80cb09aa0b42465c45511953d9635b94f30d693d367a68fef039e40c260dc22118353ab6ac28f1d011e3ab27afc6b70d1a18c226ac50b09a93d56090820c9ea70f7c2914f438212356a7a0c5ef2a8d3ce6b8e842f2392561a74dce210add190674d86409e471a3c348858a9e1f161caa1858a9e17273c65f4a0782161adcaf380fd0102020c2c585891012592c3398a069dff52ec2c34edf833a21126ebcdf51bad3b764e7845c9db31394b8d4d319f86002c9768d309da33f0c8ac8eb29d9b040cbc44ec58e1662746684e21ae3a1394b8f4487890e041a6cecd9d032e00ca12dc25b03fd3106a7c82c918825582087c10f176201d425c86b71c4235e2760d4cd2df11fbe07587ee9d77551c2b74c418e1a3102757c25f04ce4222751d0df1d3b0c8484d4e9b9d365ea48094e9b835206d47584e9781ee58f2742ce852cf6539c82c4e85a61e416273bd6791c69346668c8fe51fde0c7484e4e39a73206b48094e3591f64f3c75d81b71f11377e8b88eba9bbb06a47bd4dd7879e13aa6e2c4e5024251f42324dbfa92e4efa6b3cfb7209206b487e4d31800e491469887a71111143e0af850e997732ec8654d63b0da24b2693cd271be50f26265853f265a538c91c83c90add0ade34482b698032ed45e38ba111e2300269fcff71ea6436c8538ddf21792fc65f88c208b9b445484285cd220533668ac90c121220ac47a34a2999b228a2235c67700ae14248b992f31b3657e42354d3ba22640244b090e69a6340047fe8f1b23324012695c7490add34a691d8d2a997743247a390c5216a40a260ec251273e5e7cb9d84c30d6d117622e8f9c983734a41244c0f8c9e4b5a5e7c68d19765072155cfa71f263acc5e782ab0632303c60d920918390a5e7688fe1218e42cc86180b11acd02be69680af052e56147854d2d9cee3c7474b4cb99e1e3a6c0738cb898fb42846ef90ba97f7218c882486d90c643021a7cbfb069d1ed63de886d116a1ed4894859b18fa4bb48474d2b8d6a1adc346976a9a5326341284cbfa01242c487390cf1bbe3d8a602cba5177208ec602434f8e8e32fc4549129069e51ec66b4d279b9a069c6b94d239d46068268ec5230ba2139a68ccfe506360c647e94d178bee607a68ac2610b99344e26584ec9a1301fcb0a4d03a12e3f647f54d018a8645ca674cf4113d63d0a4e5c9cb18a931d663a902c88bb571c22e8e8504c63c74ac2808f1d5d336e86a902d035e3b6266ad00f24dd333e18d87172bf531ae37786fb18d5330ea0a8ecc997f1d1ca42954490c72fec431859a99771c34bcf97030c3e249263ecc7d290a329263fc2ab1e71218e4318c7f194a44a43738c7c8a6705b40b0853299733f744f58fde8a6714cc6528fe69947164c0d48dc4993b375c2c981a9204931461318c50800300e401d80011f163e34ac28efe991f1ce4b914c819f2206c47624c7f90ca218c3b491290e8231f69538621256a10dc6164c7b855e1faa5eccedf17b240ca63acfc11e46409c6ef901e98d71bdc64e4c59a17e3d5486e8ff91bbe42a2629c40707f64462287c31b0125141e287850698a3095c7c74c49a57a558a608cc111f91037eb8d80df08c9310e203929e9883170ca8b4c3baac20b2261ad1f91bb530467b581b11d392fd623794d884db09b48e3412d8b2604b2251cf4f09463fc25f6d09f21d20ac47a74be5aab653e25edc10521492f660d58fa297a713a422484ea979f3e7c81781ab1db52ebe92a8d83113a18dcabc4b998c0e0f4cb8c8ac2948b19bc7234721885229121f9c3832ada1c821d8c3f30761292e263944094271a2414092168c6718cc3b2c4c70ec9239e37488e6939731446164953a3e203823ebc6730fad18ce319923e926b37746df8e39034e164c6b184551c69128e85c8ddf213d08b623784a2844b08b4112485d84fe4e34389427f808215e413f46cb8b761a148bd46c580620fc21d8c3b107e909fe020857b0e26504c13f871300821b1469b8d252496349462a842910b6296c178820f27920dcca1b839f0c9e195c4ac8c0b06766034727907d1a96189c35746c58d8a344c6208429041e0dcc69e9433030a322436585610712292a362d79b05e2083c9e483731a7a50dc1cf864f0cae1984148828f12b229640c2833b05d6289c2af907d0d5e38846cd929a8d870a0421486c30d8a1b2489897a68d8710a493f96e910b61b0c8e548578ce61ad22afc98b071226da13fc71328261c4c020827f041e0dcc69e943728660614195855f1a2a310c5f6842927d2215a2afc4c70abe216490888611166254c42e8ba5126a314a42ec8571772302438086e7269a1c7442e8bd692a72f8c69189358dce479242bc4290cde479449a86bf10b649fa13fc20f27920dcc69e943304fe06144a986cb10ae605428c4857986a2f6442b97551a21254e26386f9278a473442d9211116623044e584290d0e5e9c4a98ba10cde4794508c6bd2da9254e1c489531769272e61b965f18f5254e3378935a3ca1af48e54467897619dc23348f59d823b72437c23b21452176292874e90af344c1b78bd88ef72f4c09a8ba88e270104a93803e8d971bbc37d8c868c83417c77081a720690a26144962e8c7f) (q (ReplayFast.packedGroup 6 0x188a230d047200e443c87292bb219902be95d80ae88bf00fc1b981df03391136a948f64888b533ca38422bad5a537ca76410f891a1a4424496650d69037e28f851727b102a6a489470807f043c054822b007e0c2c73884e509c20c1c06f81c1088a07ac693986d1cd237cc7168e011ca23984003816d1e02097ca5985931c29111673880df03da542469340df89c21cdcb43942108da467427886db0da2148c2488d92807f08ac054810f06020c1c01f8379089a117c26d86e5074259a422282eb05ca3b640f6958b0cee139406f445f821e0c0422684db0dca08ac01f845f19a21d749fa966688bf11341bc803f08c1113608780a9094a117c2c0844d27bd117e252822b0152043c18093df2a1207b422f8feb16d6161424389d6894b00fc054822b1e923e7c9ef445f89c63f9c282913328021612226d509267108ae054837904565b7421943bd8d4650aa115cfd3021d02a60878307007e0dcc1bc9699045602a422687370742129439b845e8153043c09083732d3208ac0d080a90b0253e447681e7007e11342c1906d06160c1c1bc856f16d61cdc1d0927b2a960fd474189d71d26138c0bd8d570ab22ff4984824d07ee0ef4235cd03222508ae087837320da0c2c183803f06f208ac9cd83a108d6192c73884e109ca37143568bfd000e35cc7168e691cea45c4966451185d257e2235c3a12736129423544dda6de0c6c74e44a5888a19dc6e2446b8742117e090867703425d9435296d084575a640f381c1021e0dcc836830b060e0de4b63856f22263bdc873900920ee3d8c843822b0162057418d95bb0fea1e84a748d3b08da13c42c243bda1ce3abcae2815f02d23f3a1abd5e3172d043e1bc810f077a0d5c39b85811f3e15bc060969708d511362c087372d8e4cecb698ec10eba54142354357877a043c01f84a506ae59ecb6e950908b61354226950903da61b422f85112c96161226ad453260d117e2c297132a8d11267c886910b090d5e252810f06ae112422d845f30da0ef4a8486b70d6a194c34681ed07420c14a7a93070e1e08021abc10f094a61b41bc856f2676116c1ab86531f2512961de81c1021e54244968e7103ce4cecb69939b01ca0bec23584f1234e141488f911b1ec63edc8048c5317e911ae7ea8b6a877b043c1de87371f3e3f64224c3790add0f263478856877b043c1de96dd267e0414174858909963d021dec37306f23e340ce892c85a72d3409a8b74821f0dcc1bc8edf2e4a043c16942938e6e1a3c14942d386f25c9476f83c9007e0dcc1d0884524f616042c181c103d2079ca7c83bd0d3a0b8416943bda4f623b41fa94f90f9a15bc21d87370fc61a3c33b84450dae198cbb2831108920444b5585c91d0a47a47488e831e0e11ac26a8fb10b9e10041de883909491356749906709aa09648268fc5077a55fc3a544d5947a4914bee8f8288d73c1c7eb846b054e3204827446b8fea1fdc3d08797028604cc7b743c9ae4a3b7c1b983790792043e1c88339067621142b781e9021d0f2642297251dbe0dcc1bc856f03d2079c1d082e905d63f041e485850d2210bc8f1977b092a060c6cd43c983ce340423583c9176112ae015809c88c33d242b742938cee5544331409d8ce619dca68956b0d6d00fe1b9865f013a0a4ca84803f0602118426d8c3b0dca3b640f64461807e0c041838293279a01fc32b865f0c9e5c3c0839509013a198423084dd273607b408f851f02a500fe14993cd0cae197c327970f2a12027401f845b06ae07b47f2930700fe18721abc3732df20d5ca57850505a100fe496864f0cae197c14981070cc25c3c23093cd013a0dcc1bc939b05f613544eb93eb007d0a4e04e865f06e60de43f484ab0526211418084db0dca377c76cc51f2abd377e32781ed2b5e15bc8a68ed883f307e46ef4c4185d6195c3278e4f201e1abc20a97528527195c32f864f2cea53e4172829289573f4c2554c3b8cae197c3278f3a895702741bc83730fd2211432b865f0c9e15bcb3a81e92dee3f24a7c8c3b05260b2425585850e1a31048cf831089570e8419d95610bf63dd425584b11bdd30ee32b865f0c9e59d40f490d929f21c241498c3b07413fae28f952e8fd31fa49ef4fe78a0a61ca3f4d7250cae197c32783731e75027632b865f0c9e1fa4b6b8fd301393f969e6807f00de020c32b864f0cbe577c33085592bd63fd4a2b8504813b3f643f486570cbe193c04e970e9fc326541d04fd9ad3224b27e9c3070741306e3278c1a8fd33f6476f83791fa50b7613182dd0fd20cc27efc02702ad3f7624489809dbf0dcc76f4fd9a7be0dcc32b864f0cbe59d40cc81212e493f5616889d6845708ac8734445aa9611142b74fd39d363c3a7e4c6dd02525d927e0c4af0972113c2c28bb10a864c1a115d087201241dc889815d04553e9e06583b52d8e5b4c7064fa3a6963f523e3c7c7039a071c7924f9f8d1e19dc08396d70d693e76284964a9f271ad433b96c69e9359a42c54c7fa7364e145234c7b9ae237c40d38dca8fd731ec63f87ea8deb3d2437a86fb17293d265a286ef16913ab67568f4897072e0c8154f91ab364a327c7d3d310793e36884858a9f1702a40cd4deba35237aa7c4d7b90d613e061b780e09d4720dc92982f926ed143e33b927b2a863ce478740938a1e3a8c0494f6ba1ce448438b91229e6349ec34d857d085e) (ReplayFast.packedGroup 6 0x534100803f0abe147c1ef952e8abf0534aaf820188c2053410681eb03ce00fc9ad855f08b6115433b839909aa05cc1008ed302a61c3c189802d295a311cb51455f807e053410681e71a564d6a230c14d041a079c01f864087bf0bf41cc420d829a00fc1068739284226549f3420d807e0534a1083df00be048c10643df833a5084445414d829a0f7c347873708c2041406086772dad10ce082830d061e04f499f8cd500525aaa1efc3df08664de40a6450f820a2f6c06042d396e20b4c59f43df829a143c230855f0e6a46742c5856f08aa1b6c08282e92a124cfc91385ef07be551c09e98528abf1184287814d020a5b749e696692d0d14ce015960a8a5737246f6450f807e4d6c219c43302990d3e517834e886759ec230432fab1e156217fc055140241a418641f99dfa06dc73d41f7833a53048dc414d807e19040a6803f08660e74184817908c20b9493d94032a861cdc17487490a663c3417f856f09c2139421d850f065e2dac8dc890d0d5a5a5428881f90a56157c0fb939320de41442f48a1683ef07dc0da8eeb1d964c84777455fa0f206d477c4433807e190423082e9029a00fc3a4843305fe15bc272890d027a46e4197453383d24172219c18508c20b940a6803f0e921a94356935f073a0c240bc964305fe15bc272843b1c4214442c28047138a10cc0fc852b0a665b141b7855f14b514ce4b5894d12be259443492a48a57417c84190ff21de07dc68a44ff86d20dbc5ac446990025272230c03f073d10ce3a38a311466289451489a2865f19dc09081a11b8a007cafc42ff807e59ca0a6ce35007f00fc2e18651029a0bfc0f18a1902e248bc9f8934102123d9217fc14d007e194432482ab05fe0e4c17991f5038207941ca945b0d6a61b47148c751b66390c95d8e1a85ff0de401f865b0c92053415582f302ee0e5436983070dc20d940f7865106ce1f8ca2d86b50596125c9a081c103ca2fea179c3950ca21b8432483930622615c35842ab8ca219240ef8395245e4fc47c440598ca2192402c86b0848f01d403997b88487079c0ce414d86e60de401f86d30db20d9c3f182470556090c02981e703d605342868f791d1a13fcc36956f069d090e12382ab0afe00fc17986d30ca21b7c370864904864f0c17582e906220bfc06583b51aba5edc20d817b09c2614423442ab807e1b4c3f182ab0b150bfe357984f289e148a155c24706f200fc36c82ab0a1a147403284ff1d365424c36922285570dcc123819d007e1b4c1bc86510dbe192412182ab0d5e56c4c278f528557194432484af2e8e10ca123c03f0da61f8c2c2824716d600fc17986d30fc60dcc1bc86510dc2192412193c305ca0c4415595730d5d0aae35684af30e655ec2b78ca51c85091e01f82f30556091a179d847309a4a5a155c15101960ed437086490b8e0c44c2b95d32d15091e01f86d30fc616dc1b986510dc21924121839127860b944d083112e8e091c357984f2ade1c7c7244247af621ab45f9848930e6394c749957b183236b2121c03f0373194432486b107420166c2686b4807f00fc00086530cba1cdc1ca839300b237347258e1f1c5a4aec6dc81e3143246742c580fd0216147424a40af821628642bf84813106148a02cc1df1b21002e60480b31a15000601f8395072602bc00081e501fa48bc9f88a193106356c7ee81e500160164a49864724750166249921d1ec9002e35b800b1a52414c2fb82470ce635941198d8e801753247058248800302bcaa180af007e0e4c1ca837306f207bc1b381b90382077c0f1857f0002002c30e80590486188c1a7856f0f6a0aac09784e5037e02b46bc42ab899615bc7d181c12a8e0aaa121c367007e0de41b98395072602bc0dc857f0002002c02c861d03c6077c0e081ef0a55016630e820b03c6077c0f7824f233e5dac12888310112094c35b8029263e3a4c24b84c32c0610ec2308623069e21b4431853309ca3a042e6400b8416081c5e7979f0e1a1a34b818c330116016433b8243183900061bc80af06e606e401f857f03c6077c0e084f107260e540f783670a0a1424285930b2b1e0bcc17f800108be1874128852b0c463e8c00592ed069e3b4426f832f17e24e4424d8d308a57125c311848db0da2fea22fc20b040e2f3c3468eed0bf906e601f837906e60e541c9858b12b606747c68a07292e28646ad8edc815f00fc1ca845f24f602bc0f2922f27e23f7425240af807e117c1c9839506e60de40f78367091a07040ef81e316d6160cb6585cf06161a3c3f186ed015e1ad433b856f0c4502be93d861d0d1e04bc24b9695020e188c2b784e522a610ec14997cb09722ff460d86070c62094c057859b220a21943b4852b03722fa4a4e8d328a571da429494850baa332a0dcce930a4e14ac31a81b9186e21e462641b999861a8c73f81b88d471fac67482b1211518d674983370ff6491475391e1197203c469641b981623002057c59710ce219493587690f6e06e469f80af01c24bdc5d18c0717d618d449b8c028c3b0164ace45cf8416070434787e30b9e303c35a844b0cee15bc22e45cf8daa538c275844f0add123601f845f24f60e541bc922f27e212340bb84e9a68212963478f64891b161c4b9975b0daa13a4275856f089e3cc214bc3e92b8902be14b80af1d59117e22f8589091a4e2c01f448d807e078c1c98487872a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f0c23840af821a0642026c059009a04dc01f8005015e0e4427093c3026e032c1da85c12af6288457f41918836402a057c28300b10196c4b800580b2013409b984f0d5a612c002922f313e0c12002c059026e192400291453096104c356984f0892013432d86e12ade01940c88363145e38cc7188dbd015e090c35140afadba542421d8d8720b608b2002c37900b2013409b8395309e00fc35685c12ade01941c8843315e60d9c30382d50196064457c866725ee22c443987db2d6e2a0c11480af0546001472f40af8b822bcc33381370e8e18f414082852c9a2a6455f94870b6d01662328059009a1d242e385c1188e04dc36986510cb61b84324803f0d6a61b40dc82ab0fc60d940f085b680b302bc09b8059073502be23280af0372013409b836702ee07bc36986510cb61b8432482ab06ca1ad402c875f092e39ac0859341059626fc0e081e50919064602685f903210786b489464815f01940dc817f009a04dc36986510dbe1924acd94dd03c21acc0579341310e232c2af41e1826e1b8452197b8837304dc0dc404d8b4616842b4804c80c30784a10404d8b4a01342fe8064809b0e641798591009a0194030982327860f7ca2d834e80c3608c9e1812108e204dc36986df3116104c291827f03ed01361ef806107320bcc224859101960ed42e085c704860194c1184352f620134c4b8c47040a19746af825f1bf110d6121865b0dc20d8c2c88635061211c436986510ebe16dc0308591026e032c1da85c13116104ca2d8daf040a519432e8df904521f4a1ccc6510c92159cba34205886a178c10287c9104a12a41cc4435819600f403592c9107e12a46f242f388921644179806530464f0c1c8843308860484c338e83086a05bca3984f10a3a173c065803d1cce37fcc4a8e2a886b1b4c328875f278604dc36f86490b8e5ec435795b10826148c21a858f04fe0d3a221c2f330460e44bd893c3086631ec1a7c0cb1cbe35c42ea800485e7159c32886492e890a0e9e186e107220c4209bc1370506173209bc34f01960ed4706813700a211848e082f30cb223e447988ef0932396a1a7c28308c213842cd4283869e04dc02a82f30ca2196c1ca93171a0e237a09bc443069e17140bf852b026e1b4c141839a8b8b5e54295c34f0886042c295841b130914ae1a7817d0886042c4bf931a8887110c1a786d30da214ac00d872c8a5704dc368839a88871b4c368872e860b170c2e281e303ca14acb0592230b090646790856e826f0d3c38886d30dbe1b84221817f0a821b640858305026e06441ca914f2abe384c0308db71c563874683815f063a1fe209bc30508860d3c1ca81368db31b4c3ae83050e59157e36986d90abd1d76221834f0036608a32cc5a9069d04de27081368abf07940f18df6888761d41a7c34f0886157c370985c8abf110c13b84610e52060419582d5069e0bcc369865b0dc219242e185510da20434141876b06ba01b447188dd0fe22402238c0cb0b8238f47398d71189637fa221c44308cb1924bc84443869e110c230434f9cde118427086d3060a0d3c238830507410d3e2af87b50eba0d3cbe680cb076a1964324967b08ca15ba2afc6510c92157a3dac2f3060a11843ae85c30b8a15045e285cf0f691ede4c58a4911e226da3dac0cb1be2397c6ff8da11b9638ac12f880d2b451d76182813785e61c4436986df0dc238746d081371c550c162e185c508c215045e28729060a0bcc06583b50b8239345268a2115f91b462308729312d173e2e792191c051a8e06583b50cb219242328acf145e38ba32ec0cb007a1dcc96492b31bca36ecb118d588c6b376c6de8dab0386032c1da8ddb1c5e35847128dbc8bfb616caaf45e39b9e09546e945d59bfe095470943df9b620f7a219c4331b6a37a22e7c04f00923622224c0cb0802100c72c42f388920bcc2e6c33d0da61cb4356839a88930bcc22486d30dc217042e39823072e1cb4623830c8b371b848ad42f388c2166c17984498892166c23044718d5a1cb2224c4492f9a11c4230834f0a821b4c328875f2c9111c6c3684710da64a222cdc4e11cdd11c6230834f0da619442cd85cd08e213846b698672382623a2e6c4610e524c32238c4610b3605ec20f872901960ed436984e11c1a563423883a08b37118439486510dc21924188855fa7861ad2295c6d30dbe3eba26ac4f7216911863699428889337ac7d38d9e886705b40b58dd887bf37a40b08da4809b01340258da68733383c12a8dfc869f1b4c73785a12851090e8fc8c351ab206bc6dd420d8b2215d43894201807e053410082f106be037cbc74201807e08043a4868f0e6e0534121820d069e1604aaf805326b6143c2b786772a0a577c7c895470dc637d410f8312869f083434787372842265418782f5029e01fc527420d911650842c0955e8403053401f820d03ce506c0a6820d03ce014c01f846104021cd432586530dba14ac2b784550732041417282e9086601ec357841f069e24d471c81a91be50e6601f81e70e6a14ac2b784550db6197c32581eb03824a141cc83df09c20c241a78935089232746518d7d1bc20b6c6e844499b8606a46f343df88b607ac0f3954709aa1122100c461029a08340f581e7007e08041ef855f0a3e178ca97455f829a00fc10681e703d6557c1efd35b073a5b7499f817308b6009c26a81528403) (ReplayFast.packedGroup 6 0xe34361444384760a04a264197822e173c0cb8ad5084e2c3c4138aef098e157490888c1161e2c2c2548579254a2b8a0cbc1170b9e065c069c0d30af2146422186e707664a9445d876926ae1732221c39915da2b8426384432dd1034e26683990bfa171c17286b70c0e18d437380d30e7918d65388ac52afa2a222e3d2b128d6171a2fec66f0cda29f22e3caed14e22b1454f818d1b09133653a8b0d15ae2b24546818d0dce0dac70c4197832e12a21d9cad9269e2b2a0cbd4af06e6065ca1b91b9073e133432786570cc20bac27586af0f320eca28cc5c716191106569933115d9045e2c88117039315d413f419faab6367208bc1170b9e15c40e4819f0882146459184a909fd14661b78b17241a2c62220c5f9172d067e0cf8440889311245c98b3721d62d62224c449188a2d8c59a864516ad11265ae95fd16e1067e0cf8b7316462d943438449166e48ec3398b8d0b722c74bfd44498ce21a1c3618389168d067e22486ef0dce311489f8b1916ba4c743378427033e1b24509980888932c845b18b710cde1a1c224923b0ce62e2c2dc8b1d28262d5a224c687166a3064361444196ea2e5c5ca8b670dce10a4336873f1c3222c4454848d2462112436494131672472c59241c98ae211040e484cb07be17f4377863506ce062428c92111182283ca31839f05ca12a4616463597c20de41b4941319810f7e2e1800506da0dbc5ef8bc703121464a0993d924222e84376975e86f333c461c8189084e5144a3141c987be072467881890a324844460942d18e507261bc81890a32217c90887bd118250b45db80b303910de65f08189084e02cc1bc85608bfb34840c496f10a310f7e1ef85c38dde1b9c89f96b487bf0f7c67781890a324844460942d18e10f7e1ef923b0ce6170c0c491930bfa1b1c1c5941318c5170e68d81890dd638621efc5c307be0e342fec1891c321afc35d96e887bf2e840c483df0a31170e3368bdf186e062421386890502170c70c44418882129e2b884a71a4a343460584250ce2157c702885b2826251c62a97011a99129e1b3836f0cb62f8c8089413128e0bc45d29403180a5afc0628f27036a39f2220c4a70aca34342208c0a8acb1b9c2b2866d0bf915965eb97ff0abd129e6048d0b0883157c0c483df81660de642f87bd039319d498341bd86da2c520ddc005291a5b747f0883c831f062431a41178b9e12a40ce858f0cb2163c236859103920de4af18189022e18d442d885f242221cc93688c102ea1bbca31818f026a0e141ef418f86ce332c65a8cdd179230b417286b70746181ca96818f18ca0a547dc417599ce0da46034117831218d442d885910be20b43de926d0d8e339c6658cb519ba2f240ba84c7016611042dc86e9112a274c0dd81bd03e607c408b81331076129a1bcc6490aca0de432e86e7278a44fc0cf8b4e8cbb2e2c5b1801916f119261b7836d177e4f145e345658312464c363817522ea32cc2b28cc8839319246a58d4f172e34dc6058ceb0b721ba41b481c9194d192632d8649115248c42af8449098e2df2324d2f70c9203843388d048cb70dbc71b46598ce63cd497586518c4e393ca57813d067659f2324c73f25ee1b9c6a446358ac247342138cfa8c4348a452345fd8e7e22a4918855e8bf30dbc59245eda3ca03822f1c4250cda224444185b91711175609e81828b9f0cf439991890c5a04f472783a085970b9414586b705965b34c3045cd95ae4f1456645c78dce2b5c9a68af0832f34f41b981971a4517161b7836d178d170e35f8a108b8306740d2459b8aee15cc2cd45b78ae64d3c534459b9596492c566455f8312473428c8561084e33cc2b88cfc8a57508429541a5834a0544295ca4713d24bba254d4af06e607dc69e448d8312463a238c00505fa1c9211cc2390bd911962c8827e88c3475c00280ff2631112698e8b6688872b141bf8ab2886b1d44b3b94132cb910ce3a8946681a30304b6e808101a10fce327968a87bf31948ae8bb687331bbc93440d1a91a02fc06082c9005203420fcc1f91e510de637786f916f1069642281a5291a1f1a1bac84506675234199434fa5422b22199c83d02aa560c0ab4305800a2652179c68907e50aae1a286208547140c1ba402580560092144d7932d790a0ebf18c1a848f069cb2d4243815a45c20c8c1c117f1021e04381908197057c065422d8d320a2205bc049016d08a60f78efa840b0e5490940c781d2031a012c025118d07861fe8d8c83930df483d41b9a5f64d6a0c8c0891e1104de337887c819709641994065ab661d1a02cc11303924b3a002c0051cdd013625a858e800b04dc32d86e10b82171c002807500e601bc038804d037216bc27094dd2d5e08ccc5283651b3200fc189404d800a01c4037801f00ea04dc02c804d019613842ac856d2342354c0c8857f2f6e0192065c00500de007c8d08191019506e60029879026e091c02b805500a6170c7338db7149a48ac72a404d8372001400f804d2b2606420dcc005026e17042e1890b120623f448080cb0dce47c437886090a4a54c20c8c059000a01c4037807300ea04dc32d86e1007e090c1ae8bb0819761e409b824700ae014c2e085c311ee240c47e89010c1236a2032c05100ae488c09b82470b82170c48188fd120223cc30488b680b3168c026c137000a01d4ad8400580ca0164026800530da)) (q (ReplayFast.packedGroup 6 0x170600297608b7f0014ae545b7800a50fa2cdc005126515960028e568abf00147e3455d800a3e1a2adc0052e8114660028f12814b00140524505800a5d9226cc005132113360028a228957001467244a7800a260224ac0051941123600296d6889b0014bef4449800a5caa221c0052ce911060029726858f00141634431800a59a21f8c00527b10afe00282be87bf0014a6643db800a552a1e8c0052a5d049e002812687670014a6a4379800a469a1bac0050a090b2e002866283930014372414b829604f419d9172832f0ce419d907c831f0dfc55a4189a6c62bba08bc23b28d9034e33b954c80570e9c1ed400b8ace00ac2b981170056002c0c481970af6034c5778ac714e606348e6885f24da2a2c6b58ab481a715dc9d984d90af6063c0698acd15da16fc53440d38aee15ec06986e70de6131c9a7859b15722994b798aa681a72b840698a708313065c08b84d90056002c2bd8577276606240e48aef16162b8c5398ab5160e131c1ba924a839315dc9d981890af60ecc0e48acd0cda2bac2dd8aab14d21a3c54082cb272a0e1c22141c98af615dc1d981c90b362b4c5328aa715a2131c1bac8590de6509a0e4c57b039216dc53841c9a69e034e2208b051566131c42c86fd284d00ae005802b032e034c2b88575039215745858ac715c629cc37785fc8393133458740d3832e00ac00581c901a6209a114c37f17fd00ae0158d3c832f065c08b40598dde1bec559402b822e139402c8373005507e64348752821f0014348864f0cc2043a0e4caf1161e2b5c9a78b0c80b347fc08b800b0b2201620ddc64f0cae1aba02cc0050e7213940d28373282626548b3965d2bba1adcbf888371d063d5c7fd906500b23eb2005c00b0af606ea015c19522ce4f9c0cf8be504e600aa0ddc117001606ec0ce84e5108a001434787372e8e143c25580be831f1c2434a91a30c0a5c648c893a083131a3c38491a32b3218148c89418813b3e3c1b2402b878e08ca005c1890016045c0dd819701be13940c78571108a02fc06096dd0056020c04083d1013a113433f81c9073e0d9c22441c9972e06f45b38b97172a1b9c2468e18831f163c4228691031e192cba341bb8312045c27281f8832f1394254418981be5ac40ce811709ca0dcc0d29167067610c463083cd0d71037e2c881c88017045c06f81c1033a13941ba84a9076a002c0c4864b0ca60de20c4c197031202720cbc1c1037608a2005c00b032d0dd608b80df038206741ba4379a4765d1c114437589ca1462114c1c108663ad20c7c0050d225234ba3850f2d4226e20c4c02b017e211206fc11709b2037c0c782290ae20dd40e084a703125e7ca94870d07a217440189558831331ac0c4979b06f23504c074375876a065a114c4d909ca08a2087c10f092908a60e0858f045217441ef83748453001439c86732a52043c8e4870f2c961b9433082f712e1065e68682290ce2302a0c7c0df022e136439c81c1076a50e42ad858f0d221ee40cb8d2f03820b2c627818f301d0f7e8ff95250d6e417423e41979a1a352c334822881bf045c0cb81c109b21ce42ad857109ca0fc41ef80df03f1129e00287390d260b2c172870d1ed20e820fcc3732022222a06fc00506e6037c0fc43f1876a002e0e084a70aca342c005855f0cda5f620cbc11709b213940cb83f0813b0b9404e923a87e334f40e0858f0d225ac48ff85c1081a0fc4a9485d08b8300141b9941327b2459c9d2870f2bba1802114cd0d1816157c21382288ab700142b88707261a24544ca83ef0a4508a605991d083f307041cf97f11d4630442ad822903aa07e20c7c8bb2406063a28cc1c106e912a619e873328520cf436b8431062106961b993e6832f0dccb1c4117822e065c254857b034a29ca254c197022e15ec2b984a914d22994998842710b649ac2bd857714ce15cc5348a6114ba146452f88a3301a29bca948a6c8953065c08b857b0b82166c42f926d154e29f4a0884a9157117060cb811710aa17021d9c3b315c1170693d85c08b8f2a447548a768b8315cc2e785bf0aee15ec28c85c68b7f1b9c9a78aab157a5c5c540452b847651da0cbc117032e14ac2bd81a516c914ae0cb81170aee15ec2b9852b16f62dcc925842710b649ac2bd857716e615cc5bd8519168e2c8c59b88a3301a16fa295c117034b15ec347875f0daa14ac2754197832e045c2bd85730b9e067428c81a516962cf49fb8b288a334644172864525150f261b7836d1775065e2e681170af615cc2e7819d0c6a0f2493d85c1037a065c2f1851923220b94322c6d50c8a0e7a2f1c68b0cb2178a2e0c5730af61702322c30709d50f26347867307924594313974705d60e44bc6888a8c6b045c2e7857b0c6a19140dec36f0379191608b85cd0aee15ec2b9927b25161914324868b0cb2178c339865122c9178e336865d0dce1cfc45885e31151196614382811629194632883c88c932cd49a78b2c8c8b2dbc5a68b2b163216ec3428b1c8c6b045c2bd85730b82173e2bd84a88b9b215408b4519965a006459841978aee15ec5b4801916d9045e08b85cf032e15d42b885cd161e2b545858a7315c61bbc2fe8519158d17f60c68d41141d14665398a8b0ce21464a098aa08b9b12a42ae84cc8b8f2b4c5388ae1158a2a7c582866d0b7646322aec5fd0c6a1b9c39e88a922524a94a8345198d0e) (q (ReplayFast.packedGroup 6 0x159c33b84bb01a622644fb88550b1d1d7638a86fd109e32f423895468e4b014c41e471590aa12ec2b3854d29f6538433b96ef0e9e034c2b5871500aa26d42c784652b2e238c48088f3121e0a9c3a688f68e2b1534281874e8017002c2da46fd8dfa140cbd184bb21f6159c233807100e601d4c2946fd8976159c2a685b48dcb0a0451c46e1989214d236fd19f043a471cb8446d38692450a353c11b0642050a34fc08f009203bc01b80b72c4d07360e682af018d196e34f8699238519460ea8321264e576a321c41f2e42022a31bcf3f063a3c6a2f7c36d0b8f0dac52e454f965e23c45c0454b8a9e152c727459b85de0a1c45686bf031a449491e88a9100e1cf4908863724b9140613586d289473e142cd447b8b4a168432842a18cde4dac3ee82a088ef16dc38187070b1110e62c0804087830e1c2804231846201f21bbd7cd06ee15d42c083c115f6324c6a283451c8a502a1e0c1350afe15d463b81350aea0d149528c91087256ca1bbc5750b020d1437397cd2a8909fe1bb827e8407080c15a952719f50ad61e08cab056a0db456642b5878232ac2518c6905de2d7c1be82b519f21b9c23b93ab159911de3378bcc856b080c15a925119f90f0615a8cfd0406128c3f1857724f61b5c67b8ced18d22d7c1b9941328065afc61880c5070e0f0223ac12103ed0ad656682b51956128c44b8b5e856b128c5af8c690df611d416a82e51862518c2518b5f18d22f3414086890cde0e2c45f87e1056a08d411d8cf7203251ac67c4475979a31a42518b5f040611d4a098c310d120a0423d8497096a1a9c676942d114e0314bb988bf046a33dc41984772f4111eea098c310d1211d43398cf50dd62f3433784a316be31a41c586fb0d6e181c23d8cf9187a4ee41b382f12a3511ee30384a316be31a41c5861b0eb633da23acbcd094611d46188449acaa48ec23d844888eb128c5af8c6904064bac676942d117e1f8443986870cde0e2c23a82812ee6181c453940f19ee08d480c975d19f233d4b2682952d6d11d610192eb19da50b445f8833018a1a1c35b86b1092e1a3423a8cf70c865282251c73b0406164413f8acc84072b34be68cfb0946080c6558bcd0b8b0db48c9828523ee0d4c908982684075f342b78acd040633ec69e837305e2504c5f28c31179a0dbc0f48cff17d9128e5668185031634f46554203959a5f3467d856f094632ac0ce820322d200fa251cb5f2f9a15bca098c6918620e1c889447d87121becb9c445f807e01b222ec70707a110fe1c0838d15910f2614386fd04762bda17fc3d50a5249f216dd2110eda21248e685990b2a1f9c92142a7841a08960558aa315222a6caa08a97151e04d4a188a9e841b5f3455040ab81562a641128a9710aa2a7c2948a8f0e02083493d8583153a5aa454a42258b0208365488a5f250e5f342e38aa0815702ac5498a96815702ac2b98aa281572a44a218d43153d004618d815f054e0ac43fa87a10f96004451f406d80da5f3405586d9044902ae106806d2f9a077ca0d89dd128a0dbc112406d841a525c0f281df01be01b41cb80ab2f9a15bc87490b920663d3c5ec8f1d0612097484040ab841a01b41cb949703ca077c0e080ab035e06dc81490411e4a3dec16d8309202d02ae0ef8eb1072e07940e081ad1d0e3ba476a8e9505b60c2475f406d81560834a4b806d03be506c0f197cd044a0e6c17282ff1db606bc81742ff82ea0bfc82381af1de50bfe06f8a2f0a521c5417f83c906da0dbc5cd8ba7177e27542c0865a85ff0bfc7588ee91d420d2418d8c6485ff06bc2b7904882eb17140ba4225af9a037c21f40ab841a05fca4b806d03be506c0f181e501be0704be6820b044a02ac20f93091dda006c2c082c90ade336c4948c590946272c1b78842844b0ce41cb958f124902ae106820b2f9a01b406f817f1fea525c0f281df03820bfc04482e91aae15fc285856f0986117c22e910d1d72138c09d8025250a02ac019940320d2089217fc0df041a249420b975303ae078c20d820b00da05fc7fa81e503be4adc87d847d004a0bfc119830d2a3241a43f185ef0b090bfea4b84e1083643ec20b8025283600a417f97a10dbe3b9c8248349035e1f6456146df9a3220ac5f68c1680db08340ef941b03c60cf41cd820705d201b439687331b2e546427192c70466008c2a88e4e80db0cf41cd82e505d20b54105820710aa1d2431687c10c361894776802304660c345e8806d0db234643db896f127e498c4dd46d986da0da44b246d3a992277a106c6d101bf0834a9c80de8da350cc100437786ee1c4a364c567085e119c2b3842f0cee1a447da92eb2a6e0414b27854f04221d3a101c36d04051526383833d28521cb42a4863a87af03b423783d68d871b9c99746b9b0ca61a2166cc0f05991ace2d085688d47563c252419197de2f740c88b5a8d43098484146958a9a15a233ac6870d8519a61b58b248cc7294ca03465d8ce63cd497586271c9d151e2a387b90b1d19663bd8bba8ad315a432846539cee017a328c5a30015192e1c8835c800b0014350450f800a143a1dec00507790a4e00282928c93001479c4001800a00020a6c0050299080600282008c8b00146474507800a141a31ac0050ef1112e002844a8c0300145fb45fd800a4b622f1c00521310f0e00283c28b9f0014ac34107800a041a2e6c0052615) (ReplayFast.packedGroup 6 0x168c000801100810006004905502ca3f8c08d8001002307040b28fe30fd6057c27881450f521f543f8832b04a60214040808903ca14247a390c100224cac13a8eed20fe424415882188003002482a81651fc6046c2d187eb0656094c0e08e1f048e43341cd944b00221c4429480011555091e004905502ca3f8c08d85a30fd6094c04481c129ba1c44008cfe302be0cac860944b2bee1d2a004c2470022002422a90ce8013126c7a380e9000e1fac0b48247002206143f882530b46432c004804109e21a7c8678f1108b6101427087148013432c21d82530b26433c866845b218a100427080091f311c5642890cd295214d234fc4f101d24b4c414449baa12091a202c45508b6432c74b90c4848f004421d81850fd6070476a824720aa3c640b487811279091e0f28ed500221fc43f5825303823d1c123905502ca3f8c0af811b080a35dc3d38824880b05947f1815f01ce02140408089080a432c2048401080e434486290cd1dda424418e961d08da1c52202c405218a113c86744058fce1dea123cf47000e3b54008843b0fe21fac1298085038205a41238e2512da11b424d90cb0cee26348e190c5080a100c86889f1219900463f887eb010202240e085a30fea3d1c008869f0902130a34fd05502d2061412980812196209c06090551daa3c6434f48298a3a3f8a008c7f51e8e001c0b28fe302360044a4b8ed480231fac4148011219520a607380370fd605947f1815f04a6070441387670f422092413c401104d1fd63f887eb04a607042d1948d090a3b54865803721c21fd482a81651fc64304025815f02361d2c3d3963d248a209e8628407219e137c86647f58fe2168c24290cb291a3b5412981eb1fc61d74b1a47f1838243243f887f52052209c82a87eb02ca3f8c08d882b0f4e1e444148ed5219e2624c368f472c6e432a414d0cf0fea40a401b87eb2192209c82a81651fc6046c41587a702be1fc404080890b4620a487080e7098612247a34829809e094c92283fd105120ae0b28fe303822092413c7f52192013c3f58253038205a44138ed5262200dc077882b29d6432a415c1c10112020412987eb21921fc43fa9029104e3b5498890cf10563d1c2d1966c905703bc01b8169106220ac865483187f61a7a415c04f0b46130c23694ab0f1e1ddc3bf882987f2433426f90c4904f1fc404080c08feb433c3fa87f121920204a61882703be4152413cfe30fd60cac0e0944b104e13dc86684e11f324e8cad248278fd63f8c0af832b04a64304a258e8b12c1201e27090cc8feb05943f5832b258241523f8d0cf2192013c3f5825303821fd476a8037100e41540b28fe302be1fc486590e107f649140ef87a72052046c412c74b21811fc63f5880720aa05947f1815f0fea3b5421d90c9089e43143f880e703ca3d1a403c7f51daa10ec86487eb04a605a407788072196113c4f590c4900f432402781c107f625b4a7f90290f16201cafa880d83d23d1a403c1e90bfd1fd621d90c90fd6115422d90cb218a201c3fa9054900f43243f581651fc6057c3f881e525d91fe60f285fe8feb05a407b87f184a627aa3f5c339216d1fa676a9055274606d424fc30721750ca60f49028802300440e98ed4802302142d180112681077624484a68023127c0b28fe302be0214044810b0382077486882751dda41fc848831d002240a408d81430f521ff44ae8f9909ca433a008c1c102ca00447f141dd838200dc195825302ca0ca481481dd1e8e039c75981651fc6012c27192cd21990ca60e080ad02ca3f8c860811b030a333c3a590cd0f46138c3cb8f990652532a24fc32b04a605947f190c50fce434420287e903821fac3f89029093e43048f090cf09c24caa3f8c03702ca3f8c0af832b00961fc23f5c405006e05947f1815f0656094c02590cf0fd640a43f8c1dd1e8e512c07395c48fd707040b28fe302360cac7f190c12896333cad290cd09c23e623f4c0850b464d023f3c0850b464d04042808902163bb484881651fc607043f3811b205200460ee8f47002243023f3c1c102ca3f8c042808902163bb4848831d02be094c745814282cb168c0b290cb0216286224fc32903a761b486741658b4628643f38f990fd60e4c85b816521821f648148497007205c42d1808301fa040c10587e91e8e3efc76a832903a652fc5358a67087610f424f90c5016e202434883e90bba4eb23f5c1e30736387c18247e988da17fcb22851d30811f9e0f194208fbb107477645a3a19e1f742d18fe300a614942d285688fb3048c0ed93e28b47433c3ec85a321951f663f490cd080e1f9c7a387d920aa071c86785910ad2015c86484f71052347a3f4c5a1219d1f9e3ec90cf00a21aca3eec5a121991f662d290ce8fa712049d947cb8f8a1e5ca6547bd83de0e7a3dcc0e903f51ed6a328a8c8ef7101486841c7838e4ea23bcd5091da91d7620383fb0802433486490c509221c5628493b2838f4b0498281232052071c860416382ba058c7f194211f311bf6a848f468d2f044ca6997dc8c5f09ec6cd462d8d2e4874165921b203515ae10982110115082635685b481a71d742ba875d10aa1c5437e862d0c5e181c25d80d30ad6213c232854d097612343bc820900151de648088f3121e174c47b475d90aa1c54427875d0e0e163c246c6770d2212344ad475d8ef21534265875c8ef3)))) (q (q (ReplayFast.packedGroup 6 0x3d1c00b90cb002241540218ed501de00549598001219a02ac7f1815d0382168c08d81a7127a10ec24290c901333544ae44017808600549598001219a02ac7f1802b1e8e004482a81c1002e40a4438812d09e213dcad590c8802f00ac406401580563d1c00a80990f8a0004866801120aa02ac7f1815d0382433cac990cb01ee58ea00ac7c5002241540158f471daa03bc00a81e91e310056008905501563f8c0ae81c103f50006008905501563f8c0ae802b1e8e07040f4813f0f8a000476a8f19237900060158f470022415400b90cb01563f8c0f49029023607040ae813f0f46050ca25818121821a9c84887c50eba03dc025800101f64b546d1841721a2431401e877304c241fc00a81fa827f433c270879700563d1c008905503d240a49658f98808700ac37e4017802241540558fe300563d1c00081c1002e05ec0c08f99216e430402187a10f8641c43bc40ab805607ac7a3402b805640a4055801120aa433c2708f99027e03a40e081ed09e21e74a0f8fe283db02ac015902903da3df47f141ed8156004482a90cf09c23e64089813f01d20704a3740ab80220e7c05584f1005640a40f38fe300224154866816b027e03a40e081fb268a1f0ca2587a1060e22247cc40ab805640a40089055219e07b486596791daa023c866816b027e070479690c1027e030c00085a308da16149a480ab24f60ac4127909083db004482a90cd027e03a40e085a30b26101c8dd84f1008104fe0159029027e079c7f1413f8022415486785a3027e42dc0f690cd09c23e640d990bb067a00fa0f6c02b2052004482a90cf027e42dc3f496792196057407481c10b46164c2038b6b09e21b8209fc01120aa0574867802b205203a402485a3027e07b427090cd045a432cb3c8ed5036a42ec18583e919c252cc11ec4e5218908b60ae81c10b26101c5b584f125a205220f6c13f03823e6405495a6827f0cac09f944a80c713c4703402b80c600ac1548185018600440008e1f218207b41589091045a047cbb89839049d08b600883a080c70614008905501d207047cc8d9500c61e5c3e292e880c73e6400892cb20a900ae0c2801120aa03a40e084d10f161f0c031801120aa13443c787a5045a3f8c4b484f1023600ac3c587c30b4608f485b950d2176091c8678b6b007e1384120424780224154268878b0f8608b47f181c102ba1ee211ec1c100224154268822d1fc605743c587c301d208f40fd4241802241540e090cd2b9243242c990cb2aba5a5211ec01120aa06a424f422d845a004482a84d10f161f0c07481c10b463b6411e90b702d254340fd90bb219e00fc270872e847b3b6408f8e1f05fa5dc428b81c8845b004482a84d10f161f0c0c280e9045900ae06182c92122004482a84d10f1e06140748049005641fc01d8255047a0a9c8678f19035242ec18390b730da05a48658777080e201a11ec78b0f8606140089055045b0704031cf991b2a4ba2015c01120aa13443c587c301d2070400a802b25d23e62015c01120aa13443c587c306120c2c85b950d217500560c2801120aa3c440d4830b217500460e081651fc6077c0f290291e8e430408d801121220ac419080150f1e1e943e8874b2b4e280c85b8f99061241fa00ac1c102ca3f8c0f281df2052430400a8011212200ac866817f1e8e0ac416484f1012a00042d18e8913fe033c07292ed1daa44bc86590c9083661c41ea961b2032260a015c3211e8e0ac4278816109ee1a9c86487a90f4e1f543c88e8900c64bb412090cb0bce5a52008c01509e205947f181df2052046c0f28f47009600040e08055002208f40188217045a0874763907f07ea00ec86484f7219a00ac492423d80aa00044928011055200540b28fe303be40a40f28f47009600040e083f7047a433427b90c9081e104c20690cb21a24314976803d1d121e3cb41968d216e0984136907f26520b3a11ec1e50002077c8148f472182106c20b84112196431486483a72c2e4802015c0950836105c86590c52c6e0e9c9b34011802243340bf8055218207947a381df2052000412785e704162494897841b082e432486590c5074e4802008c1df205207947a3809502ca3f8c08d90c10002070401587a70f661d2c85b82490052082c1c990bb23420044369402b802a13c40b28fe309ee432410c90d103ca000411e840f21964bb4015423d80aa249210cc4131a2e17dc362401583be40a40f28f47012a05947f1811b2182070410c90cd0bc21e9c3c8801521964bb4b1b95db1d1203248649091055211b4a2281df205207040b28fe30236086486685e10f4e1e440f28f47002a432c97690c1012a576c8488e8905524344015d5c1299241fa00ac1c102ca3f8c0ef90290236086486685e10f4e208c0f28f47012a012c000823d07ee107420a840f218a432401e83a7005600542f390ad042e093211ec10b038205947f181df2052046c10c90cd02c243040f28f470002081c492823d21220b24158832111be062c1c7421982ca3f8c0ef90c103ca3d1c00081c102fe091c202810b043110160e081df03ca091c000840500ae2492202c1e521964bb40b28fe303be3d1c0e090c919761fe41fd94d909c63e62123c41b082e104465d4219847a022c84882c9056261da008c1af1da9002610e961080031fac19583a10002077c8144001801241540b28fe30236) (q (ReplayFast.packedGroup 6 0x9b6123890f00ae22e43468903138a1b9caa088f684ab0704910824d80a21c92123cfff1202238c121822504762154aa188f7048e15ec2bb88d328ee23ca123c8f7120601c402a807511f2156429490ae84871a3c7ff805100e60b949bd4241818a000a11ed3af0e8508b6381872a825304a49ce819883db4ff43a041e9812e0f420e9c7911d11071e2d286b28367201445f9260836303f408484b70d2202040418f6507d628d20b2c4330321058e83291952081052607e8d5a827f132c68e412d8c8a1702093c4cb2f8d032e1c58aac817b4f8ca4a870b024d02c605e8b8714d602c41b98b5101962cbc8cb803e816302f45c38b4114d62c6c058868f124604ac59780cb16a24cd444f94832a8650341008283245e594468c90e311ea02cc5b0412ba32e1f8c17297bf04021c2419c833b245e13a2065c0bd170e2d045358b1b01620aa48b6926d116a032c303812b05aa49ec2a7412b817a2e1c5358b1b01621a3c44d86b1170a19cc97b8b7e819702f45c38b4114d62c6c058916d100a49ac97f927b170102f605e8b5102561d1c0968b850196504c59740cb963629ac1b786e701964daa096c0bd2a722d42095d7cd16362e143378a6b06de04b45bf812b123d04b605e8b51027e04b45bb413f8e0e132c1f8412d8e622e12095ca6b258e01f4a8e83b5044e23fc5b040fb86e60bc49b440cb915244a421b8b40817b2c6cbe68b8514d60da45a096a524da22d4a4e40b7867a06947a1839a81630dbcbe68b8481570104535402b83aa1fba00ac2f5061d00467d9813080072704743801104863ccc0018f4b00a63c6c00a83071e0a291c08981b128dd00560298f1b00223ccc74380551e7e3d440da88e306423d5a008ce8700063d2c02a80111e0a0c241838f371ea20a741cb80010592456449c401180063d2c02a8393072e3d4400082c9036e456446f400380063c140298f1b002a015431b92e502be3cfc12c8e8a800702ac00a805500a618dc79f82591e36057c02b8f5b00de007c00380bd005610ec05887a91036051c0a48003002607043ba83b900223d6479996291e0102c602a80530c6e3cfc12c8f1b02be570a055c05500a618dc79f82591e36015c7ad80071d0e00dc0158ce311c602c449f402b87f20ff47ac84e31ec100560298f1b00ae3d6c27b8f6109e2015479f807100ea005401587fb01961c442ac85a11ec500ae02b8f5b1eba0fec02a80530c6e232478d84f71ec23cfc12c815f000e22949228f330b52268c24e84a113363fa44cb401580aa014c78d80571eb613dc7b084f11e7e01c42d398710e22032c3fb879728e23c142708f62802305dc08182150ace3d8a002d5090c810006002905502ca3f8c0088001205207448604001800a4154000819d002a504c4fe4015800a41540b28fe300223d1c0ea90c08023001482a81651fc600448668161009600042d1802b1f3205dc8fa8d5b26823b5407290cb006e101c00a90bb072642dca25830b052d00562d18001000a41540158f9923ea3b541b38015035e11d481440158b460004002905500563e648fa8ed51ab603f47a3808f002243340bb93412196101c01b81651fc605845359389016e433c18490b71f46099c10e90d1002a1e349599601047900ae00290550b46000400890cd02ca3f8c01590bb01563b540db8a6b025e2364b1c852914e102ae0158001000a41542d18ecd073500ae002905502ca3f8c0898393216e4304054874a802b023caec89ff21920aa468b4011800a41540b28fe30002168c0bf90cf002242dc9a08215219603f40818f471daa13847cc811321821d2c3d38791015657d2008c5a30002001482a90cf09c23e640bf81651fc648bc76683931daa42ec0db833d2531001600a9029000a4334000801129b63f8a008c005219a433c2708f9900563b540778011038e010e3e592e8805754248678f47002a40a400290cd03de000470f96792196523c095812900860e8c055802b0e4e0722055c0010b4611b4b3885fe8087005481480010b46523c0958477005611b4787402b802a40a4b3c90cb000a43342d181c709be4314200879d1fc613847cc80e9276213c428494d92191004600a9029000a433486784e100224e8a00ac02b01de03a400a402ba19e001486684e1038e42547cc40158dfa3b52002c7bd002a00040b181c70b4600140158ed501de010c535942114e214a47f180ab02920c1ca2540ab8002058c0e38d5080873e640028015038e00042d18a6b14e214a453484cb11b23f8c28f8043259616dc814404380563b5407780150002058c0e39604800b0014015c015038e00042d18a6b0b26074c86540059daa03bc00280010b46071c00a8a6b219e164c86585251c3e00ac53489150e0e4c34265830508e213ac291844f09020fba015c0150002071c2d18a6b0b26432c81484f100563e64a108fe309ee432424085868057071c00085a325961e543c5858708da1224a558f46800b005429281c70002168c70f8a6b08ee06742c9812b2c8e0d648658f8b0009005629281ef0002168c00a8ed51e321fa40da90bb007e598423b4015a19e168c00890291e2206a485d803f30da432c26d8014802f17c424794e4802b0004a108fe3038e168c2c9812d22aa13c42c4870307e1004600085a3291e48dc0958f99036642ec23b803e800300ac7a383290056) (ReplayFast.packedGroup 6 0xc09441c78006071a206c0030c851016001854a8017000c00543f9800615aa1f4c00308f50f1600185488783000c32e41978006065a1c7c0030d650e06001856886d3000c34a419f8006067a057c003015d0d660018c40866f000c93942ff8006375a16cc00319a90b5e00189248557000c30042a3800630ca14ec0032f19033600180cc852f000cafc428380063c5213ac003253509b600185de84ab000c151424d8006140a123c0030f81090e00189068483000cb0d401b8006006a11bc00312fd0766001863a8337000c83e419580063dfa059c0031e89029e001924c813b000c8ea408b80063caa03ac0031cc501ce0018e5c80e3000c440406f8006393a02bc0031be900ce001803280ab000c04540538006261200fc373003d014642a803e803f007c001868f05e219dc39b80510b021c2c7628f3d09a6110c0cd405180061a3cbd2895b0cee1ac435a841d10aa1cdc3f1927b2906556c36a94e508864d7c02895e1078a00cc0ca8f0e80a3000c20e82f10cee0c3c18682752c3257e431888d5027208bc019810708860a44846401f80061a3c44f9483014e49ec42a933f003e29640ef819f073a0efc871401f8006029c99f82f10cee2564175801f0676144435789ab1219007e178830f073a356c2d585a5003d011e24686488047194c9ed40218316171200fd3c92ca253ea001c02303b2011c00185a90b4a007c1ac8920803f008c0ec85a500a2014ca3f400380de07640388047046e008c04e80570042007c028805300e601d400185710b56066c7e18913123a24c448b838904d9011e1208023808e01c403781d9042a02740ef824300da3ed42c28047046e008c02b95b71a7a0274059805506da3af202ac05513c6101412a90aa8487011c01f8243013a02cc39d856f1f6a0fa2121c07100de07641ca8393042a077c02a805100a63c2a0ecc243008e0764037807100e601d45d883730da1090e0ec801f0042066c120c0df008d076602880532f0e01c4039806f00ea02740ec883d12610766bc3824d122e02cc023805112220dbca4f88a9225249c421b89192caa244a0a6c3672411027642a809d1ffe02cc023807100de014c0a6803f042a62940ef82430b060a0c12381d904aa2b0c4e3983513850766023805500a60db4177818b1f76511a04ecfff008e015c010801f0ae615dc2bd819b013a07644958921123a24641ea818b2085076600f80210af6066c14b409d803e00842bd819b0aee15cc3478fff01661cec0378053053a076442a875f0dae02741b291a1048216942d594fa83b3245c4958921123a076448941ff96d602c20ccc68f059502cebe68051033259544c5805500a602cc0ff8fff0fc60bfc4db870b143a0a0c1e0892e8507011c0298d3d0af6077c0a641ff816629444b2806f003e468402881992caa262c02b802314b61a2469e8373030a26dc1c481ff05fe56dc5138a1c83ff0a0402a8ec3213a0a647cb40b392ca011c037801f234201440cc96551316015c02a8053117221545248a5b136e0bfc0ff892f2ee6282c7da89f5016639f474c81cf24423a920ffcd3d067a077ca1b4199808e015c11b81990e225f3445c88cd13ba262c524828712ca1b6442a89b705fe4afc15587b714b65e0c1c787ed05b20b5c402815f066e49ac3fd8a5703fe11fa0ccd7cd12ca008400f81a12f9a066411b898b13ba011cbc3820f007e01b47da89b707f2282c1bd828314b5066611b898b008e007c4ee8369050e00840288199125e061c1c08351100a1f6c20689f51f6a282c0628f1e881b011c037801f2342015402880b32dda39e41568ea4880b25d41c4899287f326dc4ee813514a10fd68bb875287df1be4b9743e9936a1612123cfff0b06091a1c7c9dd1006292215ad0a1063a435a120cfff0482247449589131222246c49086830b760a043388c1284833ffc1208a491416287417f947684833ffc12089ef056a25244f2838f12ee19bc37242418cda09041f783e912f227ec3658a8487d316ec336868318260fa4bb6899e87df01440298a05142e26b44c181410d1603146ba8c12848309044bc828112990906028824107d325ec9a78986871f080c48d8141132d0d6602b8053124d0bfe17f898a86530c8468795da85ff292411d89b6853b35ec4c78440852f01440298fc2850708dc4c5805700aa3ffcaa18a49143a26dc1ea886e84db442c237910684ab2b0c4c9823b12e9091e4d88c85133e266c4d682ff134508de02a80512eb1011e02397cd121508963438720808f091c462805700aa011c028805304aa0a0c48088b90d1a366448189c511c623dc13685910b5616a4001820f11a605044f9965520023f6c802852d0a5e089411b846f01da34e2141c247121e1a0412a828311e63ed44778297185223da14bc07100de15c42bf821485070a5c47b89b505050a5e2368247121e13c414e83290b09095612a88d304da15d42bc88f7052e23ca194c90301a64834477429d848e243c9a785d311de181c304926f11f90a5e123890f0d0e1be402b8055052e2404bd088b90d1a1814303861512061b5c47e86e7254a199ca9f83672a350a5e4718247121e1d3446f920d2f5623ba136c283136a09b4123858484db091c487826d1202496445d8fb5200623ba141c73b048e243c136890124b222ec3b489d11f6a23cc905866f11b5))) (q (ReplayFast.packedGroup 6 0x2c4065806501c603f46ad82152f12620c0ac81dd1dc60bd402581ab1d1e3b5c7728039035a101c7d083951d9e098c07c83c91e0506ae0258037035e06ac0798fa11f523e6c1ca84071f2a4a7413183c9828214e217acf6d03563a7a0d4c1a9016254249f8922f173e05c47e141a9816254240d4883d015605546848156835350848fa883c829302c4032803f05ea506c1448149030e331462e81411fde06bc0d681a91d3e3db48fa8fca8293019401f90310792542475581b5036e40340a48f768793019401f82f50512038a065c73901950dde9f8922f02e258cc9f142f58162019401f97cd05ea50849779421283602c46ad80fd145e3d3217ac065007e506cbe684cb01560ddc07e9883272e28bc7d040ab8162019405582f506ee5f3441e850d0a2e3aec4de4377807e017a17ac0ab108a0192071cfc3016102ae05880ab0a3e3f0a055cd3d2a861c7c26580b101560724065d05b1b8102ae05882f527c63f0a032c06501560a9a032c0cb157e019457d97cd08fe465c9aa8a2f044d02ae0328afb015649ec57a40ab81962afc0328afb155a02acbe6837715ce15f40718ada86ef0df451783c88197019457d8aad015607043f186d70e121c2c57a8ae702820dcca0996bd28064894153406581560ddc065874700ca2afc23f9413054e127c4a389a6893f2ab457a823b093d0dde3a884d3015501961a280650e2202ac1c281c108fe13a457386f90eae22ec8a5876920ae2a0a055c0ab286202c4055857f15b610a42bf8adb08722bec23f8747254a22ec1bb8abf0d0e251c57a8a830b762214bfe449f88fe1d1c3738c3d19a622ec30386090ed24d5c24f44e98e8e1c1c42784cb0fca4c3448a94390686181c57a844d2529134e0e084d1867a4c342c444a18e0a186c396449f97862b3a24ec56f09dd126e33d82cc891f2b8ca348b0688ff5f3457c431795924bdc45786eb0b72131c6e38ab685431b9c15092550c0e08f437985290e3a1cf445788b3149649d418b82da85431b9c44e92030ed24a0c924423d8cda199c56b926f1605089e03c822715122acc33782850e8622c4454917d2822068c2c1927b15c25c5458242278dce1d04454917d044e02ac55694111505089e459876d115245f445788610dce1bcc29492550e3a181c195847f054e45b453c866f044e1adc24b823c844f181c37382d5054249ec1138ab12c861824557447f85ca4a2c8a086b680f32af403c8af12f9a2bbc555849b15da1b9c2478a810cde0a149b592671162068c2c187e315b21c2423f449b80f22154578448faf9a2bbcb318abc88ff5c545754079af9a2bbc55e847f15d21bac5408079155511fe55e847f0c4a2b7a23fc67308fe1dac153447fa4c62a0223dca59033d11de2d8838088e312ec0698f5f2f49046608c81150ac50be626782f903910b3621784cc83d307a455e40d583b212dc06a82e723660b321dbc129054d0c5e18b9242825311dc23883b7184a04a417d8c230a521c442cc81ef040111c609486e710ca1da48f28b9a876f0beca9382a70b221c4c59383e914750bee23b82fb2a8630ba17dc129054e170c59382fb184e199c905857f18410bee15382fb2a2a1dc217dc129254a49646109737158504a661583b718460bec616847b115244a49188129185e458423842fb8e6a1d2422e82fb261911ee1db8c23185647c4bf68c2688e34964ab48c20876f11dc1538c2b025230bc37c8765293e2e6a094c471184215f42388c2118461c0ca918c2708f65dec09483b7183d11ee6118471184211ec60f9523184e5f341dbc3b7185911ee30d85830d361cdc33b842f0b9e256c324850f113111c62388c250af615cc5938c2328aa181c30d8a0d158511debe68c2c88e3164423687032a46309cbe68c2d0cce1bac23885812a7a308a238c5870a8250a2150c36b050a0a82220cc0f066e493a208c7050e590916346861f048a5072136c2eb03b108b60d18a7508220a9cbe68a73045a22a4894826c88235f3453981a314ea08b44548a5d22fa29849f6941314c509b621b8a60845b10440d1822d14e2151c79185890e0e09b2116c6e7045910ce2208914882347c453641a3834615f453497cd14e610442198a1514c910ce0d1857d0aee5f34219860722d2424a208c367034615f4534857701625f34539841114ca10cc303844322d229c2221c6e7175d10cebbd81a28823068c2be8a692f9a29cc998921111661044a028a710e064a22208c1a30afa29a4be68a732662216c935866d0aee298405886071b0629c48cb833d054e46bc97f901914dd068ebe68a730346298c2e38a610346298c17797cd14e6110c53886e7086629a4208860714ce49ec537868309e622bc9b58a5c8347007c0d14443886629a42088a672f9a29cc925860710b6484493588b3114247c4537861714d910cebe68a730e16299c8c882a707ce29720d1c4110c0e299cbe68a730e6e233c4688a65086629a42b980b10ade4b7c8018b5503461ab4bb795032682227400080e520ee05ac2208a710dce14c47b9871a8883132c9868471137910ce2198a712f9a29cc9a686eb2a4629b2219d7cd1f9910463f18a670e061c2c3848a7114d229bc1ea841114ca49bc53695e91082447429483b1038e02c2208d7cd14e61c0c53886e70e164d34534422da87a2972094c22d0e5a2784057889a8007) (q (ReplayFast.packedGroup 6 0x3bc07490bb1dc23d44a46958b088e115c15f407ba6fa40d2027d86d26f900ee2d790fc805f00ec0f189990076078c017804f1dc2039c07980f11ea243d485d8489058a16ac77f858a805f00bc770804f807601ec87e402f815a435c87c816d018e02ac81a803b02e2078c02790f30a3a05a4b228967005e04447d294c521ea06d421e90ef03fa016cad0404f815a435c87c816d07fa00dc0278115248a1e6c06390350076078ca6394211f4904560639035012202ac05690d7007605c4131826700b642ec87f8067032a43d2063c7d9007502b601d81e31c7e0c12055c03b03c650847d290351ace4df403dc103137d019e3c490ee8077417c0f8803b00ce02b487c9323073a0ae481a90ed1cca02ac732816b1ea202540e690bb04ee043403d80c705520ac4b4790a0815b02b40f58998815b1e7481a905f1ea207143ce903520be05bc87e909509c23e92055c1eb0459019e03380ab03822662055c0670f3a40d40558fa5022a417c0b781f1259d02ae01d955e80cf07c408f405ba1ae097c0f3403ba0be05bc0f884f10a1a147487c90f302d6013c1fe803b1f4a00e405581731dc202b4033805a83cf087c84140ada1f20ff4027905f02d64c8c0f3905f21f24c8c86b8fa502d60004056826313b24d7c3cd94c72069079e86b8fa5007243e435690ff2e92099ca3c41738156435c01d8fa50072143487c851d21e60ff4027905f02d613c40b781f102e64c8cabb90fd1ea259e481a8115038a3dcc85d86ad2e92059a0b9cfa521f20ff482f84f12b7e46ec08881150382523c81a40ab9c7e0c14055850d21f2147487983fd20be05ac278816f03e238fc0e081e703d640d48768f51237643f404a932308aa07341e190ba815705cc01d8fa50a1a43e428e90f307fa013c82f816b09e205bc0f8822f0382079c0f5903521da3d447df91bb022a073499190bb0156065487790ff002239043078166845f14340f8905f045e4c8c9c29035045a07149c18f51004e5892117c1f10a1a047e87e838100c900ee28b851f1c7e417c0b7803b023e088617e81c883f74c8cc3690fc807738fc01d85e3210505be07b80ef01d243d477095771ea1047e0b7811f029e435c28690f90a3a43cc1fe804f20be05ac27881f1038246ec7b9932321760654923826721fd07c682f8e3f03e250840f381eb271e19040038f5121f203a40b590fd09ca088426d90ef007a07ec117851f10a2178c0e4924521060bf412f90d683f7557c0f8c05f1c6a079ca404169880e07c4a6290f4815b3d4482f90d7000207ec0e081c5145a40d405690a1055a048c8df90f9006e001c131905f02d203d4961895721e502b609191bf21f2417c000808f015a00dc13180f5258643cc3bf8783016a0ea4b4f906a83f7023c056800102d203d40fd80c70f8a0aa415692b3214202d4a6483a880d7058427b90ef21fe0ffc01b804b05a242ec19989552aca204c407881f29ee28242f385e90c1a11b485082ff00d50cce02590ff21de13dc0b082d1217614941ff80370666207c42585372e92183c3b380ef072e417a199c2d121760ffc01b94f71412179c2f486090c1611b4850947905ff567c0738f5085a30ffc01b80f104ca1dcc3b394790f9e207c4aa860929ed05660ac815f00aa0ce486b42bb81ee03a487e90f52b2a3d42117d0fd09e243e4110853530da4c8a110c40730da43d210fd0d704b2099c85091b521fd07f602780072b5643ca0f9c5d9188d07c61fe840321e60eac87741b593ce531a03fc3392e0e0c3202bc42f079e49bc91981b500ae1b6c275971d095e1894a8481f12c964684284853280af015c03f83cf2e3a4f3421840b999b20a9a02bc3cf0cf649bcaab81f322a608bc02b8627079e19ec937955703e65c6c0da923300aa02e417f872903e107ce20e84b100a9015e33d83cf2aae49bcb8d80570c4e2e7a02bd26f0c4e0f3c33d971b22a608bc0da9557246649bc02a985301720bfc02b81f10e46156c1d141f18cf65c6ca84842f1f3a0b420dac67b079e555c1e5971d027a0b64c2988088357087c62341a98a260f420d3c453292d055e0e081dc82935724a7784f729ed038e29a81fd09e207fa065c3ab090653f4b0885f704420ebc16540ab84ee1054086807a810b09e405340738b5e620a024c26b00e500b605881490e22069c01680491f7a012c04291f51ab63d0c75580e5021603f48118037208a02ac78b8161080e032c278853904c60cf481540cba2d20522055cd5b01fa13844e7408582920214a8480ab22d102160d380491f7a3ddc0ad8039009600b40a4871100ca3aac0db9031207e0e4c1ca902b2046098c078808501fa620c81e8733019640e4071901d063a47142038403207640dc227848481c74c348d940cb82b600e402583fd1c2102160718049829200b405880cb079100b60d381490e2202c40658065201a07cc0f881a928423ddc75a90630072542478f804901562664199952d02aa055c15d845b010a01fc0168027206e18d499f8403238e408c628929e83530194058900d03e207cc38880cb107a3ef4a848eab1d6a00dc0da9031207e0c1c5c181ab03520fdc0ee84e120e6101c83a41ab84be0c2c80a41a9809647140a0853909c241d20d3c0b1035601940d48eb5284241940e181a71d3d06ae0d481490162032c0d583c982e211320d5d22f0e22) (ReplayFast.packedGroup 6 0x581c47d809b2d8251c40d088ed0f2a0f7c141878b03021c9c0228ff521e505260ce93ef0b1105160178ff300263e9482f80f70226056c0719607023f072c87640e380260326a8488fa813300e49f0407181e603b477095091ea1018e0178ff300263e94089815b09e214240a290f30f4e0fec1eb4049883601240279035005e3fcc0098fa500e2417c0bf810b042a070494c806321d901c6024903521fa61b477080131f4a35a421d8d2a80c71c4420d810b02fe01540298253005e3fcc0098fa502b6435c992831b2bed013e81a80131f4a013c6b3405d9dc259e487e4049af9a4d7c017988720be28b402490fc808700bc7f9801300863e92024c0131f4a59e42b78ee1087628dca534013802600ac0319034805700bc7f9802b00630744876402b805e3fcc08d8013005643d4085803500620174af8841b02b2014c0a1804907350176009802b21ea042c01a8177005e3fcc87c95c921e616ac20796950902130c33b82a2809300ac87a8013005e3fcc20d80af00920ad2018c7a90ffa00c487c8013005643d4085817708360154129802f1fe6056401a95f10e22014c86b8335063643b2018c013005643d408580311ea2045487e4031805e3fcc08d8013005643d404a803100ba039c0758ee1217601c40d390ee80e300ac87a801302ee065487f87a90ffa1e8c0178ff30132428406490f3081e01c486b831d2d2503262f481488133004c01590f5021605dc0178ff3009638fc999826b081e43cc1d381490ec6179c10b824b05860af41d99696806302540178ff302c21e9c3c887a30236004c01590f5021605dc0258e89055200c485d819521fe5704841827100aa105420790ef21e600f41d3814904b61d8c2f390a1042e092a018c02f1fe605843c88013005643d408581770096575c85087dd21fe102c13294b31aee43bc8f58ee0805700d404c9035005603940098109000203f47a881031dc200dc9bf90f9080e0324236808308de43cc1f68031005e3fcc0e7808101c63a24aeb82a901eb092485040e3802600ac0818ee1006a026481a80e50212000407e8f51006e4dfc87c8407019211b423790f3276643bc21e808307da0e943c7881711ad03260178ff3039e046caea878f0f4a5a34ae4826504ae43cc048d0ff23664282015d37f002643f408f90f9080e00bc7f9804b0056058407a8ee129fe1e843c5894f102a03cc04c9035012243f408d80350026073c06496370bc2050c23690f309ea4ecc0b480e302d643ba07ac02b002643f487c8407005e3fcc0b08099206a046c01a804b09ca43bc01e95091ea2073c04a80ed01ea287c3b3877521e61e9c3c588150bc2050c06484f502d2038c0b5d0ff0a5243b43098611063e172caf24169802605dc0178ff30826366c3cc8eed04f231f486b402ba1fa43e404c9035002605dc0178ff304a61394877802b21fe366c87980f5023f3d4408ac1e51aa900ae133802b21ad03d60e784d481df1a8487f40e3838e01046aa40998026018e0ef8474806b00d423a801303be00d60098063206a038c879851b0a2a00bc7f9811b006a43bc9bf90f908060584278801302ee38fc04c85e30bc20de484187a70f560bf442990d70a6e534cba480e51b3609e41cd40e3a06a00d487783a7005e3fcc08d937f21f2100c0b084f1002602642f08d1f02921e8c3d387ab0f9e208c42988d70776282429b843b0c1211b424c90ff21ea042cbb74099802600bc7f981c1039e356c07e8f5080c7169487e401380264dfc87c4013802643bc01ac4e521f9004e292905f018e004c0178ff302ba100c01a90bb020a018c04c90d702f2038c317823721e64c8c27b83a71c2e56b481a843b2985038e87f802b84c200aa04cc013020a38fc133825f04b243fc84190a1043a17cc28c906a806b417c07a806304c600d486b40638a4a004c08a81fb005e3fcc82f815d009652cc42887c9080600f40f080e321e607044a58a2c806b0974015c3092105004e0178ff320be057477080ef21fa138427290f921de100c0099323005640d4320811b0386018c08f8035013243ca01ac0012d2a00d4132825721fe17dc8504035805e00d47f9411f80c643f42708013264643e427290ef0806417c77080ef022a00bc7f9815d0096043408f84f721e6120420786ad07da0a7426190ff074a435c21d82672501047e0318ee1005640d4048905f005e3fcc0e1811b0c8225a43d187af03260d1403c40639dc200ac81a905f005e3fcc0e1864101de0574031402ba1fa1384009932309ca43bc87c8ee1022a00bc7f9905f02ba38fc09089e91ea228b4047811f005605a487681cd21760434356806b21e6103c1bc888d098619dc35283db06b61412015c02f1fe60574015411f805e3fcc2409653023d00ae0178ff30b0a43b45f2927b2d2a43cc03586ad30c2000401590a082d343f427081151c7e05a4879837905fa4c341004169805e0f4ca1787070401047e23684812bea1e4c8794013822a00bc009843b023e27a40328a2d00da02c208fc1150c820192009d0fd1dc200bc7f9905f02ba004cb8690348027138487c84e521de100c08a802f1fe6417c0ae89e900ca28b40ff84f1002656b208ac38f21f904463e990ee8027004c68f40ab81ee02ac87a40c781de0aec77040ad8bd24282055c0ef01d202ac7708f51095a5232055ce3f01ea))))) (q (q (q (ReplayFast.packedGroup 6 0xc487c802f1fe6000c27b90f309e2003487a840700263e940ad8039009638fc3cd92450012435c34b825904c6099c84190a1217643fc10e85f71a2e005c0f99127057a0b2a004c02f1fe6012c0098fa50072056c01890f9001a43d4203879b248a000c27b90f309e2002499183970002099412b8090800700c487c80031ea200bc7f980131f4a044c00e80110f2900760178ff3002651c47d240118f42010c2f0400d800600bc7f980131f4a044c0ad800d20be28b40119606801b00242c8801d001a43cc207803121f200bc7f980131f4a044c0ad810b098610ec00884f10a4e4ecc1f690ef074a0ee4407879f0265004600690f3081e007400485910216130c21d80031ea200bc7f980131f4a044c0ad801111b204c40e7879b206a1e14b20805c802300242c8810b005e3fcc0098fa50226056c025803b009e02640ef978921ae098c13390bb0d5a43fa006c01d000600242c8803121f200bc7f980131f4a044c0ad804b07fa13dc04c8045021600348778011009210ec11540498216130c036922e802300c487c802f1fe613dc1fe80131f4a044c0ad81672a02004421d860f2ede43fa022c0131f4a00bc7f98a2d0046236200ec003005e00c487c8ff3090243cc27b846d1ea2004c7d2801d29b228b4085811302b6012c04c800d21de28242908820803b00c487c83fd090243ca006c41500d5000e0048591006243e40098fa5005e3fcc71f800307ee101c29390f50076055c46c4003801200c402290f300c643d499181e5001a02844fe819d23fe000c9bb400d81fa00c487c802f1fe613dc0098fa502b600e40259035003a11b4a848ee100d2019c0448419001a43fc06d802900921d9c40f8249015a0f72024c04900b5019e03480131f4a00bc7f9806b22c5007607e803121f200bc7f984f700263e94ba5949329720234770937d00ce003400e806b84a6016c0be8054801b0aa40178ff300263e94089815b0072012c20c90ff001a42ec1cb82c100b6024c8764063806243e40178ff309ee164471f935f091240d403181e5297207747708415083a01aa031c0131f4a00bc7f9905f004601ea022c0090062004c7d2802f1fe60114031807120be4c8c9af903500f7070c46c40718012011424885911c7e03f4b1581e513665d2cade8ee1292640d40518071081e0772038c02f1fe6004c7d2811302b6012c71f90f521fa01a432d82cb08b217442eb85dd01de5682034c02f1fe6004c7d2815b21de10f40da4063808a12442c8803121f200bc7f980131f4a044c0ad84f12b5643bc098879b0f0a206403190f5264658ac0f2974b1dc20234b0040638202103cb1684c3074a10ec46b4045806201a40389322801300c487c8013005e3fcc004804509ee43cc03180c900e3004c7d2962b136601ea034d35f009d018e0178f511fe6010c0098045001213c403181ff038e359cb28863e80c7004c0178a2d27b60e3c0ff4045801200ec01890f9005e3fcc0098fa502b614d442687972d5900ee01890f9005e3fcc0098fa50226056c203840308160ff487a90ef21fe43cc011833721ae00ec0548146807700bc7f98e3f063a032c8504009801200c487c802f1fe6004c7d2811302b638fcadf8131080e100c20583fd0f2a43d487790ff21e61e8497280cb21420c848764009806243e40178ff300263e94089815b009613c427b90f302621e6c00495d12966044487a4009805e3fcc0098fa50226056c098879f10a600c487c84f721e613c471f80690a7600ec82f80092b4a011486b974904c6096420990bb2142122c10c82bd0779011602290ff009309941cb90ba808b00bc7f9841323e63d44021c1d521d9002619690d7072e002201dc02f1fe6004c7d2811300864b3a018c02f1fe6004c7d281130062164401d905f0156011496780310076004c0e393da8013000412b826504ba428487f80092105011601d905f008700bc08f8ff2807700ec018c04921ea00bc7f980131f4a044c0ad804b008a00c4021817f13fa077c7a880ed21fa5abcb5893f10212000426f90ef0802092485082570131010e0188045009243d40178ff300263e94089815b0072417c02181c1145a20dc9b880e30002124409890f30f36229412b825d26c9010e02490f520be03dc01880450026010c47d93db2a12137c7a890ef005e3fcc0098fa502b6012c8768be528e21e543cd878b0f4258f4194825301e9010e02490f520be03dc0214031809243d40178ff300263e9481a803120be03dc9574031a06a011402490f5005e3fcc0098fa502b6012c0bf803100c6359c9be810309be085403890ef03ca10047a890ed081a0254328947121fe42843cd86790c05018e81a802f1fe6004c7d2811302b604c4ad287950f161eb411681e51ea243b404a809b06f6450a018c02f00623fca022c02f1fe601140bf80630382051481a81cf30c63d420a2c063008a05fc87e802f1fe65abc87680fd03aa3d42031c04500c605140ef822c828b00bc7f980131f4a044c0ad806302621e543c5804502fe0aa402490f5206a026c7a880fd1add026e0768e8880c70114154804921ea004c7d2802f1fe6018c81a8d6726fa040c039807103ca3d442228e8880c701140bf804921ea077c10a80fd0292018c7a840458552012487a802f1fe6004c7d2811302b638fc82f80f7255e40d40a28f51145a) (ReplayFast.packedGroup 6 0x461c45f87e11066031407684b3096e014c3999883074103b65718d7f15b9038e2dd885500ca032c0e097cd15922c3c071806795ca019c54640e3803a1adc25984b700a61cccc4194348197186c31286070552070442a965d2f9a032c067cab7156a2abc6bf8ab081975f3406580cf161e1d6c58340cf819e2c2457e86eb13a9033e34292ff10ee479c43588bd230e2c0cb5d80fa8197047456440c9956a031c58340c5818a4762063c2ef050e1a1411d92ff2ef21fcc43f81cf0edd019e21293130d162214417402b8c0e186cc1e401d90aa0ba419e8067003a0024175802b0b11019e17582e90062002417582e9067a00ac00e8733287250a4b3086ad04da019c09e85eb0baa2f4c2c291c903d6592a033d7cd027a12a424e405b80b6019a031c4bd00c502f66c885c080c3124c03040b38dd246c2056c1c102c902ae13486de81531cdc05e40a38dfe08e2050c5430295026626b83f0812b071c2b7409381fa0452048c73905f101d62bd843880e316b423b404980920e6a031c1032221018607f8564809300241ce40318aa2154c02a402b80ea0e041048732803b0bac1e2400980c600ac018839500c2002400e804900b500c61ca806300560184004801d2f9a019a015c093033a00ac0848d5b00e20e540319483001200741cb803100b501c6031802b072e042410a81711ab60e5400e80711c4e0252031c0630121024e1cb809302ee069204ac10921be3fec855815f04b20cc43fb879713b6356c7d64063872a002400e809500b60e5c03181090056356c1ca93e6812b0e5c1ca8063021200ac6ad803080c7081c04997cd00c5024e1ca83972ab64f24178830d06b25aaa031c06301230e54004801d156e0124033801d14f22ad43378d3d282606141538689241d019e5528ab506d629e2018ceb70061018e1ca8009003a016e02d836d3009016e5d3836f18c9011617d836d13950076172801c805f132c29f83e31ac900760228063021200ac0178177042a0e541cb850105d20b5c02480670012016c0ba955f0b025e7c00e81350252021e98a8ac280cf0ba4084802b005e05dc10a82d7072e09b42a88732808b54e40224063805e05dc015839502120e5c03182150012012404381db00b65f8c99993c900ce0c348cf887b0109021e0248395001200ac0318109005e05dc10a83971a7a29540338959061a0b5c042808706fe444c27087330e5e078c2fa805a810f00240428a5514f62b1c337920b15760f840f1919f00b5021652a95b900725194562866f24164f14a83807b8afe01e2033c0672cb101ae4ac8054808b00bc0bb806f05ca04240158215072a0e5c69e955b14b2067c02281db0f9a0efc2b7846a80c749ec017817700560e540848397042a1604aaf805b2272467c186405b89ba3772018d18b03ad00be02d8395072e0024018802f09ba1f6403181ad20420c648174063872e00c41ca8e2680c3077ca41402f80620e54017805b2fc60184031835d00e20b9402ec2a704520172031c22305ca1f32030c109040e4ccc135839500120e5c0db8501061e0c549f3806b20a60b0c36e86d720d6021c8c586190a32258c0ba4031805e077c030805b072a00241cb90df005e07040158031208226743ca878b03c63fec46c84f100e207040f28f57012a018a038c26b072e49ec82940638b0a11b406782a90a0101861cb802f03c63772017c2e500c20e541cb80630a020054017406b872a0e5c6cb801b2c71018e030839721bd01861ca8109072e0184031806b001a01c43ec93e3004e049406d835f213640bc7a5834905620eda038c397072a0184031806b1d3a3fb2035c7cd2336556c93d806997ce0642031c395001a0b841548061072a0e5c00a830f27ce075c36b92e32322018c7f6832121360b047a581d52ff606f405d406797a21b5c00d872c80c30b94030406386fa0dfc3348b9680c30c6c1ca83970a0200549b7405b80b600ac0848a1880bb0dec564405b9f5a3dc41cb9510809f4f342254049872a1d22017c02f1ff50116b2893e4807706746b34031a08206b47d64015a84200549f1402b85ca083c1ca8397005600c409d9421007608b40e385a90b564e9c91684e72d0a07dc4ac86db07f201142af8fc2808b08b42c78fc309b21244354842080870a9c1169287070e2a9201dc1c7072a1014015922d12b20fe41cb84e7041e00c409d81f701660c34b4293a728420b941088109001212fc3f1858f07821b24b55820500521d8406d8fc327a100c618786e31bf616bc275402f863a42aa015c109042202141ca95cf041e0e5c01784e509c600ac1fc895905e25084018839507f22564084821126660e5c39980bb21be443c7fd90ab222a4dd438b8ab2805704241088085072e00bc271873309ca0e54ae783cd0056546418682ab0fc600c404b800d007356e4b0f8a5480631ccc0048f6b02e900ae1ca95cf05ca083c0848f2f2d564f240148f672842036c7e1822d00560022017c395072e3adc0eb83cd07f100ae0de802389fe2c8a00ece0517960db46054013aa12004c82440178352557a009d3bf27be3bdc0d7802b060e01842434011883e3bb2006c0030012031c82f4009800638fc0048f5101da039c07590f51dc242ec87e86a50a1d0026a8480031dc203cc87a8e3f03ca12242d5922f094d000e0178ff300263e94089815b0266)) (q (ReplayFast.packedGroup 6 0x2b12062c66f0dce54f4048d54300f1011e03d80470122031456286e7287a22bc93a807b1592160c1168ac50ace01945528d8b018f15f403c40c58ace01ec023809100ca028c1168583161a0a842bf8af081470a141b5818d2326388c1a992110d8222cc50d4091951a2a2453d85830dce08b453c8e090afa2a02043c18d290a464c45492311c45011e03d8047151a160c1168a7b232e0a9c021859b14f1011e0438aa500f6011c04886eb010e0dac50d88a9246245f4711822d0b062ada048d3731605021e023807b010e2c0c5608583258a08b2043c07b008e15b43758091054e021c9b98ac88123465cac89431062e2bc2043c28106d60bbc1bd8d8080f701ec04380a3018e024453d866f24162aec0238ac10dd65294bb382288123031c05180870122032453f80472a56031407040c9a4165474a9540918146547404380c70cde031490580a315ba024457480ad06ce03ecaad8c472d56553a048c7390e0e0f9422e809105ee00cc1488430818b1bec37594a5284a031411440c78146021c06382a701921ce453c83e71552011c55786eb23e255044548aab2252117492c82f72e762ac2064c07b1549031e03d8aa5010e1ce41458a790cde482c06440a3810e01ec0518a79018e0a9c337920b154a1ce414580c988622aa2063c68915661b9c06b97f48147021c37d80a328ca2a24373913f23f6061433b80c705161a4c166824314fe05341b140c7854e08a421b94a5117e54ac935926f2f92181c3ef40a38df6021c33780a3054e08a421b88bb0ed247c4a1e86bd0dce44d457f842915c202cebe48056814701ec043866f01460e2c11680b305161ce490580c708622b82063c6fb010e1b9ca1280c5830a3032059cac5278a482c1928078814758fc90594a528d61bac570849b15fd021e03d856d158e0314051828b010e2c2c37786770d2612ac121842306964f52043c56d00f62b1c04380a38ada01ec54580c5054e028c00b8b0a81471a242b68ac70ace0194482890901462bbc55a856d0eb222f443088bf24d602cc06392ff128e2c1a063c56d0eb222f443086070e2e49bc580866b270219d424740b3928e2c1c92b80b30c0e49bc58040a38dde1d6445f926b127621243b684c726c60fbc9028529296210b421584fd07ea16641fd815d023603dc4fc81930f6220443d2877707b2050c30680a2818b15b4062856d018e2c2c03d8ac70e720a2c33b86930862090c5718365030a0892063c56d00f62b1c2b68087018b08a455a40878cee1ce42b682cd0d26090c571845d031101ee2b6807b1516021c06287591176452cb528ab4818b15b403d818e810f15b403d83450ea256e419e8367009101ee1a287510ada021c03d837f016e0dac5de80390eb222ec3b4804712a502de1bf82ef0df62e7203dc087068a15b433e822d1552016c03d80ad8df218ca043c56d010e0d1402d9208810f1a1c1a2925b24f2519445d876900cf54744a94047a78e015a016c48d2e3d00ae33b8046802f0cf4024833d00564d7419e801d07420aa419e8373003a00ac35b8733005a50c4020872d0e0a1bb4ac78525092e25441b3884f10aa5f340f782d70462019c043827d0622094400b84e129f2188a043c68905521adc24b8367299202b477a8086815b1a240568c6518b6317ca9586eb11c102b61c186890b3a1d52033c067156e319c64580c9115248c4aba406783de010405b88650b2d00b600e83a104aa6212015c37306ce0cf400e88552f9a0aa430386250c36033c1d0824d00ce00ac0c8802d018a02b493688b50192031c9498d468193329c97b8c9a818b186c0628b48805b21540168b5a80570d9c1b98625019e007419e83a1049a5f34015802d16b22cec5a9952b0dd611f2015c68906ce0dcc30386250c36033ca1880672f9a0e0c077802b01c632248c08bb680cf2154be6822d00ce10fc07680c901df54ac3ff40ed95922adc2f28b08819f007419e80ce8057186c8c2868901da5a9c01540ed8d12479c45e930081c71a241b997cd16762d1c5898383026d033e12383a0818b189430380b710ee4bfc0158d470efa353205bd14b0ed245b467592f719bd02b61a8802d816e00b4a18885518ce0aa40e080ad003a163406280cb8c3622e424086b6818b0aa43318ac2805b215415481c1015a019c062802d0d120aa442a80ad003a07d4a3094a3117e22ec24b926b0ed232c435b91f10056317a062c689016e5f346329187117e49ac01592ac816f215403382a9015a0074ac78541016e14940e080c5005b067401640c583ea4f74a3040b783824fe466b8c67199a07d40a08ff91f96067427093f104820bd47de406790aa031403381c1003a032c0678373016d033e15481c12cba2ae44ad8abb29264ef2065c85500ce0074a1a8ac9154a2ae43449187074222fc1a0834324d60a5c01586b6818b019c12680d3286a2ae2033c01d01961adc12a801d01961adc24b82a903822154b2e97cd00ca019c06780e3018a2c1a071c689003a19b4a3094a3117607bc3b4874306ce4f5a067c85516120316382928880cf2154032801d01961adc15481c12cba10ec42797cd0bce16ec06292c700fa57cc20a919f0d22130ca819347021611340678067161d033e34286f70eaa22fc4199313022e2aa2062c6850bce215400e80cb0d6e125c15481c12cba5f34067823b01c6) (q (ReplayFast.packedGroup 6 0x484445980b4811f01fcaa18c8280ff5f3464c807f011e326c37c89a51352033464b86e70a5203fc9e08595279621844d780f70e321c7420482672b890336be68c99011e326c55786f9019a317c1b6889716860cf407091ed01421a04123841119290336be68c99155e3e041b9800c811f5f3464c8855192e1b9c0728607011e125c06688650ed217b455740e5af9a3264a958d8300fd033603f88552f86325a047c855192e5f3464c9241269e31b203fcc8d00fe2d0c06f8aae80ff01fca938c9880ff01fc64d808f10aa325a047c6e700fe326c047934d18d9023e347808f2f4902d6a4f80e0814f5f3464c407f80fe325ca218c830df2034c63684c7263a48444609463182a217c9368aaf2826317c8af80e080ff549c64c807f0dce31b49a6920d190615c463c408f817a2aba03fc0d3192e170c557406f8a7a163a035c033004a303c8dc403380920bac019802505e20a74325864f0cae06eca0d80a70826048403f403385e20c3c189864b06760d6479740258e9201ac019802505e201244ac833b032e01bc00484412371022e19d833900a901be14b80b480d700cc17887e3306601244ac95550daa198419d819700aa12ccb18847b0b0d00ce8dc80cd05e21984148828f011601ac086808f06b201541199631062600cc090941a80d70334037819b00d64d041cf406f80d6033404094d7042a065c024406b85220a3c045866108f658c417880cd00de042c035406f85220a3c045866108f658c4066806f073d033619d8048813b027419f93e702ee50d204ec33d013902d62b780cc813b027401281d90e6502760859434804b0bc4012915b08360bc4012830f03020c4c139819b0e720dd42ac402585e21ce40bd809d004a066c1ba987280ff1984148828f04e9009617880252a1e01fa04ec0252a1e50d2012c2f10e7246e4a0d847b0cc20a4404e817b092a138c0128507016a1c8c963924f0e4e03d205ac41b0b4e156204ed1b90cae556c20d82f1061e0c4c0c080af04e6066c11995f30ab2142c04e408f84ee2502042d7cd0e22047c1c9800d02fa00240008751010a08b410a8ecd086a039407e8ee91eae0a6404780b50f0e202c1b88345007102163888393001a00243a880851a7a504c9e489fd054e588466c411f8ea2047600483930426083c116811d023e045a08ec393041e084c004811d023f556cb6082f1054e0d5467f8cd8823b0e4c00680090002083c116833d0f6a0a6477496032ca2542401393831f85045eb3b834e81730b2405c4005800a20f208ac1d90d6d044e3e381628223508449641058c0e110a080c36f045903fe45788bd227903ee2de8470814b0a3405282c7059d02f600e8009017a101410040ef8e6e066205ec0ef05d20bac00e80090402037c2da86ab097612fcb4b86a5033603ec14e839d05d2002400e820101de16d40cd80df0d5612ecb4b86a501f604e41b980bd27bd03ee00481b911d60e446c8818302463e2c09640f597ca4ffcab340f38a8614fc03740ef803a002407140edaf9a3a6a071c1c70401029e17482eb0676029c35740a1803a0e82043c0872a26344c23284ed099e344c6f18dfb09de02840bf987102164a245218030814300240bf80a108c659446b3839302a6188a050d49703be4efa043c4ef01424fc491782410c7e0dcc04340a18b5213ba043c19d277d014e126807b098212fc029407b870216d2005c54d001500b607c80f11de100ae0168a8d003e544c545802b14fe021ca9183cf22a62a2403d806501ae2a042658ec50606344a043c01f005a2a34a898a8b01c21baca958a7f2a7a038a03dc68f0e6e5f94bd28105009d00b603d801f005a03841e792b914fe547454486ef2f922a1c93786070dce4a942e988bd1502218426593ba805b007c2e4802d2a262a2ca9586eb2a82482c8f88a8114fe22a4932912924b22a1a016d465003e021c53f87390059021e3438a892fea22ec3b491f1151654e4a32407ba6862a2a023c84f091900ae39b85830afa49ec015401f80f6007c0238087151a0284067d413018b005c15340a18ace019458686e7287a22c49359413054e2adc1508af1128e2c2497f860724de4a3a00fc01f008d021e03d856d161e021c42a8b0a810f15b403d8b0f008e159c03280a1010e1ce43f187090056161a043c56d010d0286050858115dd02862c18ae30de614a4b54927b160d011e03d856700ca15b40238b0f014201e40628b0b0de614a4067822d0b062b8c92596a924fa216458383d310c25f24b8c8b010c0e1ba492a40cf898e2b1c5458285019d03160508079098e15b40238ac715160a14062822d019f22b455a40c580f615b40238b0f0e06028403c8a8b0b062b8c214924b10b654745809191301a0a9a050c56d008e021e03d9543161d011e03d856700ca15b402380c5019e03b4ac88a8d161a2b94043866f050a1b9ca42842901ae54841f3822d11625bf457886cd054e2c24973870d0d320914bcf80bb07a2197c17280a125fa0b3a076c0cf018a011c2b3806501da19bc1b580ef00f2131c07986e7290a1bcc29488b328820bbc16d40f380f2391c57040ef8146160411640ed819e011c2b38065151229fc06b80e3aa862a0206bc6e7088654f4303926f2a55033ea18804700f615b403c88552b222a345228ae4818b011c03d8a7b15922aec06280c990aa) (ReplayFast.packedGroup 6 0x5ee08994951f8504c636a955f29c627b4946412d807e0192084c05715c9026e62b81090406026c65b8131025a1cc4657410982f615fc084417b9696026c65b838b026204b42cf8cae82f3007406c8a2b0c364ada096c12d196604243488175803a57ca096c131177619bc04d8cb70dce042437d812d0c0e18543148ac30d02495c1db82e51d8e2d2c1c593b906de2ae2096c131177619bc04d8cb70dce04b4561868111565fd2096c10902621b9c04d8cb728d2046eaa08202821332a455c809b196e04c4904813106de2eea04dc1091696026c101885519661bcc62b811b195208fc1ea86830a5620d44be83b68237046c2bb8cac82372154659809b040604c437381091696315c5dd8d8b0c5650f204dc5730136042609885810406131c2c18ca90af632b493f92111166039c659952323e232ba073c4c724fe216493a84432962250c5cc409b96964edc51d8ab880df01bc3a7404da886013403d4099804e08b2003c007010605dc04c82130ab1026627080070206042c27184630212026c04c87611ce217342ae800d075229f45dd836d0259026e003854d04161c0c2c4408182860a8458640078012001a01bc115065d001e00380492b1e022a003c4e1000e077c183800703c6002431140078b52620a001c15102ee39c482480132242001c7b194971dee00dc0d780e700060c040e4830721ce05b40bc80810216042488f8001080e098c92287670f4e1e2c0ba9009139e3c2c08d95c90136446c15485fb049d05e60098f631dee039c82481af000600dc004817902eb078c0ba417980264484873816d000e0004785826321ee448c399840b0e2e4a7c2c8803e82a336fc496403d804e164413f8151291a273c0bc9497001f5a5c83b96dd000252340038591223e16d42719117007a1004007830721cd05e6a4b935a82eb50849df4023837a008a0b9c41f03020152005d7cd001505c6be68a5482df5f34ac8416baf9a127201cd7cd0071016ebe6805a80475f340114169af9a56e20b3d7cd2bc50596be68a2e82c75f345de4161af9a2dea0afd7cd16e50576be68b3682b75f345a34159af9a2c2a0abd7cd1a65054ebe68b92829f5f34545414daf9a2ad20a5d7cd160d0526be68ae2828f5f3456a4145af9a2e5a0a1d7cd161d04eebe68b5882735f345c84133af9a2d92098d7cd196904b6be68bd482535f345d14125af9a2c8a04ad7cd1719007ebe6801f0129048ebe68356823f5f34b71406b86e601aa088d347292616d2074c0131399009ebe6857107d215d401380e902221f64b2b947e82230444a44972513d2291a088d4b918fd03a6be68575004e06746c881850ae615c40748b9716e6510c1128b9281d315cc2b8857510d203a48fd9259242222cca4f91f1023e0bc41bc8110823f15c42ba8b6d28864a945c54111af2e2c7a074cb750852158490888b3293e2c92013d7cd0222009c1f49009023e5f34278811107d2009c80490490236004c7b1859120ee03a4ac0815d2c1d047e824811b09e216442d585a9223e44842038d1e82235f3401383e901af004c4e74027af9a0fa4bcc94432f9a0fa42ba81110ae616ac10981710a3a15c4a10814f223e009c092974b22363d8c9df846f1c760b4a066ce710865027629286c280cf019caa180cc80cf5f345db8bb900ce048c45491f101c22c4c33e8ba7013a2eb406b8bab023e2ea48f792592e6e2eca091d7cd176e2c4c91896b514f1047e21787390cf6015c266862c81af5f345db80d7176a170c53c4067af9a2ee45db809d175a019c5da86e70dde50940c2857f1756482469e805a80cf5f345dc8bb7013a2eb406b8bab24ca2ecc92c88bb23de1da40338ba881af5f345db920b241a047ca95409d9772027458997cd176e4f14aa080ad176a1bac1b380e1258e0f1c23d805a813b5f345dc8bb72bda19f49e29541015a2eac5d38bb50dd60d9c34880e1013a1f5a066d7cd175a2edc0948ba902462eac06b80cc82535f345db934f269a2ed4375952301c1048e5d680cd2f9a2edc23c8442823f54745d4410f805e4fc2086c5b911cd03fe0158a7c81ef06ac18840f58b061cdcbbd8431095e256c08782eb082603ae0458048819b21545da40b98d6a53c423b40458bfa4d1c0229624816b09ec35140a786de2c82052c7410e861afc3608639098a0d4a046c1810e524c22042d7cd0199011634980a4805f02d402481e501ea02d40f18009040e082c042833901160234053800d008a00bc66c408d83be34f2022c5812f9a0112042c1e501ea02d400680090002160427881e3040e082c0e080b9010a37bc14a81df01ee580ca4b808d01fe42147e88f37202e1b4c15780eb03a61eca07fd06b061259fc30c92f081ef0a6499b8ea10612236474a4085951a021454440f5816a039619e8048816b0e4c98680b4819b007c2b740b5819a0b5c0f280b50012081c10580e4805f00bc12740e58172029cbcf824e819b07942bf80b50b02082c10380090112083c032836703de02e411a8eed0d6e125c26186772f96263433f934305b203940668ae115c60eb456e40e5961e08f464f40cda4122c2c5808b07254a47f4ba740b5841e50c401f40a785924adc3ee93b4811f029c0478c9b016a325c37786e7155e50940c2818b1a7a317a05ac07f2862320a047c08f00fe1604641408f9686023c64d8aaf2d6a)))) (q (q (ReplayFast.packedGroup 6 0xac99e9506805b017401587b4803301d402e801901fe4d3c544401980ce1b2425a807500161be403b926306d60a9c172801900021adc09a86e70c0e4dac45788610aae1c6c292852f00f60b74a4b802c80eb0174015816880bb01d4033400b80562adc0158a8d028605c4033800b161a1b9c9b588a922fa01dc142971723b60174116400b80ee0a1401581430cde027455b800b18de2c0a033c0b300ce023c0a78a8901361bac1538bc101c1023e03380b3005601dc05b802b00ee030c04e808f0dd6050cbd9814c81872accbd98b0c813b005c5e082a6811f2c0cbd9808e80cf02cc015807700ce0a9c04d80c3013a005c58640c3805601dc0628038813702cc00b8a8880cf02cc032802b0136053c0338a89151a59ac37d8bc12a56512204dc02b00ee026c05bc36701ca00e204dc077050a02cc015809d02862c3455b807f17820bbc3828d81067a026a04ed7b31566053404e880126d502ce015871102d24f14040806480bb083c015805d05ca5eac98180d10672065c03d86b705c605ca005c02b156e01dc1be822d041e0954005409b8d2600741be80a10c3a08b4103820b01b2091c08a87332f965eda03ac255003a01d435b401980ee5d9c25a82e524761adc339807515122b4c57f836b003101d603f824d0e4601ea015c02b045a01dc03a814d05de0df404d82a7050e06348d691568137053411682e524f6053c30e828501861efa03ac0b7005608b403b859109e201d40ce809b044e0d9c06380f5276e02cc4e4849112e6249a063c367051102ce9db89ce80eb01d403b859109e2026c113836b02c501d6015846d0b2213c42c3402b8056026c2c180b309e201dc3f1857b24f601d49db822706ce0124195833b018e2b84582888f15a5031e37684f10dce14a438e8131222639b4890889d20120d1c7fa889309f2446a015c09b016613c403b857b0056089a059c583029249ec0a583d50d06000c032809b02b214a42638473111e211c24b82b3028d026e381807f843601fc0628077013621540a1814d06fe0074a1492890c0e186c0a7814b243e22fc45d926b2296228444396a502920f4c1b3817905ce620c9eb407f80fe026ea18807880ff215403f92911606005c153833d251247c442a861b1612181c34984f1003a22c493588a125460354572407f80ee026c04e88bb0ed247c4948807e813b1be499e97e90eae2aa4153838502f208b204dd2791176452c3b4928927da189407084c901fd01de03b8065012202cc1b480c700a62b2439b87030af6067411684a31391014e048807700ca027404d872700a5026e0638079012202743828ac301362aec03b80650ba6181c9ae409d80ee0194048809d0a9a014a063c07700ca510c04840b3812201dc1268064813b024403b8cbd00c9026e03b80650122153403b80650122027403c809b0aee1c4447488e500f607bc1078211001204745528155045a05047f68327000227cc0b6826301f2310a04ec0770ae2019204dc077096a0192048c09101360bb456286e700ee0194564809d157219b49a6946b022201e204dc2ed00ee019455d80911592483404e809a812302dc03bc0771592032417680c7020a02cc04d977b012102ce06380b3269a0bb2063c0771592031c04840b380ee2b2417686e70dd60374562409180ee2b241768091158a039c05986eb01b9039e176866701bb548c56040b3957601dc5648091158a1c0c39b82ed2a7a07a2048cabb00ee2b2417680e7012101de03b8ac50dde037403b8ac505da02cc55c9405115244a403b8ac505da1b9c3a8947b0222550403c41118afe045c116407785da044455c807715761a4409588a923de109c918925924922b0c932807880ef0bb40888ab90cda01dc3438753117e22ec4168769297a13241da92c7158104ae1768111157213240ba8ac0822301dc05980dc80ef1bb437c86f700f22b0c2a0807681670bb42c880b315821bac8f89541115201e4894925915860fac04289f681bb0bb455d86870ea622ec3b49207287a29ea04ec0d3158a1bbc04e8abb2ea222fc21497ab054e29ec176866f05026034b7e8ac12f922b0a04ec0d3158a1bbc17684bb2ef6256c303800914f601ec337809c816f000c032402b86d600aa041d26124be4542022c57115c100865768083004221743a3402180421644022803f2d81011661f804502ae020c2c18be907ce3442041c15701060dbc5f4408396f201ac664818702ae464c36380831a690226347858e8107020c001874681072de40ab8591010630fc0448cc9112e34d405ac03f02550226044808396f2055c04188a922fa0a940358cc8804333245f4802102ad01160ab8d35008a33241b680b7190d01160ab80b511761da402240b59a6a5fac044d413187d020e0ab8045a93e2fa2021d2030ed24772014ceff0007000c2bd927b0aee1cdc17280830c3a010c2d580452c4a4a2c32380292ac1020e001857b0d3a49ec2bb8083011203749a4404380061a7499a927b0d6a129435b826f0c8d000e2bd85730aee000c0bd887526e2524c9774003838e444c0e385730aee49ec1d8800300d6215402183a127e602d466c81812235010e05e804280071f8c2d4806b0daa071c273868f0012068c0ce97a5000502d60889347016a1ada0bdc573038205ec0c1c06b033906065968b3307aa2caa0bec6210225) (q (ReplayFast.packedGroup 6 0x52b4387404b80160e8201ec0e9001d00e607e9788805b003c41e8305074100a62c580270b1d008ebd58ad6803b05a400bc02b0e0e01fa007c0170006005c01c800f045a008c026804b0039008e00b86c90045003e00b8039009a007401486c9001e071c00b40298072005c026801d0dce00a490680230132046a011c0170ace00f200bc017004600b45ad8373002e00e400685f9045900b61a2801700462d2401c822d06da2c94142949f115245f435c912c804708b442a806b007e008c0064017805a005c01c80ad2412010c0288029117622a492c923123f6061469e8b3b169e2b0c37d84cb2f3a0facb9b861b0c0e2d4c5ab92db1d920ed4292930728423592016c017005a00e200bc0390bde019c01c9413002e04045884017802e0d9c01c805300aa2d5c9e28b4e80ab00e43a886f52826506c0c29425282e1b9c60c405380ce504c01c87510dea251c02986eb0dce481c5c58c190052015c6638b6280a7155401c4051808622ec02e402d805a08b201ec039007a01ba01cc05100f200e2028c0510c9e4f22028c0750892023c0ae404f81be117a01dc00300a100e60b3804e806f09341b4402586e6009201ac00b249d00ce13d8172806319dc2df401f8aea00aa00ec09d02a5002e00e800b05d20024202807b033604f405e8009003a002c202807b003e0dcc015401f80e24faa00ec0bd003a0ba4175804900660cec045801f006202bc14b8415005605acaa18077005600e401a4031806602f401880f3005500c6024801f001202f404289d700c9007e0048405032e01ea00dc3450071004e8748fab035a40fa000c3a117a24c34000400b86e600c401f801b0026002c5648b0d02862adc54686e72e2d006e004839101420dcc00d803f0121006e00d8711007e004c1b382d500120e14832803728f622ec3b48e4b0382007c360803b22921cfc0c2866502260184230403b85ca083201bc38503661f84143916b038a0ada00fd47b1176452c377836705e65a6c1a6863d050a593417281288037006c00f803180120e44050401b8036004c1c283672292061ca5a926d24c222ec3b4947501fd006e009838506ce57fc45d80828027006c035801305ca007405e800b054e0e0c3449465026e05a200dc06b002602f4029401385ca007405e800b002604b41168a8d054e0204578857f07ce2b92009c0bd0286002e00d800b0e2200fc0d1801b0026550c018401380161c4401f93550025002e01b9355232e0084035803f001500de00d927b05aa0d9c00e954300d600c459a8b45171e23c45ab403185d600240be905d01b63f7c977401f807e056200dc581017a004e035802a8023000401785a902fe150410a80fd002200fc116801f28fd00462868001802200042d49168800300040ef8d3d005500462d4801a800316a40088001001200fc1cd40118b520a7c004895b0002001c01881a50416078c2d481c1001205fc01d8055002201a40ec904b006e0c8c03184ed08a223b40098cbe80d316a49db4011800205fc0088063015609a4897406392a20c4202ac5a929ba105c0038062807705fc00485a90062082cbdb8036806316a48b48972800300042d78213041e0e4c001811d0672022c0b98545082e001c01d93c92ab60fcc8b3400182fe0004085841b00aa0d04000841b29ba042c0bf810f00a900060bf803128ba000435b4031805e00c400d4063a76e021a018c20b0061006ea6e80092b1d000613d817302fe1ca420f808d003606c4aa195e700c62e7c22080fd276a000416b8393001a4f240b7816500b601a48858ee90532058c24c8658809f01d40a2404b96ce4d3c0138b7c801f1b9c01e86ef045a50940c2935b125a003c9ef403d801200f43268655236d00f6738804b007a119c116804f06de2c5a027c04d007a2d8c373800316ce5504904809b0405012e004822d0206009ca4b804f12b6022201ec03d0b52012a01ec43b045a00f431f97631acd00f621d80a51dee5d8c01e40a5801a06bc0c1904880974484004800103de0d9ca3a88b1116620b43dd916f2a3e0294097822d284240241839499037e012c3a290e701e20b7a052d1210b22109ca3a88a924623edc08c88b1105a547c21d9137266206140a895be809b510c38892510099027604c804c813715c4014404d813601345ca409b845a026c026c24d0a9a013204dc021014e02b204ad5e726c203ea047c1450d12023c0ae8075028a056c1c48079024604940a986ef0eaa22f40008075028a01e40a986ef06e60bc4012800d0d6e0a6c3039257103a04e4bae8094811f02f4116407980f20cf41b9804880630d040184079867a04ec03a814502b60dfc0248367024a5a9493688c3243e128409c407590aa000c03a815d016a08b203ad54302c2056c380806b02760bbc26380030b0e02c439b885502a614a403a80950b721ba408686cf0266212433b93f509f60f4c2e740758ce649ec035813b02b60dec15480032a86161c0b08139023e1a1403a919b215501d64ad904b0266181c99892ab2d9100a60358b4d02be2cfc0148b75284608b2014c02916562cfc0af807500f21bac3738b6d2a462dc203ccb4d03da057a03acb4d0bde057a014c69d0051019e011822c80bb1d043a186bb227500b60c597f7239e0292015c00b00f100661c5816e801701dc03a802d06d611a4005801900ba) (ReplayFast.packedGroup 5 0x195c32791b68047002c32b865f0c9e001c10080b90046303a004c05f000f001c0e380070012136c01880e30082162c00380392a1203b2020c84f0e061384110872e807300240079421107a00c6004800f000e024ca108fc28013001c00480e3004f0cf40504009804e19dc0048007005e010c0768584804f001c027806d060e13840154009820600bc0048007276e19dc02180410b09001e0038039004e47d4004802f008a00c42c2404582060102018c00923ea040c39b868f0086030432780308083256c06040278072083c0018039000e009ca4b86c90b1d00e602280df000e00e402482010b0a011c0248039009a014400382010b0a0104b6e869101965d1cb4b80bf13724d444eb4051807201242c4404daa12001a024c0cd04010116007942101d100e642a8200800f4f7c01c820f000e00e4b8f8045005e1612022c6770087215401f868f0012006c35a4039800e5c7ca108039007a05dc0048d5b2682579caa94039800600a2003c0072842035c0074007a7be013c0f1806d061601f400387070a8204fa003c307000e00ae1238732804b5f9c0284023820e23aa010c0a90039007e9db8150802b4fc49178015148252541bb851d060a489c014401d801e012401c8fc28037082c02784b901d5001602f9421002e001400740178046005c035801c802f005c015801b003e0e6401285b30041009600d801f2a82002c00b802b003e1d4437586e715fe009402682aa8037005c067802a802f011400f801700ee19f400780590ea2006cba8857f2a0d006e00b801f0ea201dc45d801b0085011602a805700ca5ff4a21801f001e0e34a3091ef01fe19bc1f3946b0089015e2c88085003e015439c83450ea2033c04b94132cba331c07f866f0b160de4a3589f715a5015600f805500b2504c69e82a7030a1a240fc401f803e008e03595430055007e00f80571612002cbae8b0323e222a48be806b005601dc546808502de0a147388ab723b602ecaa4401f80d601dc0b7801f0046003c89582a680af015c58686f10bce2a34337805d16064a3c0308065010a110cc1086c3024e2bc2030ca8d00ba2c0c02b85bb161a008c153868500c62b943648ad7084e0182031c685151a017458180570b762c342148061910a21dcb598ab68047015c58686e70046504c03b816f003e619470c405d951a19bc02b8b0d0b76179c373805d28260a9c39e8685050222c48bd971502122b5a02eca8d0cde015c58686e700ee00ac1428a1b11625c5457280a30afe003a02bc0cf002d01562ba8739010a10ca019c5b52b1e1adc01980952349014e06f935f0b56071cb698051ae4a003ca108a46809b))) (q (ReplayFast.packedGroup 3 0x80403d80e301be266401e40058036001c6b1400380120014009800d001601b40178003001d004e0048005005e002c0068001292e580c33b809f01de003e4ad8584801b037c0024003801600040038003003e0a4c9df4005800e0014445800d00060082006c00f038e0032007c005001e00041b0800717b2004c00c805a801b001c002888b002a0072002c00f00020d840038005292e040cb018677013e03bc006805b02de0e2c00981c708b601cc98385888037001c42240018036001c32b800b067a00d40ba800101ed006e003800b004600c401f8c0f0882493c085801b061e0c5483085db31063752018c0230016) (q (ReplayFast.packedGroup 2 0x4a848033009500060018001000a001c004824d006e23aa004c00510aa1342000c005109e002c0008003001254240164009a92e040cb01867701a6027c07783c50b11000e0018005067a02841c98011005500160018005007e001c0e393be800b0014001803f0016000ca4b895b0076083c0144005800a) (ReplayFast.packedGroup 1 0xb806b0002000c0024001800206740ef8000800b009c1004003838e037c0008003024201ac7aa80248007000402997250016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36940 : (runProg 6 (evenMask 217) (s36940,get4 s36940 0) p36940).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h64 h78 h86 h90 h91 h95 h96 h106 h109 h111 h120 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s36940 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R (R Z7277 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R Z782 u32 32),Z4533,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u4 Z1831 4),(R Z5184 u86 86),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2662,(R (R Z6400 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u68 Z169 68),Z3799,(R Z7527 u46 46),(R u68 Z169 68)⟩,⟨(R u53 Z1027 53),(R (R Z4759 u78 78) u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u111 Z2008 111),(R Z5474 u91 91),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u53 Z2817 53),(R Z6722 u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4032 u78 78),(R (R Z7772 u46 46) u95 95),(R u68 Z367 68)⟩,⟨(R u90 Z1320 90),(R Z4892 u78 78),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2214 u47 47),Z5691,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z3015 57),(R Z6892 u95 95),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4234,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1567,Z5037,Z1567,Z1567⟩,⟨(R u111 Z2446 111),Z6050,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3373,(R Z7073 u95 95),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3644,(R (R Z7331 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),Z4620,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1865,Z5224,Z1865,Z1865⟩,⟨Z2700,(R Z6498 u95 95),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z212 65),Z3861,(R (R Z7596 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1098,(R Z4782 u78 78),Z1098,Z1098⟩,⟨Z2045,(R Z5502 u91 91),Z2045,Z2045⟩,⟨(R u120 Z2891 120),(R (R Z6763 u64 64) u128 128),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4088,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1358,(R Z4918 u86 86),Z1358,Z1358⟩,⟨Z2235,Z5750,Z2235,Z2235⟩,⟨(R Z3077 u64 64),Z6927,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4342 u91 91),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5070 u86 86),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R u111 Z2481 111),(R (R Z6166 u64 64) u128 128),(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3422,(R Z7128 u95 95),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3716,(R (R (R Z7369 u64 64) u95 95) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z942,Z4692,Z942,Z942⟩,⟨(R Z1948 u46 46),Z5283,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2732 53),(R Z6574 u95 95),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3885,(R (R (R Z7659 u64 64) u95 95) u128 128),(R (R Z280 u78 78) u86 86)⟩,⟨Z1161,(R Z4820 u78 78),Z1161,Z1161⟩,⟨(R u120 Z2076 120),Z5540,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2918 57),Z6808,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z512,(R Z4133 u86 86),Z512,Z512⟩,⟨(R u96 Z1438 96),(R Z4959 u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u106 Z2271 106),Z5850,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),Z6974,(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z705,Z4378,Z705,Z705⟩,⟨(R u106 Z1740 106),(R Z5108 u86 86),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6260 u95 95),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3467,(R Z7184 u46 46),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3756,(R Z7456 u95 95),(R u4 Z152 4)⟩,⟨(R u4 Z986 4),(R (R Z4736 u78 78) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1971,(R Z5426 u91 91),Z1971,Z1971⟩,⟨(R u117 Z2751 117),(R (R Z6672 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z332,(R (R Z3990 u78 78) u91 91),(R (R Z7722 u64 64) u128 128),Z332⟩,⟨(R u96 Z1213 96),(R Z4856 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2175 106),Z5578,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2943 121),(R (R Z6847 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4181 u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1497 u95 95),Z4995,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z5990,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3317,(R (R Z7030 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z736,Z4418,Z736,Z736⟩,⟨Z1797,(R Z5146 u86 86),Z1797,Z1797⟩,⟨(R Z2608 u122 122),(R Z6316 u95 95),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3540,Z7233,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3596,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z791,Z4546,Z791,Z791⟩,⟨(R u4 Z1837 4),(R Z5191 u86 86),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2668,(R Z6416 u95 95),Z2668,Z2668⟩⟩,⟨⟨(R u68 Z173 68),Z3808,(R (R Z7566 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u117 Z1062 117),(R (R Z4765 u78 78) u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u111 Z2012 111),(R Z5479 u91 91),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2821 53),Z6732,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4043 u78 78),(R (R Z7783 u46 46) u95 95),(R u68 Z377 68)⟩,⟨(R u90 Z1328 90),(R Z4897 u78 78),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u111 Z2220 111),Z5705,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z3036 121),Z6902,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u45 Z603 45),Z4246,(R u45 Z603 45),(R u45 Z603 45)⟩,⟨Z1571,Z5042,Z1571,Z1571⟩,⟨(R u111 (R Z2450 u109 109) 111),Z6074,(R u111 (R Z2450 u109 109) 111),(R u111 (R Z2450 u109 109) 111)⟩,⟨Z3380,(R (R Z7081 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R (R Z7342 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z877,Z4656,Z877,Z877⟩,⟨(R u53 (R u45 Z1885 45) 53),Z5230,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u120 Z2705 120),(R Z6518 u46 46),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u65 Z219 65),Z3873,(R (R Z7601 u46 46) u95 95),(R u65 Z219 65)⟩,⟨Z1129,(R (R Z4802 u78 78) u91 91),Z1129,Z1129⟩,⟨(R Z2056 u56 56),Z5521,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 Z2898 120),Z6769,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4102,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1367,Z4925,Z1367,Z1367⟩,⟨Z2248,Z5800,Z2248,Z2248⟩,⟨Z3098,Z6936,Z3098,Z3098⟩⟩,⟨⟨Z655,(R Z4347 u91 91),Z655,Z655⟩,⟨(R u1 Z1672 1),(R (R Z5090 u86 86) u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u111 Z2487 111),Z6190,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3428,(R Z7140 u95 95),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3722,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z964 u91 91),Z4704,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1955,Z5296,Z1955,Z1955⟩,⟨(R u117 Z2738 117),(R (R (R Z6598 u64 64) u95 95) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z303,(R Z3914 u91 91),(R (R Z7672 u64 64) u128 128),Z303⟩,⟨(R Z1176 u95 95),(R Z4825 u78 78),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u57 (R u45 Z2102 45) 57),Z5556,(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R u57 Z2926 57),Z6816,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z518,(R Z4144 u86 86),Z518,Z518⟩,⟨Z1450,(R Z4965 u91 91),Z1450,Z1450⟩,⟨Z2278,Z5861,Z2278,Z2278⟩,⟨(R (R Z3206 u122 122) u128 128),Z6987,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨Z710,Z4394,Z710,Z710⟩,⟨(R u106 Z1749 106),(R Z5113 u86 86),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2560,(R Z6280 u46 46),Z2560,Z2560⟩,⟨Z3472,Z7192,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3762,Z7462,(R u4 Z157 4)⟩,⟨(R u68 Z999 68),(R Z4742 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1975,(R Z5445 u91 91),Z1975,Z1975⟩,⟨(R u53 Z2759 53),(R (R Z6688 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z3995 u78 78),(R (R Z7737 u46 46) u95 95),(R u4 Z339 4)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R Z4870 u78 78),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨(R (R u106 Z2185 106) u122 122),Z5585,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u57 Z2948 57),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4186 u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1508,Z5003,Z1508,Z1508⟩,⟨(R u106 Z2386 106),Z6006,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3331,Z7042,Z3331,Z3331⟩⟩,⟨⟨(R u111 Z746 111),Z4486,(R u111 Z746 111),(R u111 Z746 111)⟩,⟨Z1805,(R Z5162 u86 86),Z1805,Z1805⟩,⟨Z2623,Z6330,Z2623,Z2623⟩,⟨Z3547,Z7242,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R Z7303 u46 46),(R u1 Z15 1)⟩,⟨(R u96 Z803 96),Z4596,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u68 Z1853 68),(R Z5213 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2691 u56 56),Z6430,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u1 Z180 1),Z3833,(R (R Z7577 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R u117 Z1069 117),(R Z4770 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u111 Z2021 111),(R Z5492 u91 91),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6740,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z387,(R Z4052 u86 86),(R (R Z7792 u46 46) u95 95),Z387⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z4904 u86 86),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2224,Z5722,Z2224,Z2224⟩,⟨Z3052,Z6907,Z3052,Z3052⟩⟩,⟨⟨(R u45 Z619 45),(R Z4314 u91 91),(R u45 Z619 45),(R u45 Z619 45)⟩,⟨(R u96 Z1643 96),Z5049,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2454,(R (R Z6098 u64 64) u128 128),Z2454,Z2454⟩,⟨Z3386,Z7101,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3683,(R Z7353 u95 95),(R u65 Z33 65)⟩,⟨(R u90 Z905 90),Z4668,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u117 Z1903 117),Z5249,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2716,Z6542,Z2716,Z2716⟩⟩,⟨⟨Z242,Z3877,(R (R (R Z7629 u46 46) u64 64) u128 128),Z242⟩,⟨Z1146,(R (R Z4808 u78 78) u91 91),Z1146,Z1146⟩,⟨Z2060,Z5527,Z2060,Z2060⟩,⟨(R (R u120 Z2907 120) u128 128),(R (R Z6778 u64 64) u128 128),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R Z462 u42 42),Z4118,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R Z1415 u26 26) u32 32),Z4931,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2259,Z5810,Z2259,Z2259⟩,⟨(R Z3102 u122 122),(R Z6942 u46 46),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨Z663,(R Z4360 u91 91),Z663,Z663⟩,⟨(R u65 Z1700 65),(R (R Z5096 u86 86) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2495,Z6214,Z2495,Z2495⟩,⟨Z3445,(R (R Z7151 u64 64) u128 128),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3729,(R (R Z7422 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z969 u91 91),Z4724,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1962,Z5310,Z1962,Z1962⟩,⟨(R u117 Z2742 117),(R (R Z6628 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z310,(R Z3975 u78 78),(R (R Z7687 u64 64) u128 128),Z310⟩,⟨(R Z1180 u95 95),(R Z4844 u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u121 Z2123 121),Z5567,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2935 121),Z6824,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z541,(R Z4164 u86 86),Z541,Z541⟩,⟨(R Z1471 u61 61),Z4972,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u106 Z2282 106),Z5954,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3211,(R (R Z7000 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z717,Z4402,Z717,Z717⟩,⟨Z1761,(R Z5132 u86 86),Z1761,Z1761⟩,⟨Z2582,Z6296,Z2582,Z2582⟩,⟨Z3501,(R (R Z7214 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3778,(R Z7475 u46 46),(R u68 Z161 68)⟩,⟨(R u68 Z1008 68),(R Z4748 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1990,(R Z5451 u91 91),Z1990,Z1990⟩,⟨(R u53 Z2763 53),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4006 u78 78),(R Z7750 u46 46),(R u4 Z346 4)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4875 u78 78),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2189,Z5661,Z2189,Z2189⟩,⟨(R u57 Z3001 57),(R (R Z6873 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4197,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1521 u26 26) u32 32),Z5009,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R u111 Z2432 111),(R (R Z6026 u64 64) u128 128),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3341,(R (R Z7052 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z759,Z4502,Z759,Z759⟩,⟨Z1815,(R Z5173 u86 86),Z1815,Z1815⟩,⟨Z2645,(R (R Z6346 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3577,(R Z7253 u46 46),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,Z7321,(R u65 Z21 65)⟩,⟨(R u1 Z814 1),Z4610,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1860 68),(R Z5219 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2695,Z6470,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z202 65),Z3854,Z7586,(R u65 Z202 65)⟩,⟨Z1090,(R Z4777 u78 78),Z1090,Z1090⟩,⟨Z2032,(R Z5497 u91 91),Z2032,Z2032⟩,⟨(R u117 Z2845 117),Z6751,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z396 1),Z4068,(R Z7823 u46 46),(R u1 Z396 1)⟩,⟨Z1346,(R Z4910 u86 86),Z1346,Z1346⟩,⟨Z2230,Z5736,Z2230,Z2230⟩,⟨(R Z3073 u64 64),(R Z6913 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4326 u91 91),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R (R Z5058 u86 86) u91 91),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6110,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3415,(R (R Z7117 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3690,(R Z7363 u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨Z926,Z4682,Z926,Z926⟩,⟨(R Z1919 u109 109),Z5266,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2725 53),Z6552,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z258,Z3881,(R Z7648 u46 46),Z258⟩,⟨Z1154,(R Z4814 u78 78),Z1154,Z1154⟩,⟨(R u120 Z2068 120),Z5533,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R u120 Z2911 120) u128 128),(R Z6789 u46 46),(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨(R u90 Z469 90),(R Z4124 u86 86),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u96 (R u90 Z1431 90) 96),Z4936,(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨Z2267,Z5838,Z2267,Z2267⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6960,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4366 u91 91),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1734 u42 42),(R (R Z5101 u86 86) u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6232 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3455,Z7176,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3737,(R (R Z7443 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u4 Z978 4),Z4730,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1967,(R Z5420 u91 91),Z1967,Z1967⟩,⟨(R u117 Z2747 117),Z6654,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z327,(R (R Z3979 u78 78) u86 86),(R Z7699 u95 95),Z327⟩,⟨Z1185,(R Z4850 u78 78),Z1185,Z1185⟩,⟨(R u106 Z2167 106),Z5572,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2939 121),(R Z6835 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z546,(R Z4169 u86 86),Z546,Z546⟩,⟨Z1481,Z4977,Z1481,Z1481⟩,⟨Z2293,Z5970,Z2293,Z2293⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z7015 u64 64) u128 128),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z731 u47 47),Z4413,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1788,(R Z5139 u86 86),Z1788,Z1788⟩,⟨Z2599,Z6306,Z2599,Z2599⟩,⟨Z3530,(R Z7223 u46 46),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3787,(R (R Z7488 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z4753 u78 78) u86 86) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2003 u47 47),(R Z5458 u91 91),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2784 117),Z6715,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4024 u78 78),(R (R Z7762 u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),(R Z4887 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2204,Z5677,Z2204,Z2204⟩,⟨(R u57 Z3011 57),(R (R Z6883 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4212,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R u90 Z1539 90) 96),Z5026,(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨(R u111 Z2436 111),Z6038,(R u111 Z2436 111),(R u111 Z2436 111)⟩,⟨Z3355,(R Z7064 u46 46),Z3355,Z3355⟩⟩,⟨⟨Z773,Z4518,Z773,Z773⟩,⟨(R u4 Z1822 4),(R Z5178 u86 86),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2658,Z6370,Z2658,Z2658⟩,⟨Z3583,(R (R Z7261 u46 46) u95 95),Z3583,Z3583⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,(R Z7279 u46 46),(R u1 Z5 1)⟩,⟨(R Z783 u32 32),Z4534,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u4 Z1833 4),(R Z5185 u86 86),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2663,Z6406,Z2663,Z2663⟩⟩,⟨⟨(R u68 Z170 68),Z3801,(R (R Z7530 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u53 Z1030 53),(R (R Z4761 u78 78) u86 86),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2009,(R Z5475 u91 91),Z2009,Z2009⟩,⟨(R u53 Z2818 53),Z6725,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4040 u78 78),(R (R (R Z7775 u64 64) u95 95) u128 128),(R u68 Z371 68)⟩,⟨(R u90 Z1322 90),(R Z4893 u78 78),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2215 u47 47),Z5692,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3026 121),(R Z6897 u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z595,Z4236,Z595,Z595⟩,⟨Z1568,Z5039,Z1568,Z1568⟩,⟨(R u111 Z2447 111),Z6054,(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3375,Z7075,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3645,(R Z7334 u95 95),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),Z4650,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z5226,Z1871,Z1871⟩,⟨Z2701,Z6502,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z213 65),Z3863,(R Z7598 u95 95),(R u65 Z213 65)⟩,⟨Z1100,(R Z4783 u78 78),Z1100,Z1100⟩,⟨Z2052,(R Z5506 u91 91),Z2052,Z2052⟩,⟨(R u120 Z2892 120),Z6764,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4096,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1363,(R Z4919 u86 86),Z1363,Z1363⟩,⟨Z2239,Z5751,Z2239,Z2239⟩,⟨Z3086,(R Z6928 u46 46),Z3086,Z3086⟩⟩,⟨⟨(R Z651 u109 109),(R Z4344 u91 91),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5071 u86 86),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u111 Z2482 111),Z6170,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3424,(R Z7133 u46 46),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3718,(R (R Z7382 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z947,Z4697,Z947,Z947⟩,⟨(R Z1949 u46 46),Z5284,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2735 53),(R (R Z6586 u46 46) u95 95),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z281,Z3886,Z7662,Z281⟩,⟨Z1162,(R Z4821 u78 78),Z1162,Z1162⟩,⟨Z2078,Z5541,Z2078,Z2078⟩,⟨(R u57 Z2920 57),(R Z6809 u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z514,(R Z4134 u86 86),Z514,Z514⟩,⟨(R u96 Z1439 96),(R Z4960 u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 Z2272 106),Z5851,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),Z6975,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z706,Z4380,Z706,Z706⟩,⟨(R u106 Z1743 106),(R Z5109 u86 86),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6272,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3469,(R (R Z7187 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3758,(R (R Z7457 u46 46) u95 95),(R u4 Z153 4)⟩,⟨(R u4 Z987 4),(R Z4737 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1972,(R Z5428 u91 91),Z1972,Z1972⟩,⟨(R u117 Z2752 117),(R Z6674 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z333,(R (R Z3992 u78 78) u91 91),(R Z7723 u46 46),Z333⟩,⟨(R u96 Z1216 96),(R Z4857 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2177 106),Z5579,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2944 121),(R Z6850 u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4182 u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1498,Z4999,Z1498,Z1498⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z5992,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3319,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u111 Z738 111),Z4420,(R u111 Z738 111),(R u111 Z738 111)⟩,⟨Z1799,(R Z5147 u86 86),Z1799,Z1799⟩,⟨(R Z2610 u122 122),Z6322,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3543,(R (R Z7237 u64 64) u128 128),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3603,Z7297,(R u1 Z12 1)⟩,⟨(R u96 Z792 96),Z4548,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u4 Z1838 4),(R Z5192 u86 86),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2670,Z6418,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z174 68),Z3809,Z7567,(R u68 Z174 68)⟩,⟨(R u117 Z1064 117),(R (R Z4766 u78 78) u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u111 Z2014 111),(R Z5480 u91 91),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u53 Z2822 53),Z6733,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4044 u78 78),(R (R (R Z7786 u64 64) u95 95) u128 128),(R u68 Z378 68)⟩,⟨(R u90 Z1331 90),(R Z4901 u78 78),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u111 Z2221 111),Z5706,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z3037 121),Z6903,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u45 Z609 45),Z4248,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1572,Z5044,Z1572,Z1572⟩,⟨(R u111 (R Z2451 u109 109) 111),Z6078,(R u111 (R Z2451 u109 109) 111),(R u111 (R Z2451 u109 109) 111)⟩,⟨Z3382,Z7083,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3671,(R Z7344 u95 95),(R u65 Z30 65)⟩,⟨(R Z885 u26 26),Z4662,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u53 (R u45 Z1888 45) 53),Z5232,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨Z2706,(R (R Z6530 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨Z225,Z3874,(R (R (R Z7604 u64 64) u95 95) u128 128),Z225⟩,⟨Z1134,(R (R Z4804 u78 78) u91 91),Z1134,Z1134⟩,⟨Z2057,Z5523,Z2057,Z2057⟩,⟨(R u120 Z2901 120),(R Z6770 u95 95),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4104,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1394,Z4926,Z1394,Z1394⟩,⟨Z2249,Z5801,Z2249,Z2249⟩,⟨(R (R Z3099 u122 122) u128 128),(R Z6937 u95 95),(R (R Z3099 u122 122) u128 128),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨Z657,(R Z4350 u91 91),Z657,Z657⟩,⟨(R u65 Z1689 65),(R (R Z5091 u86 86) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2489 111),Z6194,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3430,(R (R Z7141 u46 46) u95 95),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3725,Z7412,(R u4 (R u1 Z90 1) 4)⟩,⟨Z966,Z4705,Z966,Z966⟩,⟨Z1957,Z5297,Z1957,Z1957⟩,⟨(R u117 Z2739 117),(R (R (R Z6600 u64 64) u95 95) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z304,Z3963,(R (R Z7677 u64 64) u128 128),Z304⟩,⟨(R Z1177 u95 95),(R Z4838 u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5557,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2927 57),(R (R Z6817 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z526,(R Z4146 u86 86),Z526,Z526⟩,⟨Z1461,Z4967,Z1461,Z1461⟩,⟨(R u106 Z2279 106),Z5862,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R Z3207 u122 122) u128 128),(R (R Z6991 u64 64) u128 128),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨Z711,Z4396,Z711,Z711⟩,⟨Z1750,(R Z5114 u86 86),Z1750,Z1750⟩,⟨Z2574,(R (R Z6290 u64 64) u128 128),Z2574,Z2574⟩,⟨Z3481,(R Z7193 u95 95),Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3763,Z7468,(R u4 Z158 4)⟩,⟨(R u68 Z1002 68),(R Z4744 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1976,(R Z5447 u91 91),Z1976,Z1976⟩,⟨(R u53 Z2760 53),(R Z6694 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3996 u78 78),(R Z7739 u95 95),(R u4 Z340 4)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z4871 u78 78),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R (R u106 Z2186 106) u122 122),Z5586,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u57 Z2951 57),(R (R Z6862 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4188 u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1509,Z5005,Z1509,Z1509⟩,⟨Z2388,Z6010,Z2388,Z2388⟩,⟨Z3335,Z7043,Z3335,Z3335⟩⟩,⟨⟨(R u111 Z749 111),Z4490,(R u111 Z749 111),(R u111 Z749 111)⟩,⟨Z1808,(R Z5163 u86 86),Z1808,Z1808⟩,⟨Z2634,(R Z6334 u46 46),Z2634,Z2634⟩,⟨Z3550,(R Z7244 u46 46),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,(R (R Z7306 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u96 Z804 96),Z4598,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1854 68),(R Z5215 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2692 u56 56),(R (R Z6446 u64 64) u128 128),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u1 Z181 1),Z3835,Z7578,(R u1 Z181 1)⟩,⟨(R Z1070 u86 86),(R Z4772 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u111 Z2023 111),(R Z5493 u91 91),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6744 u46 46),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4056,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u1 Z389 1)⟩,⟨(R (R u90 Z1339 90) u122 122),(R (R Z4906 u86 86) u91 91),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2225,Z5723,Z2225,Z2225⟩,⟨Z3066,(R Z6908 u95 95),Z3066,Z3066⟩⟩,⟨⟨Z620,(R Z4316 u91 91),Z620,Z620⟩,⟨(R u96 Z1644 96),Z5054,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2472,(R (R Z6100 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3390,(R (R Z7106 u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,(R Z7358 u46 46),(R u65 Z34 65)⟩,⟨(R Z913 u86 86),Z4672,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u117 Z1907 117),Z5251,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2721 53),Z6546,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z248,Z3878,Z7638,Z248⟩,⟨Z1150,(R (R Z4810 u78 78) u91 91),Z1150,Z1150⟩,⟨(R u120 Z2062 120),Z5529,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u120 Z2908 120),Z6783,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z4120,(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R Z1418 u26 26),Z4932,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2261,Z5814,Z2261,Z2261⟩,⟨(R (R Z3104 u122 122) u128 128),(R (R Z6945 u64 64) u128 128),(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨Z664,(R Z4361 u91 91),Z664,Z664⟩,⟨Z1706,(R (R Z5097 u86 86) u91 91),Z1706,Z1706⟩,⟨Z2498,(R Z6218 u46 46),Z2498,Z2498⟩,⟨Z3446,(R (R Z7157 u64 64) u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3732,(R Z7430 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z970,Z4726,Z970,Z970⟩,⟨Z1963,Z5311,Z1963,Z1963⟩,⟨(R u117 Z2743 117),Z6646,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z315,(R Z3976 u78 78),(R Z7688 u95 95),Z315⟩,⟨(R Z1181 u95 95),(R Z4846 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u121 Z2125 121),Z5569,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2936 121),(R Z6825 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4165 u86 86),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1472 u61 61),Z4973,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u106 Z2284 106),Z5958,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7004 u95 95),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z719,Z4404,Z719,Z719⟩,⟨Z1765,(R Z5135 u86 86),Z1765,Z1765⟩,⟨Z2583,Z6298,Z2583,Z2583⟩,⟨Z3503,Z7217,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3780,(R (R Z7478 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u68 Z1010 68),(R Z4749 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1998 u47 47),(R Z5452 u91 91),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R (R Z6710 u64 64) u128 128),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4008 u78 78),(R (R Z7753 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4883 u78 78),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2191,Z5662,Z2191,Z2191⟩,⟨(R u57 Z3002 57),(R (R Z6877 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4198,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 (R u90 Z1527 90) 96),Z5010,(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨(R u111 Z2433 111),(R (R Z6028 u64 64) u128 128),(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3351,Z7053,Z3351,Z3351⟩⟩,⟨⟨Z760,Z4506,Z760,Z760⟩,⟨Z1816,(R Z5175 u86 86),Z1816,Z1816⟩,⟨Z2646,(R (R Z6348 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3579,(R (R Z7256 u64 64) u128 128),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,Z7322,(R u65 Z22 65)⟩,⟨Z833,Z4614,Z833,Z833⟩,⟨(R u68 Z1862 68),(R Z5220 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 Z2697 120),(R Z6478 u46 46),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u65 Z206 65),Z3858,(R (R Z7587 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1091,(R Z4778 u78 78),Z1091,Z1091⟩,⟨Z2035,(R Z5498 u91 91),Z2035,Z2035⟩,⟨(R u117 Z2846 117),Z6752,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4076,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1347,(R Z4914 u86 86),Z1347,Z1347⟩,⟨(R u111 Z2232 111),Z5740,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R Z3074 u64 64),(R (R Z6916 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4328 u91 91),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5059 u86 86),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6146,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3417,(R Z7119 u95 95),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3691,(R Z7364 u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨Z935,Z4686,Z935,Z935⟩,⟨Z1924,Z5267,Z1924,Z1924⟩,⟨(R u53 Z2728 53),(R Z6556 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3882,(R (R Z7651 u64 64) u128 128),(R (R Z275 u78 78) u86 86)⟩,⟨Z1155,(R Z4815 u78 78),Z1155,Z1155⟩,⟨(R u120 Z2070 120),Z5535,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z2914 57),(R (R Z6792 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R (R Z4129 u86 86) u91 91),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨(R u96 (R u90 Z1432 90) 96),(R Z4952 u91 91),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨(R Z2268 u42 42),Z5842,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3158,(R Z6962 u95 95),Z3158,Z3158⟩⟩,⟨⟨(R Z676 u46 46),(R Z4368 u91 91),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1736 u42 42),(R Z5103 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6234,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3456,Z7178,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3738,(R Z7444 u95 95),(R u4 Z147 4)⟩,⟨(R u4 Z980 4),Z4732,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1968,(R Z5422 u91 91),Z1968,Z1968⟩,⟨(R u117 Z2748 117),(R Z6658 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z328,(R (R Z3980 u78 78) u86 86),(R Z7700 u95 95),Z328⟩,⟨(R Z1203 u32 32),(R Z4852 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2169 106),Z5574,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2940 121),(R (R Z6838 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4170 u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1490,Z4978,Z1490,Z1490⟩,⟨(R u45 Z2313 45),Z5974,(R u45 Z2313 45),(R u45 Z2313 45)⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z7021 u64 64) u128 128),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z732,Z4414,Z732,Z732⟩,⟨Z1789,(R Z5141 u86 86),Z1789,Z1789⟩,⟨Z2602,Z6310,Z2602,Z2602⟩,⟨Z3531,(R (R Z7226 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3789,Z7494,(R u68 Z166 68)⟩,⟨(R u68 Z1016 68),(R (R Z4754 u78 78) u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2004,(R Z5461 u91 91),Z2004,Z2004⟩,⟨(R u117 Z2785 117),Z6716,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4026 u78 78),(R Z7764 u46 46),(R u68 Z361 68)⟩,⟨(R u90 Z1315 90),(R Z4888 u78 78),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2210 u47 47),Z5678,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3012 57),Z6884,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4220,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1564,Z5027,Z1564,Z1564⟩,⟨(R u111 Z2437 111),Z6042,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3357,(R (R Z7067 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R Z779 u32 32),Z4520,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u4 Z1825 4),(R Z5180 u86 86),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2659,Z6374,Z2659,Z2659⟩,⟨Z3585,(R (R (R Z7264 u64 64) u95 95) u128 128),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3594,(R (R Z7282 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R Z784 u32 32),Z4536,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1834 4),(R Z5186 u86 86),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2665,Z6410,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z171 68),Z3803,(R (R (R Z7538 u64 64) u95 95) u128 128),(R u68 Z171 68)⟩,⟨(R u53 Z1032 53),(R (R Z4762 u78 78) u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2010,(R Z5476 u91 91),Z2010,Z2010⟩,⟨(R u53 Z2819 53),(R Z6727 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4041 u78 78),(R (R Z7778 u46 46) u95 95),(R u68 Z372 68)⟩,⟨(R u90 Z1325 90),(R Z4895 u78 78),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u111 Z2216 111),Z5697,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z3027 121),(R (R Z6900 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z599,Z4242,Z599,Z599⟩,⟨Z1569,Z5040,Z1569,Z1569⟩,⟨(R u111 (R Z2448 u109 109) 111),Z6058,(R u111 (R Z2448 u109 109) 111),(R u111 (R Z2448 u109 109) 111)⟩,⟨Z3376,Z7076,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3647,Z7338,(R u65 Z27 65)⟩,⟨Z859,Z4652,Z859,Z859⟩,⟨(R u53 Z1874 53),Z5228,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2703 120),Z6510,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u65 Z214 65),Z3866,(R Z7599 u95 95),(R u65 Z214 65)⟩,⟨Z1101,(R (R Z4799 u78 78) u91 91),Z1101,Z1101⟩,⟨(R Z2053 u56 56),(R Z5507 u91 91),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 Z2895 120),Z6766,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4098,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1365,(R Z4920 u86 86),Z1365,Z1365⟩,⟨Z2242,Z5752,Z2242,Z2242⟩,⟨Z3087,(R (R Z6931 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z653,(R Z4345 u91 91),Z653,Z653⟩,⟨Z1659,(R Z5072 u86 86),Z1659,Z1659⟩,⟨(R u111 Z2484 111),Z6174,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3425,(R (R Z7136 u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3719,(R (R Z7387 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z950,Z4701,Z950,Z950⟩,⟨Z1952,Z5293,Z1952,Z1952⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z6588 u46 46) u95 95),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z301,(R Z3894 u78 78),(R (R Z7666 u64 64) u128 128),Z301⟩,⟨Z1165,(R Z4823 u78 78),Z1165,Z1165⟩,⟨Z2083,Z5552,Z2083,Z2083⟩,⟨(R u57 Z2921 57),Z6812,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z515,(R Z4136 u86 86),Z515,Z515⟩,⟨Z1447,(R Z4963 u91 91),Z1447,Z1447⟩,⟨Z2273,Z5852,Z2273,Z2273⟩,⟨(R (R Z3183 u46 46) u61 61),(R Z6978 u46 46),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨Z707,Z4386,Z707,Z707⟩,⟨Z1744,(R Z5110 u86 86),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6276,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3470,Z7189,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3759,(R (R (R Z7460 u64 64) u95 95) u128 128),(R u4 Z154 4)⟩,⟨(R u4 Z989 4),(R Z4739 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1973,(R Z5429 u91 91),Z1973,Z1973⟩,⟨Z2753,Z6682,Z2753,Z2753⟩⟩,⟨⟨Z334,(R Z3993 u78 78),(R (R Z7726 u64 64) u128 128),Z334⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z4858 u78 78),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u106 Z2180 106),Z5580,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z6851 u95 95),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4184 u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1499 u95 95),Z5000,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),(R Z5994 u95 95),(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨Z3321,(R (R Z7036 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u111 Z740 111),Z4472,(R u111 Z740 111),(R u111 Z740 111)⟩,⟨Z1802,(R Z5158 u86 86),Z1802,Z1802⟩,⟨(R Z2611 u122 122),Z6326,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3545,Z7238,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3611,(R Z7298 u95 95),(R u1 Z13 1)⟩,⟨Z793,Z4550,Z793,Z793⟩,⟨(R u68 Z1848 68),(R Z5208 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2675,Z6422,Z2675,Z2675⟩⟩,⟨⟨Z175,Z3823,(R Z7574 u46 46),Z175⟩,⟨(R u117 Z1065 117),(R (R Z4767 u78 78) u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u111 Z2018 111),(R Z5488 u91 91),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6738,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4046 u78 78),(R (R Z7787 u46 46) u95 95),(R u68 Z379 68)⟩,⟨(R (R u90 Z1336 90) u122 122),(R Z4902 u78 78),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R u111 Z2222 111),Z5707,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z3039 121),Z6904,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u45 Z615 45),Z4250,(R u45 Z615 45),(R u45 Z615 45)⟩,⟨Z1573,Z5045,Z1573,Z1573⟩,⟨(R u111 Z2452 111),(R Z6086 u46 46),(R u111 Z2452 111),(R u111 Z2452 111)⟩,⟨Z3384,(R Z7086 u95 95),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R Z7349 u46 46),(R u65 Z31 65)⟩,⟨(R u90 Z892 90),Z4664,(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u53 (R u45 Z1891 45) 53),Z5233,(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u120 Z2709 120),(R (R Z6532 u64 64) u128 128),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z228,Z3875,(R (R Z7622 u64 64) u128 128),Z228⟩,⟨Z1135,(R (R Z4806 u78 78) u91 91),Z1135,Z1135⟩,⟨Z2058,Z5525,Z2058,Z2058⟩,⟨(R u120 Z2904 120),Z6774,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z436,Z4114,Z436,Z436⟩,⟨Z1403,Z4928,Z1403,Z1403⟩,⟨Z2250,Z5806,Z2250,Z2250⟩,⟨(R (R Z3100 u122 122) u128 128),Z6940,(R (R Z3100 u122 122) u128 128),(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨Z658,(R Z4352 u91 91),Z658,Z658⟩,⟨(R u65 Z1692 65),(R (R Z5093 u86 86) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2491,(R Z6198 u95 95),Z2491,Z2491⟩,⟨Z3441,(R (R (R Z7144 u64 64) u95 95) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3726,Z7415,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z967 u91 91),Z4708,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1959,Z5304,Z1959,Z1959⟩,⟨(R u117 Z2740 117),Z6602,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z306,Z3966,(R (R Z7681 u64 64) u128 128),Z306⟩,⟨Z1178,(R Z4840 u78 78),Z1178,Z1178⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5558,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2928 57),Z6818,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z532,(R Z4148 u86 86),Z532,Z532⟩,⟨(R Z1469 u61 61),Z4968,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u106 Z2280 106),Z5868,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3208 u128 128),(R Z6992 u95 95),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z713,Z4398,Z713,Z713⟩,⟨(R u106 Z1752 106),(R Z5129 u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2576,(R (R Z6292 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3489,(R Z7198 u46 46),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3764,(R Z7470 u46 46),(R u68 Z159 68)⟩,⟨(R u68 Z1004 68),(R Z4745 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1977,(R Z5448 u91 91),Z1977,Z1977⟩,⟨(R u53 Z2761 53),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4002 u78 78),(R (R (R Z7740 u64 64) u95 95) u128 128),(R u4 Z341 4)⟩,⟨Z1235,(R Z4873 u78 78),Z1235,Z1235⟩,⟨(R (R u106 Z2187 106) u122 122),Z5654,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z2999,(R Z6865 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z566 4),(R Z4194 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1510,Z5006,Z1510,Z1510⟩,⟨(R u106 Z2391 106),(R Z6014 u46 46),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3337,(R Z7044 u95 95),Z3337,Z3337⟩⟩,⟨⟨(R Z752 u95 95),Z4493,(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1813,(R Z5164 u86 86),Z1813,Z1813⟩,⟨Z2635,(R Z6336 u46 46),Z2635,Z2635⟩,⟨Z3574,(R (R Z7247 u64 64) u128 128),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R Z7311 u95 95),(R u1 Z18 1)⟩,⟨(R Z806 u78 78),Z4601,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u68 Z1857 68),(R Z5216 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2693 120),(R (R Z6448 u64 64) u128 128),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u1 Z186 1),Z3837,Z7582,(R u1 Z186 1)⟩,⟨Z1087,(R Z4773 u78 78),Z1087,Z1087⟩,⟨Z2026,(R Z5494 u91 91),Z2026,Z2026⟩,⟨(R u117 Z2843 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4062 u91 91),(R (R (R Z7796 u64 64) u95 95) u128 128),(R u1 Z392 1)⟩,⟨(R (R u90 Z1340 90) u122 122),(R Z4907 u86 86),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R u111 Z2226 111),Z5724,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3068,Z6910,Z3068,Z3068⟩⟩,⟨⟨Z637,(R Z4322 u91 91),Z637,Z637⟩,⟨(R u96 Z1646 96),Z5055,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6106,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3412,(R Z7109 u95 95),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z35,Z3686,(R (R Z7361 u64 64) u128 128),Z35⟩,⟨Z917,Z4673,Z917,Z917⟩,⟨(R u117 Z1909 117),Z5259,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2722 53),Z6548,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z249,Z3879,Z7641,Z249⟩,⟨Z1151,(R (R Z4811 u78 78) u91 91),Z1151,Z1151⟩,⟨(R u120 Z2064 120),Z5530,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R u120 Z2909 120) u128 128),(R Z6784 u95 95),(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨(R (R Z465 u26 26) u42 42),(R Z4121 u86 86),(R (R Z465 u26 26) u42 42),(R (R Z465 u26 26) u42 42)⟩,⟨(R Z1419 u32 32),Z4934,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2264 u42 42),Z5815,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6946,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z666,(R Z4362 u91 91),Z666,Z666⟩,⟨Z1712,(R (R Z5099 u86 86) u91 91),Z1712,Z1712⟩,⟨(R Z2506 u128 128),Z6226,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3451,(R (R Z7162 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3733,(R (R Z7433 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z973 4),Z4728,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1965,Z5312,Z1965,Z1965⟩,⟨(R u117 Z2744 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z317,(R (R Z3977 u78 78) u86 86),(R Z7693 u46 46),Z317⟩,⟨Z1182,(R Z4847 u78 78),Z1182,Z1182⟩,⟨(R u106 Z2164 106),Z5570,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2937 121),(R (R Z6828 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4166 u86 86),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1473 u61 61),Z4974,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2285,Z5962,Z2285,Z2285⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7005 u46 46) u95 95),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z722,Z4410,Z722,Z722⟩,⟨Z1782,(R Z5136 u86 86),Z1782,Z1782⟩,⟨Z2585,Z6302,Z2585,Z2585⟩,⟨Z3505,(R Z7218 u95 95),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3784,(R (R Z7482 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u68 Z1012 68),(R Z4750 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2001 u47 47),(R Z5455 u91 91),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R (R Z6712 u64 64) u128 128),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4014 u78 78),(R (R Z7758 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4884 u78 78),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2193,Z5674,Z2193,Z2193⟩,⟨(R u57 Z3003 57),(R Z6879 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4200,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1530 96),Z5011,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u111 Z2434 111),Z6033,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3352,Z7058,Z3352,Z3352⟩⟩,⟨⟨Z762,Z4508,Z762,Z762⟩,⟨Z1817,(R Z5176 u86 86),Z1817,Z1817⟩,⟨Z2648,Z6350,Z2648,Z2648⟩,⟨Z3581,(R Z7259 u95 95),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R Z7323 u95 95),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),Z4616,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1863 68),(R Z5221 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 Z2698 120),(R (R Z6490 u64 64) u128 128),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u65 Z207 65),Z3859,(R Z7588 u95 95),(R u65 Z207 65)⟩,⟨Z1093,(R Z4779 u78 78),Z1093,Z1093⟩,⟨Z2039,(R Z5500 u91 91),Z2039,Z2039⟩,⟨(R u117 Z2847 117),Z6754,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z402 1),Z4080,(R (R Z7832 u64 64) u128 128),(R u1 Z402 1)⟩,⟨Z1349,(R Z4915 u86 86),Z1349,Z1349⟩,⟨(R u111 Z2233 111),Z5742,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R Z3075 u64 64),Z6920,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4334 u91 91),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5066 u86 86),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6150,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3418,(R Z7124 u46 46),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3692,(R Z7365 u95 95),(R u4 (R u1 Z39 1) 4)⟩,⟨Z938,Z4688,Z938,Z938⟩,⟨Z1937,Z5278,Z1937,Z1937⟩,⟨(R u53 Z2729 53),(R (R Z6566 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3883,(R Z7655 u95 95),(R Z277 u86 86)⟩,⟨Z1156,(R Z4817 u78 78),Z1156,Z1156⟩,⟨(R u120 Z2072 120),Z5537,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2916 57),Z6798,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R (R Z4130 u86 86) u91 91),(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z4954 u91 91),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u106 Z2269 106),Z5844,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R Z6967 u46 46),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z677 u46 46),Z4374,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1738 u42 42),(R Z5104 u86 86),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6254,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3458,(R Z7179 u95 95),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3739,(R Z7449 u46 46),(R u4 Z148 4)⟩,⟨(R u4 Z982 4),(R (R Z4733 u78 78) u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1969,(R Z5424 u91 91),Z1969,Z1969⟩,⟨(R u117 Z2749 117),Z6666,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z329,(R Z3982 u78 78),(R (R Z7701 u46 46) u95 95),Z329⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z4853 u78 78),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u106 Z2171 106),Z5575,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2941 121),(R Z6839 u95 95),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4178 u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1495 u95 95),Z4991,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z5978,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨(R u111 Z3254 111),(R (R Z7026 u64 64) u128 128),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z733,Z4416,Z733,Z733⟩,⟨Z1790,(R Z5142 u86 86),Z1790,Z1790⟩,⟨Z2605,Z6312,Z2605,Z2605⟩,⟨Z3534,Z7230,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3791,Z7499,(R u68 Z167 68)⟩,⟨Z1018,(R (R Z4756 u78 78) u86 86),Z1018,Z1018⟩,⟨(R u111 Z2005 111),(R Z5462 u91 91),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2787 117),Z6718,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4028 u78 78),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R u90 Z1317 90),(R Z4889 u78 78),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2212 u47 47),Z5679,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3013 57),Z6886,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4228,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1565,Z5028,Z1565,Z1565⟩,⟨(R u111 Z2444 111),Z6044,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3359,Z7071,Z3359,Z3359⟩⟩,⟨⟨Z780,Z4526,Z780,Z780⟩,⟨(R u4 Z1827 4),(R Z5181 u86 86),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2660,Z6378,Z2660,Z2660⟩,⟨Z3586,(R (R Z7271 u64 64) u128 128),Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3595,(R (R Z7286 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u96 Z790 96),Z4542,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u4 Z1836 4),(R Z5190 u86 86),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2666,(R Z6414 u95 95),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z172 68),Z3806,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u53 Z1038 53),(R (R Z4763 u78 78) u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u111 Z2011 111),(R Z5478 u91 91),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u53 Z2820 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4042 u78 78),(R (R (R Z7781 u64 64) u95 95) u128 128),(R u68 Z373 68)⟩,⟨(R u90 Z1326 90),(R Z4896 u78 78),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2217,Z5701,Z2217,Z2217⟩,⟨(R u121 Z3028 121),Z6901,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z602,Z4244,Z602,Z602⟩,⟨Z1570,Z5041,Z1570,Z1570⟩,⟨(R u111 (R Z2449 u109 109) 111),Z6062,(R u111 (R Z2449 u109 109) 111),(R u111 (R Z2449 u109 109) 111)⟩,⟨Z3378,(R Z7078 u46 46),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,(R Z7339 u46 46),(R u65 Z28 65)⟩,⟨Z864,Z4654,Z864,Z864⟩,⟨(R u53 (R u45 Z1879 45) 53),Z5229,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u120 Z2704 120),Z6514,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u65 Z218 65),Z3868,(R Z7600 u95 95),(R u65 Z218 65)⟩,⟨Z1102,(R (R Z4801 u78 78) u91 91),Z1102,Z1102⟩,⟨(R Z2055 u56 56),(R Z5508 u91 91),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 Z2897 120),Z6767,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4101,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1366,Z4923,Z1366,Z1366⟩,⟨Z2247,Z5797,Z2247,Z2247⟩,⟨Z3088,Z6933,Z3088,Z3088⟩⟩,⟨⟨Z654,(R Z4346 u91 91),Z654,Z654⟩,⟨(R u1 Z1663 1),(R (R Z5088 u86 86) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2485 111),Z6182,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3427,(R Z7139 u95 95),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z88,Z3721,(R (R Z7391 u64 64) u128 128),Z88⟩,⟨Z956,Z4702,Z956,Z956⟩,⟨Z1954,Z5295,Z1954,Z1954⟩,⟨(R u117 Z2737 117),(R Z6594 u95 95),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z302,(R Z3902 u86 86),Z7668,Z302⟩,⟨Z1174,(R Z4824 u78 78),Z1174,Z1174⟩,⟨(R u57 (R u45 Z2095 45) 57),Z5554,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u57 Z2922 57),(R Z6814 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z517,(R Z4142 u86 86),Z517,Z517⟩,⟨Z1448,(R Z4964 u91 91),Z1448,Z1448⟩,⟨Z2274,Z5856,Z2274,Z2274⟩,⟨(R (R Z3205 u122 122) u128 128),(R (R Z6981 u64 64) u128 128),(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨Z708,Z4388,Z708,Z708⟩,⟨(R u106 Z1746 106),(R Z5112 u86 86),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6278 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3471,Z7191,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3761,Z7461,(R u4 Z155 4)⟩,⟨(R u4 Z990 4),(R Z4740 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1974,(R Z5430 u91 91),Z1974,Z1974⟩,⟨(R u53 Z2758 53),(R (R Z6686 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3994 u78 78),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u120 Z1218 120),(R Z4869 u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R (R u106 Z2183 106) u122 122),Z5584,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 Z2947 57),(R (R Z6852 u46 46) u95 95),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4185 u86 86),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1500,Z5001,Z1500,Z1500⟩,⟨(R u106 Z2385 106),Z6002,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3323,Z7038,Z3323,Z3323⟩⟩,⟨⟨(R u111 Z744 111),Z4478,(R u111 Z744 111),(R u111 Z744 111)⟩,⟨Z1803,(R Z5159 u86 86),Z1803,Z1803⟩,⟨Z2613,Z6328,Z2613,Z2613⟩,⟨Z3546,(R Z7239 u95 95),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,Z7302,(R u1 Z14 1)⟩,⟨(R u96 Z794 96),Z4594,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u68 Z1851 68),(R Z5211 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2681,Z6426,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z176 1),Z3830,Z7576,(R u1 Z176 1)⟩,⟨(R u117 Z1067 117),(R (R Z4769 u78 78) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u111 Z2020 111),(R Z5491 u91 91),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6739 u95 95),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z384,(R Z4048 u78 78),(R (R (R Z7790 u64 64) u95 95) u128 128),Z384⟩,⟨(R (R u90 Z1337 90) u122 122),(R Z4903 u78 78),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2223,Z5718,Z2223,Z2223⟩,⟨(R Z3050 u91 91),Z6905,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u45 Z618 45),Z4252,(R u45 Z618 45),(R u45 Z618 45)⟩,⟨(R Z1574 u32 32),Z5048,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u111 (R Z2453 u109 109) 111),Z6094,(R u111 (R Z2453 u109 109) 111),(R u111 (R Z2453 u109 109) 111)⟩,⟨Z3385,Z7096,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3682,(R (R Z7352 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u90 Z899 90),Z4666,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u117 Z1900 117),Z5234,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2710 120),Z6538,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z236,Z3876,(R (R Z7626 u64 64) u128 128),Z236⟩,⟨Z1137,(R (R Z4807 u78 78) u91 91),Z1137,Z1137⟩,⟨(R u120 Z2059 120),Z5526,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R u120 Z2906 120) u128 128),(R Z6775 u46 46),(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨Z440,Z4116,Z440,Z440⟩,⟨Z1404,Z4930,Z1404,Z1404⟩,⟨Z2252,Z5809,Z2252,Z2252⟩,⟨(R (R Z3101 u122 122) u128 128),Z6941,(R (R Z3101 u122 122) u128 128),(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨Z660,(R Z4358 u91 91),Z660,Z660⟩,⟨(R u65 Z1698 65),(R (R Z5095 u86 86) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2493,Z6206,Z2493,Z2493⟩,⟨Z3443,(R Z7148 u46 46),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3727,Z7417,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z968 u91 91),Z4722,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1961,Z5305,Z1961,Z1961⟩,⟨(R u117 Z2741 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z307,(R Z3973 u78 78),(R (R (R Z7684 u46 46) u64 64) u128 128),Z307⟩,⟨(R Z1179 u95 95),(R Z4842 u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5566,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z6820 u95 95),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4154 u86 86),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1470 u61 61),Z4970,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u106 Z2281 106),Z5872,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3209 u122 122),(R Z6997 u46 46),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z716,Z4400,Z716,Z716⟩,⟨(R u106 Z1755 106),(R Z5131 u86 86),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2581,Z6294,Z2581,Z2581⟩,⟨Z3498,(R (R Z7201 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3776,(R (R Z7473 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R u68 Z1006 68),(R Z4746 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1984,(R Z5449 u91 91),Z1984,Z1984⟩,⟨(R u53 Z2762 53),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4004 u78 78),(R (R Z7747 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R u57 Z1248 57),(R Z4874 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u106 Z2188 106) u122 122),Z5660,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u57 Z3000 57),(R (R Z6868 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4196 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1520,Z5007,Z1520,Z1520⟩,⟨(R (R Z2398 u78 78) u109 109),Z6022,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3339,Z7047,Z3339,Z3339⟩⟩,⟨⟨Z758,Z4496,Z758,Z758⟩,⟨Z1814,(R Z5172 u86 86),Z1814,Z1814⟩,⟨Z2639,Z6342,Z2639,Z2639⟩,⟨Z3575,(R Z7248 u95 95),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R (R Z7319 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z811,Z4604,Z811,Z811⟩,⟨(R u68 Z1859 68),(R Z5217 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2694,Z6466,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z188 1),Z3840,(R Z7584 u46 46),(R u1 Z188 1)⟩,⟨Z1088,(R Z4775 u78 78),Z1088,Z1088⟩,⟨Z2030,(R Z5496 u91 91),Z2030,Z2030⟩,⟨(R u117 Z2844 117),Z6748,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4064 u91 91),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u1 Z395 1)⟩,⟨Z1344,(R Z4909 u86 86),Z1344,Z1344⟩,⟨(R u111 Z2228 111),Z5735,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3072,Z6912,Z3072,Z3072⟩⟩,⟨⟨Z639,(R Z4324 u91 91),Z639,Z639⟩,⟨(R u96 Z1649 96),Z5056,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2476 u46 46) u47 47),Z6109,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3413,(R Z7114 u46 46),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3689,(R Z7362 u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨Z922,Z4674,Z922,Z922⟩,⟨(R u117 Z1913 117),Z5265,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2724 53),Z6550,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z250,Z3880,(R (R Z7642 u64 64) u128 128),Z250⟩,⟨Z1153,(R (R Z4812 u78 78) u91 91),Z1153,Z1153⟩,⟨(R u120 Z2066 120),Z5531,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R (R u120 Z2910 120) u128 128),Z6787,(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨(R (R Z466 u26 26) u42 42),(R Z4122 u86 86),(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨(R (R Z1420 u26 26) u32 32),Z4935,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R Z2266 u42 42),Z5816,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6958 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z669,(R Z4364 u91 91),Z669,Z669⟩,⟨Z1718,(R (R Z5100 u86 86) u91 91),Z1718,Z1718⟩,⟨Z2507,(R (R Z6230 u64 64) u128 128),Z2507,Z2507⟩,⟨Z3452,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3735,(R Z7435 u95 95),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z976 4),Z4729,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1966,(R Z5419 u91 91),Z1966,Z1966⟩,⟨(R u117 Z2745 117),(R (R Z6652 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z321,(R (R Z3978 u78 78) u86 86),(R (R Z7696 u64 64) u128 128),Z321⟩,⟨Z1183,(R Z4848 u78 78),Z1183,Z1183⟩,⟨(R u106 Z2166 106),Z5571,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2938 121),(R Z6830 u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4167 u86 86),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1479,Z4976,Z1479,Z1479⟩,⟨Z2287,Z5966,Z2287,Z2287⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z7008 u64 64) u95 95) u128 128),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z730 u47 47),Z4412,(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1787,(R Z5137 u86 86),Z1787,Z1787⟩,⟨Z2598,Z6304,Z2598,Z2598⟩,⟨Z3527,Z7221,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3786,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u68 Z1013 68),(R (R Z4751 u78 78) u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2002 u47 47),(R Z5457 u91 91),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6714,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4016 u78 78),(R Z7759 u46 46),(R u4 Z352 4)⟩,⟨(R u121 Z1279 121),(R Z4886 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,Z5675,Z2198,Z2198⟩,⟨(R u57 Z3010 57),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4208,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u90 Z1533 90),Z5022,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u111 Z2435 111),Z6034,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3353,(R Z7059 u95 95),Z3353,Z3353⟩⟩,⟨⟨Z771,Z4510,Z771,Z771⟩,⟨Z1818,(R Z5177 u86 86),Z1818,Z1818⟩,⟨Z2649,Z6362,Z2649,Z2649⟩,⟨Z3582,(R Z7260 u95 95),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R Z7328 u46 46),(R u65 Z24 65)⟩,⟨(R u65 Z843 65),Z4618,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1864 68),Z5223,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2699 120),(R (R Z6492 u64 64) u128 128),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u65 Z208 65),Z3860,(R Z7593 u46 46),(R u65 Z208 65)⟩,⟨Z1097,(R Z4781 u78 78),Z1097,Z1097⟩,⟨Z2041,(R Z5501 u91 91),Z2041,Z2041⟩,⟨(R u117 Z2848 117),(R Z6755 u95 95),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4086,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1353,(R Z4916 u86 86),Z1353,Z1353⟩,⟨(R u111 Z2234 111),Z5745,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3076,(R Z6923 u95 95),Z3076,Z3076⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4336 u91 91),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5067 u86 86),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6154 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3420,(R (R Z7127 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3696,(R (R Z7366 u46 46) u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨Z941,Z4690,Z941,Z941⟩,⟨(R Z1945 u46 46),Z5282,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2731 53),(R (R Z6568 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3884,(R (R Z7656 u46 46) u95 95),(R (R Z279 u78 78) u86 86)⟩,⟨Z1158,(R Z4819 u78 78),Z1158,Z1158⟩,⟨(R u120 Z2073 120),Z5539,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z2917 57),(R (R Z6805 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z493,(R (R Z4132 u86 86) u91 91),Z493,Z493⟩,⟨(R u90 Z1436 90),(R Z4955 u91 91),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u106 Z2270 106),Z5845,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z6970 u64 64) u128 128),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z678 u46 46),Z4376,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1739,(R Z5106 u86 86),Z1739,Z1739⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6256,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3462,Z7183,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3741,(R (R Z7452 u64 64) u128 128),(R u4 Z150 4)⟩,⟨(R u4 Z984 4),(R Z4734 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1970,(R Z5425 u91 91),Z1970,Z1970⟩,⟨(R u117 Z2750 117),(R (R Z6670 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z330,(R Z3984 u78 78),(R (R (R Z7704 u64 64) u95 95) u128 128),Z330⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z4854 u78 78),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u106 Z2173 106),Z5576,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2942 121),(R Z6844 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4180 u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1496 u95 95),Z4993,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z5986,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨(R (R Z3259 u95 95) u128 128),(R Z7027 u46 46),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R u111 Z735 111),Z4417,(R u111 Z735 111),(R u111 Z735 111)⟩,⟨Z1796,(R Z5145 u86 86),Z1796,Z1796⟩,⟨(R Z2607 u122 122),(R Z6314 u95 95),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3538,Z7231,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3792,(R (R Z7511 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1023,(R (R Z4757 u78 78) u86 86),Z1023,Z1023⟩,⟨Z2007,(R Z5463 u91 91),Z2007,Z2007⟩,⟨Z2806,Z6720,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z366 68),(R Z4029 u78 78),(R (R Z7768 u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R u90 Z1319 90),(R Z4891 u78 78),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2213,Z5690,Z2213,Z2213⟩,⟨(R u57 Z3014 57),Z6887,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4230,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1566,Z5036,Z1566,Z1566⟩,⟨(R u111 Z2445 111),Z6046,(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3372,Z7072,Z3372,Z3372⟩⟩,⟨⟨(R Z781 u32 32),Z4530,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u4 Z1828 4),(R Z5182 u86 86),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2661,(R (R Z6398 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3589,(R Z7274 u46 46),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36940 ok36940)
