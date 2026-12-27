import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s32340 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490125) (lf 155653) (lf 155653)) (node (lf 12416589993) (lf 119858310889516) (lf 12416589993) (lf 12416589993)) (node (lf 14027399367) (lf 8412697184591615311930) (lf 14027399367) (lf 14027399367)) (node (lf 1958125) (lf 8560117989505461846028) (lf 1958125) (lf 1958125))) (node (node (lf 1812062219) (lf 3449251) (lf 1812062219) (lf 1812062219)) (node (lf 131403519221927) (lf 138552290541646) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843434513) (lf 1035953265466703956) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194289) (lf 127553281785876) (lf 16175194289) (lf 16175194289))) (node (node (lf 14161207443) (lf 981879285692973100) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 927836086876094508) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430036119) (lf 1022408384273760268) (lf 14430036119) (lf 14430036119)) (node (lf 66527500640313) (lf 96768029491236) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 156132396138508) (lf 113258623828046) (lf 156132396138508) (lf 156132396138508)) (node (lf 140200551866543) (lf 8855473078959908634670) (lf 140200551866543) (lf 140200551866543)) (node (lf 827491) (lf 1022424879364341808) (lf 827491) (lf 827491)) (lf 3211543))) (node (node (node (lf 1204363) (lf 3293529) (lf 1204363) (lf 1204363)) (node (lf 12550758563) (lf 125356003328046) (lf 12550758563) (lf 12550758563)) (node (lf 14698520779) (lf 963882476215369804) (lf 14698520779) (lf 14698520779)) (node (lf 7584194605) (lf 7674566188674247294990) (lf 7584194605) (lf 7584194605))) (node (node (lf 112711552835723) (lf 3441023) (lf 112711552835723) (lf 112711552835723)) (node (lf 62125695688749) (lf 14362280022) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353741) (lf 8486511197877514797142) (lf 132506252353741) (lf 132506252353741)) (node (lf 811091) (lf 90170288537626) (lf 811091) (lf 811091))) (node (node (lf 10256777027746147745798) (lf 95666437783598) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1107989974287270038) (lf 8486511174787770613804) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 123159866687688) (lf 1022435872199081998) (lf 123159866687688) (lf 123159866687688)) (node (lf 1711436586065756268) (lf 7969849220534656024624) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 8338730055520019054755) (lf 131950321729620) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 9371864822732938641460) (lf 13624713411) (lf 13624713411)) (node (lf 128108474179749) (lf 124807858847814) (lf 128108474179749) (lf 128108474179749)) (lf 3309863))) (node (node (node (lf 1105927) (lf 3375461) (lf 1105927) (lf 1105927)) (node (lf 103915460059277) (lf 12080578612) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323589) (lf 8486529206778466173004) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906480301) (lf 6493947549655459119124) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187857) (lf 13825515598) (lf 1187857) (lf 1187857)) (node (lf 1080961228892078224) (lf 126459138850916) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14698602707) (lf 9371954915616207143002) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 118757591285786) (lf 1728691) (lf 1728691))) (node (node (lf 10268893333) (lf 981883683873701940) (lf 10268893333) (lf 10268893333)) (node (lf 11585104751532957909018) (lf 837765193840148526) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101288663) (lf 16845537300) (lf 15101288663) (lf 15101288663)) (node (lf 17114718399) (lf 114361557975096) (lf 17114718399) (lf 17114718399))) (node (node (lf 6641602578041397330052) (lf 1135026961791287386) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 918844288368394372) (lf 8412697181293080428596) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394310) (lf 15235481688) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522869))) (node (node (node (lf 1384583) (lf 3408241) (lf 1384583) (lf 1384583)) (node (lf 1433647) (lf 13690896460) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 9371909873022863589454) (lf 14027448523) (lf 14027448523)) (node (lf 17114718439) (lf 846777894947979284) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456909) (lf 1089656) (lf 11879456909) (lf 11879456909)) (node (lf 31339638579237) (lf 783720898799976492) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 9298194966416557129828) (lf 1761367) (lf 1761367)) (node (lf 138554908639412) (lf 8560118000500578123808) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 6107389979) (lf 1080966174076698682) (lf 6107389979) (lf 6107389979)) (node (lf 139100906021045) (lf 1135002771931168814) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843297) (lf 1022424878290599968) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 8560262132181328658494) (lf 3514795) (lf 3514795))) (node (node (lf 3288670247) (lf 126452763656294) (lf 3288670247) (lf 3288670247)) (node (lf 8486430125394151096454) (lf 1135006070466347060) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080992019110461608) (lf 84671790792716) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3522881)))) (node (node (node (node (lf 286731) (lf 3244369) (lf 286731) (lf 286731)) (node (lf 3154485291) (lf 131952938975276) (lf 3154485291) (lf 3154485291)) (node (lf 14564270277) (lf 8855446063959214129210) (lf 14564270277) (lf 14564270277)) (node (lf 1958115) (lf 107761535320076) (lf 1958115) (lf 1958115))) (node (node (lf 13624254603) (lf 3187075) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 15033172052) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843418129) (lf 1080990361923141716) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175145169) (lf 87970996813846) (lf 16175145169) (lf 16175145169))) (node (node (lf 1220629) (lf 1035922481221517356) (lf 1220629) (lf 1220629)) (node (lf 12416606359) (lf 1035922479140995116) (lf 12416606359) (lf 12416606359)) (node (lf 1777753) (lf 15234859020) (lf 1777753) (lf 1777753)) (node (lf 13872496543862660726840) (lf 96768163708966) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 794657) (lf 1026933973664432206) (lf 794657) (lf 794657)) (node (lf 4228325409) (lf 9298239972726016966702) (lf 4228325409) (lf 4228325409)) (node (lf 1876195) (lf 11811971120) (lf 1876195) (lf 1876195)) (lf 3326231))) (node (node (node (lf 1597587) (lf 3440987) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 138550143057966) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893197963) (lf 112158239785036) (lf 13893197963) (lf 13893197963)) (node (lf 8389501005) (lf 7969786151448175050766) (lf 8389501005) (lf 8389501005))) (node (node (lf 7527046280383705464964) (lf 1105925) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7583703085) (lf 125358956118106) (lf 7583703085) (lf 7583703085)) (node (lf 132506252353681) (lf 8486529212276024311894) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023669) (lf 7010555466210603302938) (lf 2023669) (lf 2023669))) (node (node (lf 963853893275631750) (lf 1080959577006932014) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515577) (lf 8855464070661142249516) (lf 1515577) (lf 1515577)) (node (lf 123159866572952) (lf 1022401787740766228) (lf 123159866572952) (lf 123159866572952)) (node (lf 16980549821) (lf 7969885249331675054128) (lf 16980549821) (lf 16980549821))) (node (node (lf 55528357437477) (lf 1026938371710943318) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161633475) (lf 8855364995867386429492) (lf 14161633475) (lf 14161633475)) (node (lf 9003056068993060733092) (lf 1540195) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457325))) (node (node (node (lf 581639) (lf 3506533) (lf 581639) (lf 581639)) (node (lf 130304812916909) (lf 113262180548666) (lf 130304812916909) (lf 130304812916909)) (node (lf 1062963875027697860) (lf 8855473095452583051340) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584211023) (lf 846764700808249364) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957263) (lf 1106004) (lf 5435957263) (lf 5435957263)) (node (lf 3959840803) (lf 139653278580836) (lf 3959840803) (lf 3959840803)) (node (lf 14698569875) (lf 1144034160576233562) (lf 14698569875) (lf 14698569875)) (node (lf 8121131109) (lf 90170691190816) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805780629) (lf 1080962875541815348) (lf 10805780629) (lf 10805780629)) (node (lf 105016045559979) (lf 8043699246124900122670) (lf 105016045559979) (lf 105016045559979)) (node (lf 17114603735) (lf 124807187447830) (lf 17114603735) (lf 17114603735)) (node (lf 17114734817) (lf 936853188714823742) (lf 17114734817) (lf 17114734817))) (node (node (lf 8412526040113757855876) (lf 1035951066443415559) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1026932878649892996) (lf 8412724202890844700724) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1908841) (lf 6493893502061884063756) (lf 1908841) (lf 1908841)) (lf 3391803))) (node (node (node (lf 1384581) (lf 3506545) (lf 1384581) (lf 1384581)) (node (lf 26941189316623) (lf 131955086458956) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040730831) (lf 9371972923417646891086) (lf 16040730831) (lf 16040730831)) (node (lf 17114718383) (lf 101165002326036) (lf 17114718383) (lf 17114718383))) (node (node (lf 1204243) (lf 16912449543) (lf 1204243) (lf 1204243)) (node (lf 11363716797751741415444) (lf 9371729710346070769708) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12618104419007622332438) (lf 1144039658134372452) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121147479) (lf 104464342564896) (lf 8121147479) (lf 8121147479))) (node (node (lf 102264984453258) (lf 963882479369502796) (lf 102264984453258) (lf 102264984453258)) (node (lf 1135011022429913260) (lf 9371909855430677545006) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 193520556703776) (lf 15235022880) (lf 193520556703776) (lf 193520556703776)) (node (lf 3211529) (lf 8560226106682844512324) (lf 3211529) (lf 3211529))) (node (node (lf 3825541157) (lf 1135039056419192944) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 8265060181606887161914) (lf 1646665) (lf 1646665)) (node (lf 1080992018976014504) (lf 87970325725196) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3260741)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959775243) (lf 98967723868206) (lf 3959775243) (lf 3959775243)) (node (lf 15638143177) (lf 9371972912422530613306) (lf 15638143177) (lf 15638143177)) (node (lf 1859755) (lf 8560262104693537964044) (lf 1859755) (lf 1859755))) (node (node (lf 11476885643) (lf 3416479) (lf 11476885643) (lf 11476885643)) (node (lf 7010555477762724118670) (lf 983124) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553901350691461298454544) (lf 1135039055815114836) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8892402629997261095088) (lf 12617695254) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 83418980840614172431630340) (lf 1144008871808172037) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416508055) (lf 8043744281021662281772) (lf 12416508055) (lf 12416508055)) (node (lf 66526963769429) (lf 1022405085873045518) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007707) (lf 7010591507102250238000) (lf 1007707) (lf 1007707))) (node (node (lf 15033704592) (lf 1135020364721520718) (lf 15033704592) (lf 15033704592)) (node (lf 175926021652512) (lf 8043618184630142189620) (lf 175926021652512) (lf 175926021652512)) (node (lf 1876069) (lf 124807187726392) (lf 1876069) (lf 1876069)) (lf 3522845))) (node (node (node (lf 106501) (lf 3318163) (lf 106501) (lf 106501)) (node (lf 11068532859376786292772) (lf 113261777895476) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1679437) (lf 9371909871923351961676) (lf 1679437) (lf 1679437)) (node (lf 16980517101) (lf 104463134605326) (lf 16980517101) (lf 16980517101))) (node (node (lf 9961593089371192508422) (lf 11678031918) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 97318524526737) (lf 138553095848026) (lf 97318524526737) (lf 97318524526737)) (node (lf 8855446076609906966672) (lf 8855473100950141190230) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007219) (lf 972880883940524058) (lf 2007219) (lf 2007219))) (node (node (lf 3825410071) (lf 1135002772535476270) (lf 3825410071) (lf 3825410071)) (node (lf 8120639513) (lf 9372026947921477763116) (lf 8120639513) (lf 8120639513)) (node (lf 1558312547386998810) (lf 792714904921833492) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 1720444884832141422) (lf 118759067680816) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 88255274378863047984037892) (lf 1080981567239487574) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042021443) (lf 1080962874132299828) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563847118798918) (lf 936853182742134846) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457327))) (node (node (node (lf 1630343) (lf 3424615) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 123157785346106) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062962225558880396) (lf 1144026463994839116) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449927727) (lf 7010501419716539875348) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288604689) (lf 15033491552) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 139653412798566) (lf 12148170915) (lf 12148170915)) (node (lf 46734814781461) (lf 9371972933313251541088) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566549) (lf 7969786161343779700768) (lf 8389566549) (lf 8389566549))) (node (node (lf 14563942553) (lf 1144013270325116980) (lf 14563942553) (lf 14563942553)) (node (lf 103916399583387) (lf 8043708253324154880046) (lf 103916399583387) (lf 103916399583387)) (node (lf 17114554575) (lf 1022413882771505178) (lf 17114554575) (lf 17114554575)) (node (lf 139654890127584) (lf 13154877508) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 10847144907794660253702) (lf 1035953267681312868) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 98530627489893313900199942) (lf 9371954894725486215220) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243881) (lf 6493920523659648335884) (lf 62129454243881) (lf 62129454243881)) (lf 3522875))) (node (node (node (lf 1646737) (lf 3424627) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122169894) (lf 13825114190) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893165199) (lf 1026938369496236116) (lf 13893165199) (lf 13893165199)) (node (lf 62129722695761) (lf 104463537258516) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1812127763) (lf 17046757502) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447573) (lf 9371756731943835041836) (lf 103916265447573) (lf 103916265447573)) (node (lf 16577667287) (lf 1144040757646000230) (lf 16577667287) (lf 16577667287)) (node (lf 17114783975) (lf 108862389141536) (lf 17114783975) (lf 17114783975))) (node (node (lf 981886983751221386) (lf 1035940073407561804) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564735) (lf 8412724199592309817390) (lf 1564735) (lf 1564735)) (node (lf 1843417) (lf 1022435873675477028) (lf 1843417) (lf 1843417)) (node (lf 3326217) (lf 114362497499206) (lf 3326217) (lf 3326217))) (node (node (lf 7046897705) (lf 139646903238776) (lf 7046897705) (lf 7046897705)) (node (lf 7047028807) (lf 8265069188806141919290) (lf 7047028807) (lf 7047028807)) (node (lf 892971) (lf 6789194529629104635916) (lf 892971) (lf 892971)) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 11611234443) (lf 11677630510) (lf 11611234443) (lf 11611234443)) (node (lf 6107553867) (lf 927853679062138956) (lf 6107553867) (lf 6107553867)) (node (lf 1941613) (lf 84671925010446) (lf 1941613) (lf 1941613))) (node (node (lf 5167521805) (lf 3539325) (lf 5167521805) (lf 5167521805)) (node (lf 8781505959783715618958) (lf 123159664394326) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178595529) (lf 8265123247394833252438) (lf 132505178595529) (lf 132505178595529)) (node (lf 958515) (lf 6493974574551758274586) (lf 958515) (lf 958515))) (node (node (lf 98966046916740) (lf 810743599364210734) (lf 98966046916740) (lf 98966046916740)) (node (lf 12819161239) (lf 8265123224305089069100) (lf 12819161239) (lf 12819161239)) (node (lf 66526963769369) (lf 1022418280012775438) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056411) (lf 855787295105073200) (lf 2056411) (lf 2056411))) (node (node (lf 2885984291) (lf 123154228576340) (lf 2885984291) (lf 2885984291)) (node (lf 5033746499) (lf 8043699249423435006004) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076771388835266596) (lf 15235219512) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309861))) (node (node (node (lf 1155205) (lf 3473761) (lf 1155205) (lf 1155205)) (node (lf 103915728511147) (lf 123157382692916) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124497688531386380) (lf 8486511192379956658252) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906676941) (lf 846759203250028564) (lf 15906676941) (lf 15906676941))) (node (node (lf 927820697673220230) (lf 12483338298) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 797232803100295312) (lf 131956428636256) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5839167571) (lf 9372026971011221946454) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 108861986488346) (lf 2056419) (lf 2056419))) (node (node (lf 5972893717) (lf 927840488210939956) (lf 5972893717) (lf 5972893717)) (node (lf 101716906541208) (lf 8264952088618760306734) (lf 101716906541208) (lf 101716906541208)) (node (lf 14698569883) (lf 936830092997951508) (lf 14698569883) (lf 14698569883)) (node (lf 14093884496544902529086) (lf 12617973816) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 125905692565667) (lf 1026940570868416602) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926090784102505085681668) (lf 8265105214304626065460) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777095) (lf 15235334214) (lf 131407277777095) (lf 131407277777095)) (lf 3391797))) (node (node (node (lf 79791760605869320014184452) (lf 3457387) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707655931444491223180) (lf 12483231802) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523106831) (lf 1080977167783460942) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194343) (lf 6789194534027151147028) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715087) (lf 15436128358) (lf 10805715087) (lf 10805715087)) (node (lf 1466515) (lf 16912449656) (lf 1466515) (lf 1466515)) (node (lf 12544308436063486623764) (lf 1144037459111116896) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7852433461) (lf 7305739403486046912544) (lf 7852433461) (lf 7852433461))) (node (node (lf 3959644179) (lf 102263507550266) (lf 3959644179) (lf 3959644179)) (node (lf 9224227824150619963546) (lf 981880382318870574) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139653010899158) (lf 1022407286104293408) (lf 139653010899158) (lf 139653010899158)) (node (lf 3195139) (lf 14497054808) (lf 3195139) (lf 3195139))) (node (node (lf 15503515811) (lf 1144039658604183652) (lf 15503515811) (lf 15503515811)) (node (lf 118211393151171) (lf 9298194940028278063156) (lf 118211393151171) (lf 118211393151171)) (node (lf 132506789404901) (lf 81373255860236) (lf 132506789404901) (lf 132506789404901)) (lf 3408193))) (node (node (node (lf 7379454317793767374980) (lf 3252619) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015240155307) (lf 125358150811726) (lf 105015240155307) (lf 105015240155307)) (node (lf 53331750412365) (lf 1008926169741606996) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510795824) (lf 108861583835156) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013707411) (lf 918828890909671468) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460773) (lf 9371783753541599313964) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430134471) (lf 1022398488668962828) (lf 14430134471) (lf 14430134471)) (node (lf 2023655) (lf 127554087092256) (lf 2023655) (lf 2023655))) (node (node (lf 1812111373) (lf 1144026463994478597) (lf 1812111373) (lf 1812111373)) (node (lf 69823216705583) (lf 8486529190285791756334) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101272273) (lf 936839988602601510) (lf 15101272273) (lf 15101272273)) (node (lf 3260687) (lf 127557308317776) (lf 3260687) (lf 3260687))) (node (node (lf 15637749927) (lf 112161729380396) (lf 15637749927) (lf 15637749927)) (node (lf 5973352521) (lf 8265105217603160948794) (lf 5973352521) (lf 5973352521)) (node (lf 811083) (lf 7010591487311040937996) (lf 811083) (lf 811083)) (lf 3375437))))) (node (node (node (node (node (lf 286725) (lf 3440975) (lf 286725) (lf 286725)) (node (lf 15637815465) (lf 123156845821996) (lf 15637815465) (lf 15637815465)) (node (lf 14564270279) (lf 8486484160886587736122) (lf 14564270279) (lf 14564270279)) (node (lf 1941731) (lf 972880883000999948) (lf 1941731) (lf 1941731))) (node (node (lf 9597722763) (lf 3473785) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155279) (lf 139651802185806) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750395977) (lf 1080989262411497556) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175177961) (lf 84672461881366) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013756563) (lf 981879285827190828) (lf 12013756563) (lf 12013756563)) (node (lf 9002857884217955877012) (lf 8265069181109560524844) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16577650839) (lf 124807187365900) (lf 16577650839) (lf 16577650839)) (node (lf 13872496543863466164312) (lf 846777896021721124) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1318945) (lf 113255335444487) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 1035923579860729902) (lf 17114325167) (lf 17114325167)) (node (lf 843875) (lf 1022425978875985968) (lf 843875) (lf 843875)) (lf 3227927))) (node (node (node (lf 1335435) (lf 3342681) (lf 1335435) (lf 1335435)) (node (lf 12550758539) (lf 126455514972206) (lf 12550758539) (lf 12550758539)) (node (lf 13758980235) (lf 981896874993287244) (lf 13758980235) (lf 13758980235)) (node (lf 8389501029) (lf 87970459942926) (lf 8389501029) (lf 8389501029))) (node (node (lf 112711552868493) (lf 3473791) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719401) (lf 138552827412566) (lf 3288719401) (lf 3288719401)) (node (lf 123709085556881) (lf 8855446079352376918102) (lf 123709085556881) (lf 123709085556881)) (node (lf 811059) (lf 91269800181786) (lf 811059) (lf 811059))) (node (node (lf 1252047977019793414) (lf 963865986695086126) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1107986675349635222) (lf 8855446056262632734764) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1008925627905540248) (lf 15234875406) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 208915598884980) (lf 104465416306736) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1351717) (lf 8926462036) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 8043708256622689763380) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229124) (lf 124808529936464) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375405))) (node (node (node (lf 122887) (lf 3391845) (lf 122887) (lf 122887)) (node (lf 103915728511141) (lf 138550545711156) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724033677) (lf 8855464088253328293964) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 846761402273316884) (lf 1957999) (lf 1957999))) (node (node (lf 1140973581) (lf 13825064967) (lf 1140973581) (lf 1140973581)) (node (lf 1466419) (lf 131956697071716) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 9371972930014716657754) (lf 14430134467) (lf 14430134467)) (node (lf 9224480056518695862450) (lf 8560262112390119358490) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805780631) (lf 1008905281503756340) (lf 10805780631) (lf 10805780631)) (node (lf 11585104751532957843482) (lf 8043618181331607306286) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101288655) (lf 1044959918052671508) (lf 15101288655) (lf 15101288655)) (node (lf 2089151) (lf 118759604551736) (lf 2089151) (lf 2089151))) (node (node (lf 8412490009117514285188) (lf 1026943869269082208) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412634141899923931268) (lf 8486484157588052852788) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394278) (lf 1044959922616074328) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178809))) (node (node (node (lf 1646727) (lf 3441009) (lf 1646727) (lf 1646727)) (node (lf 26941189349415) (lf 117661435084876) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858300559) (lf 8265123242996786741326) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911055) (lf 7010591491709087449108) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940557) (lf 1106040) (lf 14026940557) (lf 14026940557)) (node (lf 31339638464533) (lf 8043564137036567134252) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 9371981942711529554020) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 855787294031331360) (lf 2023543) (lf 2023543))) (node (node (lf 50031738707979) (lf 102263507845178) (lf 50031738707979) (lf 50031738707979)) (node (lf 139100906021037) (lf 8043744282121173909550) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332287299617) (lf 1022425977802244128) (lf 53332287299617) (lf 53332287299617)) (node (lf 3547567) (lf 127556100358206) (lf 3547567) (lf 3547567))) (node (node (lf 3825541159) (lf 1135033558861054054) (lf 3825541159) (lf 3825541159)) (node (lf 8486466154191170060422) (lf 1144013269855305780) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8855486620552901755048) (lf 6493974566855176880140) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3547567)))) (node (node (node (node (lf 548875) (lf 3260753) (lf 548875) (lf 548875)) (node (lf 3959791659) (lf 11543707692) (lf 3959791659) (lf 3959791659)) (node (lf 15638012101) (lf 9298167921729048674362) (lf 15638012101) (lf 15638012101)) (node (lf 1958091) (lf 108861046964236) (lf 1958091) (lf 1958091))) (node (node (lf 10403045515) (lf 3219847) (lf 10403045515) (lf 10403045515)) (node (lf 105015105904783) (lf 15301640276) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192721) (lf 126451891093588) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175145137) (lf 96767089967126) (lf 16175145137) (lf 16175145137))) (node (node (lf 5704425491) (lf 1080958477495304236) (lf 5704425491) (lf 5704425491)) (node (lf 12819308711) (lf 94566053740588) (lf 12819308711) (lf 12819308711)) (node (lf 53332287348821) (lf 16845471756) (lf 53332287348821) (lf 53332287348821)) (node (lf 13872496542763149099064) (lf 972880884745830438) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10805772432) (lf 1035941172919189582) (lf 10805772432) (lf 10805772432)) (node (lf 4228259873) (lf 9372026949020989390894) (lf 4228259873) (lf 4228259873)) (node (lf 1892579) (lf 15235153968) (lf 1892579) (lf 1892579)) (lf 3375389))) (node (node (node (lf 1597603) (lf 3473755) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 139649654702126) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698504387) (lf 1135019264605585484) (lf 14698504387) (lf 14698504387)) (node (lf 8389500973) (lf 96766553096206) (lf 8389500973) (lf 8389500973))) (node (node (lf 918828891447050372) (lf 123154228576263) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7583703081) (lf 126458467762266) (lf 7583703081) (lf 7583703081)) (node (lf 8855446076609906966728) (lf 8855464093750886432854) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2056437) (lf 96767358402586) (lf 2056437) (lf 2056437))) (node (node (lf 1253401) (lf 95665565057029) (lf 1253401) (lf 1253401)) (node (lf 8120639541) (lf 9371972904725949218860) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 1022405086275698708) (lf 1794139) (lf 1794139)) (node (lf 16980484285) (lf 108863462883376) (lf 16980484285) (lf 16980484285))) (node (node (lf 55528894308389) (lf 1026938371845161046) (lf 55528894308389) (lf 55528894308389)) (node (lf 8338874188302428700867) (lf 9298086853637220974644) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 1859772) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506477))) (node (node (node (lf 1171591) (lf 3539301) (lf 1171591) (lf 1171591)) (node (lf 130304007577741) (lf 12482936890) (lf 130304007577741) (lf 130304007577741)) (node (lf 936861435992506508) (lf 1035940072535146572) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584210991) (lf 7969714097152671875092) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214731789) (lf 14362402902) (lf 2214731789) (lf 2214731789)) (node (lf 3959840787) (lf 131956831289446) (lf 3959840787) (lf 3959840787)) (node (lf 981902380672499858) (lf 8486529217773582450784) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121131093) (lf 91270202834976) (lf 8121131093) (lf 8121131093))) (node (node (lf 12416393365) (lf 98964972961844) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559963) (lf 8265060175009817395246) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114603727) (lf 1022425977131155478) (lf 17114603727) (lf 17114603727)) (node (lf 16980517089) (lf 972881985733853246) (lf 16980517089) (lf 16980517089))) (node (node (lf 1368103) (lf 123154228772960) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 8486511179185817124916) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 7674485122781442850828) (lf 62129454243941) (lf 62129454243941)) (lf 3440955))) (node (node (node (lf 1646725) (lf 3539313) (lf 1646725) (lf 1646725)) (node (lf 34637904994319) (lf 13691191372) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027448463) (lf 9298194954321929224270) (lf 14027448463) (lf 14027448463)) (node (lf 16040714415) (lf 8560117993903508357140) (lf 16040714415) (lf 16040714415))) (node (node (lf 1543675923) (lf 16912539772) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447603) (lf 8043591158634331406380) (lf 103916265447603) (lf 103916265447603)) (node (lf 14564384979) (lf 9298240003512342544486) (lf 14564384979) (lf 14564384979)) (node (lf 8523800679) (lf 107762877497376) (lf 8523800679) (lf 8523800679))) (node (node (lf 119857170497674) (lf 963882479503720524) (lf 119857170497674) (lf 119857170497674)) (node (lf 138551150198964) (lf 8265123225404600696878) (lf 138551150198964) (lf 138551150198964)) (node (lf 1585320401054597152) (lf 16845635616) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227913) (lf 118760409858116) (lf 3227913) (lf 3227913))) (node (node (lf 7046766629) (lf 1144046255673950320) (lf 7046766629) (lf 7046766629)) (node (lf 4899528773) (lf 8412634134196832010298) (lf 4899528773) (lf 4899528773)) (node (lf 909421) (lf 6789140486433576091660) (lf 909421) (lf 909421)) (lf 3342661)))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 102266258800686) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 1035930176930496570) (lf 1663051) (lf 1663051)) (node (lf 2056363) (lf 127552744914956) (lf 2056363) (lf 2056363))) (node (node (lf 13624369291) (lf 3441021) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651750) (lf 16912449620) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901350691461164236816) (lf 1144046255204073556) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974965) (lf 114359276273686) (lf 974965) (lf 974965))) (node (node (lf 810731505810817156) (lf 1144008872278605868) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577405095) (lf 8265105209906579554348) (lf 16577405095) (lf 16577405095)) (node (lf 66526426865737) (lf 1022407284896333838) (lf 66526426865737) (lf 66526426865737)) (node (lf 1007675) (lf 7969822198936891752496) (lf 1007675) (lf 1007675))) (node (node (lf 123156108083344) (lf 1144027563506122759) (lf 123156108083344) (lf 123156108083344)) (node (lf 175926021586976) (lf 8264979113515059462196) (lf 175926021586976) (lf 175926021586976)) (node (lf 57731139018789) (lf 1022424879901212728) (lf 57731139018789) (lf 57731139018789)) (lf 3359011))) (node (node (node (lf 172037) (lf 3375457) (lf 172037) (lf 172037)) (node (lf 11068532859376786292748) (lf 12080283700) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535388921869) (lf 8265123241897275113548) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177933) (lf 114358739402766) (lf 16175177933) (lf 16175177933))) (node (node (lf 9961593105863934074886) (lf 11678048302) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 132503030849709) (lf 139652607492186) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609906933904) (lf 1035945570093285462) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023651) (lf 12617728026) (lf 2023651) (lf 2023651))) (node (node (lf 5972893719) (lf 1144009971790233646) (lf 5972893719) (lf 5972893719)) (node (lf 11511308765289616048152) (lf 1144008871808794668) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12765696388194831515674) (lf 1022413882368851988) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14093884496544902529086) (lf 8560262124484747264048) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88255274414891845003001860) (lf 1135024762768031830) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734412161093) (lf 98964100251700) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798886) (lf 15235268670) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244337))) (node (node (node (lf 204817) (lf 3457383) (lf 204817) (lf 204817)) (node (lf 130304812884109) (lf 125356808634426) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062963875027648652) (lf 963883575726997582) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523735119) (lf 7231862348601457147924) (lf 8523735119) (lf 8523735119))) (node (node (lf 5436088337) (lf 15301910628) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 16107110512) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 8855473106447699329120) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566517) (lf 96767761055776) (lf 8389566517) (lf 8389566517))) (node (node (lf 14564139161) (lf 1144013269854748679) (lf 14564139161) (lf 14564139161)) (node (lf 105015911211163) (lf 9298086850338686091310) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114521807) (lf 124807187480602) (lf 17114521807) (lf 17114521807)) (node (lf 17047617760) (lf 13289095238) (lf 17047617760) (lf 17047617760))) (node (node (lf 11342766243) (lf 1080989263820882020) (lf 11342766243) (lf 11342766243)) (node (lf 98531217785703672605851654) (lf 8486529193584326639668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642341) (lf 6789068428839538032652) (lf 66528037642341) (lf 66528037642341)) (lf 3277119))) (node (node (node (lf 1384601) (lf 3473779) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169870) (lf 117661569302606) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040714383) (lf 1035945568885194836) (lf 16040714383) (lf 16040714383)) (node (lf 62129454063665) (lf 8560145015501272629268) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5570224147) (lf 783720902088310828) (lf 5570224147) (lf 5570224147)) (node (lf 134702859493557) (lf 837764094328520748) (lf 134702859493557) (lf 134702859493557)) (node (lf 14564384919) (lf 1135039055815180400) (lf 14564384919) (lf 14564384919)) (node (lf 17114783959) (lf 7969930276531855818784) (lf 17114783959) (lf 17114783959))) (node (node (lf 981886983751221386) (lf 1080976069681348684) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4228341807) (lf 8855446057362144362542) (lf 4228341807) (lf 4228341807)) (node (lf 1843409) (lf 15235055652) (lf 1843409) (lf 1843409)) (node (lf 3195149) (lf 118760544075846) (lf 3195149) (lf 3195149))) (node (node (lf 11342766245) (lf 95669054717996) (lf 11342766245) (lf 11342766245)) (node (lf 5436416069) (lf 927843785873408058) (lf 5436416069) (lf 5436416069)) (node (lf 909411) (lf 846773496364531724) (lf 909411) (lf 909411)) (lf 3260743)))) (node (node (node (node (lf 1138823) (lf 3473751) (lf 1138823) (lf 1138823)) (node (lf 11745452195) (lf 117659421818926) (lf 11745452195) (lf 11745452195)) (node (lf 6107521091) (lf 7896134317226884448332) (lf 6107521091) (lf 6107521091)) (node (lf 7584194661) (lf 8559982882616152113166) (lf 7584194661) (lf 7584194661))) (node (node (lf 5167751181) (lf 3359103) (lf 5167751181) (lf 5167751181)) (node (lf 8781505959233624260750) (lf 125358687682646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353743) (lf 8486484176279750525014) (lf 132506252353743) (lf 132506252353743)) (node (lf 974947) (lf 6789122479731647971354) (lf 974947) (lf 974947))) (node (node (lf 98966248267908) (lf 837765197128482862) (lf 98966248267908) (lf 98966248267908)) (node (lf 16577454247) (lf 8486484153190006341676) (lf 16577454247) (lf 16577454247)) (node (lf 103971162662587912732344344) (lf 1022425976594284558) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056379) (lf 972880885416919088) (lf 2056379) (lf 2056379))) (node (node (lf 87650737709102135901454371) (lf 125353251864660) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5570617411) (lf 8265060178308352278580) (lf 5570617411) (lf 5570617411)) (node (lf 130307766132933) (lf 16845832248) (lf 130307766132933) (lf 130307766132933)) (lf 3162407))) (node (node (node (lf 1220741) (lf 3490145) (lf 1220741) (lf 1220741)) (node (lf 97318390292621) (lf 125356405981236) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124496039062568972) (lf 8855446073854818779212) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906676909) (lf 7969669061156398088212) (lf 15906676909) (lf 15906676909))) (node (node (lf 7600842263877932630150) (lf 12483354682) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1080961229026328744) (lf 15033368672) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6107603027) (lf 8412724223781565628506) (lf 6107603027) (lf 6107603027)) (node (lf 2056403) (lf 8560181047596826542106) (lf 2056403) (lf 2056403))) (node (node (lf 3825475609) (lf 98964972666932) (lf 3825475609) (lf 3825475609)) (node (lf 1531963) (lf 8412526041208705155118) (lf 1531963) (lf 1531963)) (node (lf 14698504347) (lf 1022431474555158548) (lf 14698504347) (lf 14698504347)) (node (lf 2089207) (lf 104465953177656) (lf 2089207) (lf 2089207))) (node (node (lf 125906229436579) (lf 1035947769988956250) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907571876035) (lf 8855401024664405458996) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407277777063) (lf 1022435876628267088) (lf 131407277777063) (lf 131407277777063)) (lf 3424565))) (node (node (node (lf 1106053) (lf 3539307) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488486540) (lf 138550948364346) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12322920481182758551622) (lf 1135020364117213262) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17114734831) (lf 846773496901402644) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879456911) (lf 15436144742) (lf 11879456911) (lf 11879456911)) (node (lf 12550824099) (lf 17046683768) (lf 12550824099) (lf 12550824099)) (node (lf 102762974708232082422267924) (lf 9372081019704308629600) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16980549861) (lf 7674674284960909033504) (lf 16980549861) (lf 16980549861))) (node (node (lf 6107127827) (lf 1008908580038639674) (lf 6107127827) (lf 6107127827)) (node (lf 9224218816401005428890) (lf 1008901980485746734) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139653010899150) (lf 1022408385615937568) (lf 139653010899150) (lf 139653010899150)) (node (lf 3293443) (lf 15570796648) (lf 3293443) (lf 3293443))) (node (node (lf 15503581351) (lf 1144039658134208519) (lf 15503581351) (lf 15503581351)) (node (lf 127008023044291) (lf 9371981916323250487348) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608659657) (lf 82472767504396) (lf 128108608659657) (lf 128108608659657)) (lf 3440961))) (node (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (node (lf 97318524510351) (lf 126457662455886) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843434573) (lf 1080983764853276756) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312604388730732592) (lf 114359142055956) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14161191059) (lf 927836090164428844) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 918828887621337132) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134423) (lf 1022401787203895308) (lf 14430134423) (lf 14430134423)) (node (lf 2023639) (lf 7969741127546529169444) (lf 2023639) (lf 2023639))) (node (node (lf 2214764557) (lf 1144026464464650316) (lf 2214764557) (lf 2214764557)) (node (lf 1432213954964701230) (lf 8855464071760653877294) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 123709622460577) (lf 15235072038) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326223) (lf 127557845188696) (lf 3326223) (lf 3326223))) (node (node (lf 11879653541) (lf 113261241024556) (lf 11879653541) (lf 11879653541)) (node (lf 7047094345) (lf 8412679170193105797178) (lf 7047094345) (lf 7047094345)) (node (lf 811051) (lf 7231952416195958210572) (lf 811051) (lf 811051)) (lf 3391821))))) (node (node (node (node (node (lf 548869) (lf 3457359) (lf 548869) (lf 548869)) (node (lf 15637881001) (lf 125355869110316) (lf 15637881001) (lf 15637881001)) (node (lf 15638012103) (lf 8412724206189379584058) (lf 15638012103) (lf 15638012103)) (node (lf 1941707) (lf 12617613324) (lf 1941707) (lf 1941707))) (node (node (lf 10403029131) (lf 3506553) (lf 10403029131) (lf 10403029131)) (node (lf 131403519221903) (lf 14362001492) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843418185) (lf 125352379449428) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177937) (lf 6789122477532624715798) (lf 16175177937) (lf 16175177937))) (node (node (lf 14161240211) (lf 1008900883457245228) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424645268) (lf 9371873825534146887724) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116066455) (lf 1022425976460066828) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466164280) (lf 101166076067876) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 270361) (lf 963883578881130574) (lf 270361) (lf 270361)) (node (lf 139650796044462) (lf 9298194936729743179822) (lf 139650796044462) (lf 139650796044462)) (node (lf 811075) (lf 1022431476434206768) (lf 811075) (lf 811075)) (lf 3277079))) (node (node (node (lf 1597579) (lf 3359067) (lf 1597579) (lf 1597579)) (node (lf 6862972516324592599178) (lf 131953073193006) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198019) (lf 1026932871938080844) (lf 13893198019) (lf 13893198019)) (node (lf 7315693645) (lf 7674593210272011567118) (lf 7315693645) (lf 7315693645))) (node (node (lf 774698310208405636) (lf 3506559) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719377) (lf 139652339056726) (lf 3288719377) (lf 3288719377)) (node (lf 132505178579089) (lf 9298167937122211463254) (lf 132505178579089) (lf 132505178579089)) (node (lf 679987) (lf 6789194537325686030362) (lf 679987) (lf 679987))) (node (node (lf 14429659287) (lf 981880385204600878) (lf 14429659287) (lf 14429659287)) (node (lf 1107989974287171734) (lf 9298167914032467279916) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 123159866687640) (lf 1044959917650018318) (lf 123159866687640) (lf 123159866687640)) (node (lf 208915598884972) (lf 8560145030894435418160) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 55528357404707) (lf 138547391594580) (lf 55528357404707) (lf 55528357404707)) (node (lf 13624729795) (lf 8265069185507607035956) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 118759873077336) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391789))) (node (node (node (lf 188423) (lf 3424613) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 139650057355316) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 1026932873280389196) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211047) (lf 84672327663636) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731791) (lf 13825531982) (lf 2214731791) (lf 2214731791)) (node (lf 3959857203) (lf 15301804132) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 9298194960918998990938) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 127553684439066) (lf 2007157) (lf 2007157))) (node (node (lf 12416393367) (lf 1026919680013271092) (lf 12416393367) (lf 12416393367)) (node (lf 11585104749883086422042) (lf 8264979110216524578862) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17114603739) (lf 1022405086409916438) (lf 17114603739) (lf 17114603739)) (node (lf 17114833137) (lf 8560262128882793775160) (lf 17114833137) (lf 17114833137))) (node (node (lf 8412526037914533249156) (lf 1026943869403299936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026930679425286276) (lf 8855419039062914973748) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076843046387410583718) (lf 15571116136) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3326265))) (node (node (node (lf 1187973) (lf 3457393) (lf 1187973) (lf 1187973)) (node (lf 26941189349391) (lf 119860458373196) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027448519) (lf 9298140911126400680014) (lf 14027448519) (lf 14027448519)) (node (lf 16040911023) (lf 7231952420594004721684) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879587985) (lf 16912449541) (lf 11879587985) (lf 11879587985)) (node (lf 11363716797751741530148) (lf 8264925065921484406828) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12618104419557713788998) (lf 9298240002412830916708) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523817079) (lf 972880884343177248) (lf 8523817079) (lf 8523817079))) (node (node (lf 120409073868947) (lf 1135009369605242938) (lf 120409073868947) (lf 120409073868947)) (node (lf 139100905971885) (lf 8265105211006091182126) (lf 139100905971885) (lf 139100905971885)) (node (lf 193520556769360) (lf 1022431475360464928) (lf 193520556769360) (lf 193520556769360)) (node (lf 3383707) (lf 7969930296323065118788) (lf 3383707) (lf 3383707))) (node (node (lf 7046766631) (lf 1144040758115811430) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489772093574) (lf 918836584202731578) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1049465172316979368) (lf 846764700271378444) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3424579)))) (node (node (node (node (lf 286739) (lf 3342673) (lf 286739) (lf 286739)) (node (lf 3959808043) (lf 138550008840236) (lf 3959808043) (lf 3959808043)) (node (lf 14564335817) (lf 9371954898024021098554) (lf 14564335817) (lf 14564335817)) (node (lf 1958059) (lf 114358605185036) (lf 1958059) (lf 1958059))) (node (node (lf 11476787339) (lf 3375485) (lf 11476787339) (lf 11476787339)) (node (lf 105015105872015) (lf 15435874388) (lf 105015105872015) (lf 105015105872015)) (node (lf 101553310987325458780586000) (lf 1144040757645852756) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132506789224625) (lf 101165136543766) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5704458261) (lf 94566926450732) (lf 5704458261) (lf 5704458261)) (node (lf 12819308695) (lf 1135001672419541036) (lf 12819308695) (lf 12819308695)) (node (lf 66526426882133) (lf 1044959917515800588) (lf 66526426882133) (lf 66526426882133)) (node (lf 1024123) (lf 104464745218086) (lf 1024123) (lf 1024123))) (node (node (lf 123156108083344) (lf 1080977169192976462) (lf 123156108083344) (lf 123156108083344)) (node (lf 3825606689) (lf 1144009971320422446) (lf 3825606689) (lf 3825606689)) (node (lf 1859779) (lf 16845766704) (lf 1859779) (lf 1859779)) (lf 3440925))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 102266661453876) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504331) (lf 8265105227498765598796) (lf 14698504331) (lf 14698504331)) (node (lf 7315497005) (lf 972880883135217678) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828891648401540) (lf 11543814188) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7583703057) (lf 131956025983066) (lf 7583703057) (lf 7583703057)) (node (lf 8265082710607389065360) (lf 1026938370838528086) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007267) (lf 7010591495007622332442) (lf 2007267) (lf 2007267))) (node (node (lf 1677910037) (lf 95666438078510) (lf 1677910037) (lf 1677910037)) (node (lf 66524279119897) (lf 9371981911925203976236) (lf 66524279119897) (lf 66524279119897)) (node (lf 1558312547387064394) (lf 1022407285298987028) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1139548161054703804) (lf 7969930285327948841008) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 55528894341157) (lf 1035945570965700694) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 9371873829932193398836) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 2056380) (lf 1892455) (lf 1892455)) (lf 3522861))) (node (node (node (lf 1237127) (lf 3359079) (lf 1237127) (lf 1237127)) (node (lf 103915460010125) (lf 117660227125306) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 9298194953222417596492) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735143) (lf 87970862596116) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473613) (lf 14630838362) (lf 3288473613) (lf 3288473613)) (node (lf 1482931) (lf 15436021862) (lf 1482931) (lf 1482931)) (node (lf 48933972369477) (lf 8855464099248444571744) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121131061) (lf 846773497706709024) (lf 8121131061) (lf 8121131061))) (node (node (lf 14563877013) (lf 1135006071070359604) (lf 14563877013) (lf 14563877013)) (node (lf 103916399648939) (lf 9298077843139431333934) (lf 103916399648939) (lf 103916399648939)) (node (lf 14698602703) (lf 15234940950) (lf 14698602703) (lf 14698602703)) (node (lf 17047716080) (lf 12752224318) (lf 17047716080) (lf 17047716080))) (node (node (lf 10846892702916925472774) (lf 1144037459580928096) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 56630151012419) (lf 8855446060660679245876) (lf 56630151012419) (lf 56630151012419)) (node (lf 66527500755045) (lf 78074720927756) (lf 66527500755045) (lf 66527500755045)) (lf 3473723))) (node (node (node (lf 1253521) (lf 3359091) (lf 1253521) (lf 1253521)) (node (lf 34637770711055) (lf 138552156323916) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893198023) (lf 9371981930616901648462) (lf 13893198023) (lf 13893198023)) (node (lf 9372026984762097385646) (lf 972880883537870868) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1812111379) (lf 17046741118) (lf 1812111379) (lf 1812111379)) (node (lf 103915996995733) (lf 8264952087519248678956) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441748119) (lf 9372026979807314968678) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800663) (lf 7674737335355692335136) (lf 8523800663) (lf 8523800663))) (node (node (lf 119859250946194) (lf 1008918475643289676) (lf 119859250946194) (lf 119859250946194)) (node (lf 138551150198956) (lf 9298140893534214635566) (lf 138551150198956) (lf 138551150198956)) (node (lf 1585320401054597152) (lf 1044959918857977888) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260681) (lf 8560262135479863541828) (lf 3260681) (lf 3260681))) (node (node (lf 3825606697) (lf 1144046255808168048) (lf 3825606697) (lf 3825606697)) (node (lf 5436416071) (lf 9371864826031473524794) (lf 5436416071) (lf 5436416071)) (node (lf 893027) (lf 90169349013516) (lf 893027) (lf 893027)) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 1204357) (lf 1204357)) (node (lf 11611234467) (lf 112161863598126) (lf 11611234467) (lf 11611234467)) (node (lf 5302231115) (lf 1080966173204283450) (lf 5302231115) (lf 5302231115)) (node (lf 1663147) (lf 6493920524759159963662) (lf 1663147) (lf 1663147))) (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (node (lf 8781442908838841073806) (lf 17046683732) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085573325) (lf 139646433427540) (lf 123709085573325) (lf 123709085573325)) (node (lf 958563) (lf 118757322850326) (lf 958563) (lf 958563))) (node (node (lf 83572884127876) (lf 1144008871808172039) (lf 83572884127876) (lf 83572884127876)) (node (lf 16577405079) (lf 9298122878036193493036) (lf 16577405079) (lf 16577405079)) (node (lf 66526426865689) (lf 1022408384407977998) (lf 66526426865689) (lf 66526426865689)) (node (lf 2072827) (lf 101166881374256) (lf 2072827) (lf 2072827))) (node (node (lf 123156108083344) (lf 117653516222471) (lf 123156108083344) (lf 123156108083344)) (node (lf 175925618933792) (lf 9371783757939645825076) (lf 175925618933792) (lf 175925618933792)) (node (lf 107598678076773038304280644) (lf 936849884207251512) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178789))) (node (node (node (lf 303109) (lf 3408225) (lf 303109) (lf 303109)) (node (lf 11068532857727317475340) (lf 117659824472116) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388872717) (lf 9371927886321861476428) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177901) (lf 118756785979406) (lf 16175177901) (lf 16175177901))) (node (node (lf 113811198713999) (lf 12080685108) (lf 113811198713999) (lf 113811198713999)) (node (lf 132503030833321) (lf 125359358771296) (lf 132503030833321) (lf 132503030833321)) (node (lf 8855446076609772716176) (lf 9298194958719975735382) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2023635) (lf 104463939911706) (lf 2023635) (lf 2023635))) (node (node (lf 2214797333) (lf 837768495663366196) (lf 2214797333) (lf 2214797333)) (node (lf 12416622761) (lf 810743596075876398) (lf 12416622761) (lf 12416622761)) (node (lf 12765696388194831515674) (lf 1022418280415428628) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1720444884832141374) (lf 127555160834096) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 88255274414894044227608580) (lf 1008926172358901850) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 55531042054213) (lf 1144013269855010868) (lf 55531042054213) (lf 55531042054213)) (node (lf 108202919607636519910162470) (lf 16845881406) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (lf 3309873))) (node (node (node (lf 335889) (lf 3359083) (lf 335889) (lf 335889)) (node (lf 6936768500368374268044) (lf 126456320278586) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 981897974504915022) (lf 1695823) (lf 1695823)) (node (lf 8523735087) (lf 90169885884436) (lf 8523735087) (lf 8523735087))) (node (node (lf 5436219409) (lf 15301927012) (lf 5436219409) (lf 5436219409)) (node (lf 1532083) (lf 138554572243056) (lf 1532083) (lf 1532083)) (node (lf 64327403610133) (lf 9298194964217533874272) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852564565) (lf 846777895753285664) (lf 7852564565) (lf 7852564565))) (node (node (lf 7969822190145161576596) (lf 918836587491065914) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227824150620029098) (lf 9371873826633658515502) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1144037465285902542) (lf 15234973722) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 16913400032) (lf 972891881338503248) (lf 16913400032) (lf 16913400032))) (node (node (lf 11745435815) (lf 125353252028516) (lf 11745435815) (lf 11745435815)) (node (lf 98531217821732469624815622) (lf 8855464075059188760628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738633) (lf 846758103201513484) (lf 66527500738633) (lf 66527500738633)) (lf 3350935))) (node (node (node (lf 1646745) (lf 3506547) (lf 1646745) (lf 1646745)) (node (lf 91277957943849737030778894) (lf 119860592590926) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781587041621250719886) (lf 1080981565829988436) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488510992464) (lf 107762072190996) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10134659219) (lf 810742499852582956) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 8043618180232095678508) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 1144046255204139120) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089207) (lf 114359947362336) (lf 2089207) (lf 2089207))) (node (node (lf 2214813717) (lf 112159112495180) (lf 2214813717) (lf 2214813717)) (node (lf 8523341883) (lf 9298167915131978907694) (lf 8523341883) (lf 8523341883)) (node (lf 15101206689) (lf 16845668388) (lf 15101206689) (lf 15101206689)) (node (lf 3162383) (lf 118761215164496) (lf 3162383) (lf 3162383))) (node (node (lf 11879653543) (lf 98967589650476) (lf 11879653543) (lf 11879653543)) (node (lf 5973286981) (lf 1080966172667183162) (lf 5973286981) (lf 5973286981)) (node (lf 909387) (lf 7674638245168773726220) (lf 909387) (lf 909387)) (lf 3293511)))) (node (node (node (node (lf 1204359) (lf 3178841) (lf 1204359) (lf 1204359)) (node (lf 12550791339) (lf 119858445107246) (lf 12550791339) (lf 12550791339)) (node (lf 13893214411) (lf 927853681478058060) (lf 13893214411) (lf 13893214411)) (node (lf 8389533805) (lf 6493974567954688507918) (lf 8389533805) (lf 8389533805))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 126458199326806) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 9371927891819419615318) (lf 123709085556937) (lf 123709085556937)) (node (lf 974931) (lf 846764701210902554) (lf 974931) (lf 974931))) (node (node (lf 1237015) (lf 918829990421299246) (lf 1237015) (lf 1237015)) (node (lf 855785096216887446) (lf 9371927868729675431980) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 103972048137830297584074776) (lf 936826794463068174) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2072701) (lf 12617908272) (lf 2072701) (lf 2072701))) (node (node (lf 11208532131) (lf 126452763508820) (lf 11208532131) (lf 11208532131)) (node (lf 97322144410151951708749891) (lf 8412634130898297126964) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 134705812644037) (lf 1044959920468590648) (lf 134705812644037) (lf 134705812644037)) (lf 3227943))) (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (node (lf 103915460059301) (lf 126455917625396) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082829) (lf 9298167931624653324364) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484301) (lf 82473304375316) (lf 16980484301) (lf 16980484301))) (node (node (lf 927837190414786694) (lf 13691314252) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1080961229026328720) (lf 138553498501216) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6107619411) (lf 8486511200076538052698) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 114359544709146) (lf 1859795) (lf 1859795))) (node (node (lf 5972959257) (lf 963869285229969460) (lf 5972959257) (lf 5972959257)) (node (lf 34638576115739) (lf 9371756733043346669614) (lf 34638576115739) (lf 34638576115739)) (node (lf 120410684874907) (lf 1022435872601735188) (lf 120410684874907) (lf 120410684874907)) (node (lf 17114783935) (lf 107764488110136) (lf 17114783935) (lf 17114783935))) (node (node (lf 125906229469349) (lf 1080983766262743130) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840311491) (lf 9371909858729212428340) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805324288199) (lf 15235416144) (lf 135805324288199) (lf 135805324288199)) (lf 3473717))) (node (node (node (lf 1187975) (lf 3285391) (lf 1187975) (lf 1187975)) (node (lf 8707709974640019669132) (lf 139650460008506) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364581849158054887438) (lf 8265105228598277226574) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16175194319) (lf 7010555462912068419604) (lf 16175194319) (lf 16175194319))) (node (node (lf 14026940559) (lf 16107217008) (lf 14026940559) (lf 14026940559)) (node (lf 12550824083) (lf 139654889193596) (lf 12550824083) (lf 12550824083)) (node (lf 12544308434414017740820) (lf 8855473108646722584676) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980549813) (lf 7969822190140798730272) (lf 16980549813) (lf 16980549813))) (node (node (lf 3959644171) (lf 1008908577555300359) (lf 3959644171) (lf 3959644171)) (node (lf 9224227823600260169882) (lf 1080959575597416494) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139653010866382) (lf 1022413883174158368) (lf 139653010866382) (lf 139653010866382)) (node (lf 3416479) (lf 114361960628286) (lf 3416479) (lf 3416479))) (node (node (lf 8486285992611741450374) (lf 1144039658738401380) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023109831) (lf 9298239976024551850036) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789388489) (lf 6493947545257412608012) (lf 132506789388489) (lf 132506789388489)) (lf 3473729))) (node (node (node (lf 1006739467) (lf 3408249) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155303) (lf 131955220676686) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843434569) (lf 1135026961187029076) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194345) (lf 118757188632596) (lf 16175194345) (lf 16175194345))) (node (node (lf 10403111059) (lf 94566926155820) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 8265060173910305767468) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 1022405085738827788) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440295481) (lf 846773497975144484) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 156132798840852) (lf 1144026463994478599) (lf 156132798840852) (lf 156132798840852)) (node (lf 12819325103) (lf 1026916380605972526) (lf 12819325103) (lf 12819325103)) (node (lf 15101272225) (lf 16845684774) (lf 15101272225) (lf 15101272225)) (lf 3195157)) (node (node (lf 12416524453) (lf 11543412780) (lf 12416524453) (lf 12416524453)) (node (lf 7047159881) (lf 963872582892437562) (lf 7047159881) (lf 7047159881)) (node (lf 614443) (lf 7674674273965792755724) (lf 614443) (lf 614443)) (lf 3440973))))) (node (node (node (node (node (lf 155659) (lf 3178833) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 126455380754476) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 8486511182484352008250) (lf 14027399365) (lf 14027399365)) (node (lf 1941675) (lf 104463000387596) (lf 1941675) (lf 1941675))) (node (node (lf 11476770955) (lf 3539321) (lf 11476770955) (lf 11476770955)) (node (lf 105015105904807) (lf 14630469716) (lf 105015105904807) (lf 105015105904807)) (node (lf 62128917192781) (lf 1144039658134208596) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177905) (lf 7969714098252183502870) (lf 16175177905) (lf 16175177905))) (node (node (lf 7748434236364146507923) (lf 1026915281966759980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819308723) (lf 981879282807242796) (lf 12819308723) (lf 12819308723)) (node (lf 9076770979996205891734) (lf 1022431474018287628) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466033208) (lf 127554355527716) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 270353) (lf 1008919575154917454) (lf 270353) (lf 270353)) (node (lf 4228325425) (lf 9371981913024715604014) (lf 4228325425) (lf 4228325425)) (node (lf 811043) (lf 1022435874480783408) (lf 811043) (lf 811043)) (lf 3293463))) (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 11677925422) (lf 1417261) (lf 1417261)) (node (lf 14698537163) (lf 1035940071327039564) (lf 14698537163) (lf 14698537163)) (node (lf 7315693613) (lf 91268994875406) (lf 7315693613) (lf 7315693613))) (node (node (lf 918813498284261508) (lf 3539327) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7583703087) (lf 123159932829786) (lf 7583703087) (lf 7583703087)) (node (lf 132506252353737) (lf 9371954913417183887446) (lf 132506252353737) (lf 132506252353737)) (node (lf 111830139851395718072385586) (lf 846773497304055834) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429642899) (lf 1026916381478387758) (lf 14429642899) (lf 14429642899)) (node (lf 1107989973884518550) (lf 9371954890327439704108) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 119311374549144) (lf 1022399588717477908) (lf 119311374549144) (lf 119311374549144)) (node (lf 1711436586065756268) (lf 107763951239216) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 55528894275619) (lf 139646903238740) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161600707) (lf 8412643138097551884340) (lf 14161600707) (lf 14161600707)) (node (lf 8707908163813707907236) (lf 124809066807384) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3440941))) (node (node (node (lf 319495) (lf 3457381) (lf 319495) (lf 319495)) (node (lf 103915728511117) (lf 112162668904506) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886822541) (lf 9371972922318135263308) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523751535) (lf 6493974571253223391252) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288473615) (lf 1089620) (lf 3288473615) (lf 3288473615)) (node (lf 3557187619) (lf 138553766936676) (lf 3557187619) (lf 3557187619)) (node (lf 14698569923) (lf 9371981937213971415130) (lf 14698569923) (lf 14698569923)) (node (lf 8389599349) (lf 6789140497428692369440) (lf 8389599349) (lf 8389599349))) (node (node (lf 14563877015) (lf 1035926879268028468) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124557991190806554) (lf 918829987132964910) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101255887) (lf 1022413882503069718) (lf 15101255887) (lf 15101255887)) (node (lf 17114833121) (lf 127555697705016) (lf 17114833121) (lf 17114833121))) (node (node (lf 8412526040113556504708) (lf 1035951066443415557) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026932878448541828) (lf 9371927873127721943092) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870067985174806694) (lf 5903597691702104670220) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359035))) (node (node (node (lf 1253509) (lf 3482023) (lf 1253509) (lf 1253509)) (node (lf 34637904994343) (lf 123158993305676) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858267791) (lf 9298167932724164952142) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718415) (lf 7969822183543728963604) (lf 17114718415) (lf 17114718415))) (node (node (lf 14027202705) (lf 16912523388) (lf 14027202705) (lf 14027202705)) (node (lf 11363716797751741530132) (lf 9297942734051098345516) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12618104419557713788950) (lf 9372026978707803340900) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121147495) (lf 12617777184) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073868939) (lf 112159112200268) (lf 120409073868939) (lf 120409073868939)) (node (lf 103916332548268) (lf 9298122879135705120814) (lf 103916332548268) (lf 103916332548268)) (node (lf 193520556769312) (lf 1022435873407041568) (lf 193520556769312) (lf 193520556769312)) (node (lf 3178761) (lf 114362363281476) (lf 3178761) (lf 3178761))) (node (node (lf 3288670245) (lf 1144040757645852679) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489704943750) (lf 8043699252721969889338) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1080992019110232232) (lf 7674566187574735667212) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3195205)))) (node (node (node (node (lf 548883) (lf 3391829) (lf 548883) (lf 548883)) (node (lf 3959775267) (lf 139649520484396) (lf 3959775267) (lf 3959775267)) (node (lf 15638077641) (lf 1026922977675739194) (lf 15638077641) (lf 15638077641)) (node (lf 1859787) (lf 118756651761676) (lf 1859787) (lf 1859787))) (node (node (lf 13624270987) (lf 3391869) (lf 13624270987) (lf 13624270987)) (node (lf 131404458745999) (lf 16107044948) (lf 131404458745999) (lf 131404458745999)) (node (lf 101553901283135817486237712) (lf 131949449314388) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16174948529) (lf 972880883672088598) (lf 16174948529) (lf 16174948529))) (node (node (lf 5704687637) (lf 1135001673023848492) (lf 5704687637) (lf 5704687637)) (node (lf 16577454265) (lf 1144008871808499756) (lf 16577454265) (lf 16577454265)) (node (lf 66526963769431) (lf 1022399588314824718) (lf 66526963769431) (lf 66526963769431)) (node (lf 1040507) (lf 846777896827027504) (lf 1040507) (lf 1040507))) (node (node (lf 15033704600) (lf 1080977169327194190) (lf 15033704600) (lf 15033704600)) (node (lf 175926021652528) (lf 7896044232040197341236) (lf 175926021652528) (lf 175926021652528)) (node (lf 1859747) (lf 1044959919931719728) (lf 1859747) (lf 1859747)) (lf 3490077))) (node (node (node (lf 1089541) (lf 3539291) (lf 1089541) (lf 1089541)) (node (lf 11068262641749675245580) (lf 112162266251316) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8043708269824413548682) (lf 8486466156383682871372) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175177957) (lf 12617629710) (lf 16175177957) (lf 16175177957))) (node (node (lf 9961448974183116652550) (lf 11543830572) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 91882494582086001678942224) (lf 14630715482) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8855378520966094717072) (lf 9371972927815693402198) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007251) (lf 101165404979226) (lf 2007251) (lf 2007251))) (node (node (lf 2214797335) (lf 95665565057031) (lf 2214797335) (lf 2214797335)) (node (lf 8120639529) (lf 9298239971626505338924) (lf 8120639529) (lf 8120639529)) (node (lf 1558312547387064346) (lf 1022408384810631188) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 2089087) (lf 114361021104176) (lf 2089087) (lf 2089087))) (node (node (lf 88253503491431971867082756) (lf 1035945571099918422) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 46734412128323) (lf 1026919677798547508) (lf 46734412128323) (lf 46734412128323)) (node (lf 57731273252903) (lf 127558584074344) (lf 57731273252903) (lf 57731273252903)) (lf 3359023))) (node (node (node (lf 1368199) (lf 3408231) (lf 1368199) (lf 1368199)) (node (lf 130304812884133) (lf 119859250413626) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062963875027697804) (lf 9371981929517390020684) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7449927759) (lf 6789140490831622602772) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957261) (lf 15033475168) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 138553901154406) (lf 12550840499) (lf 12550840499)) (node (lf 48933972369429) (lf 9298185957018279116896) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566565) (lf 7674638256163890004000) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416458905) (lf 1144013269854748677) (lf 12416458905) (lf 12416458905)) (node (lf 103916399648923) (lf 9371864819434403758126) (lf 103916399648923) (lf 103916399648923)) (node (lf 17114554583) (lf 1022405086678351898) (lf 17114554583) (lf 17114554583)) (node (lf 17047716064) (lf 972885284268736580) (lf 17047716064) (lf 17047716064))) (node (node (lf 10847144904496058220550) (lf 1035953267547095140) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 56630687948871) (lf 9298167918430513791028) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642343) (lf 6051198665889813790732) (lf 66528037642343) (lf 66528037642343)) (lf 3506491))) (node (node (node (lf 1384593) (lf 3391859) (lf 1384593) (lf 1384593)) (node (lf 91276186993368266130636814) (lf 139651667968076) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13893197967) (lf 1135020364117508174) (lf 13893197967) (lf 13893197967)) (node (lf 1974385) (lf 12617678868) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 17046683655) (lf 3422724115) (lf 3422724115)) (node (lf 103916265447589) (lf 8486313016404165951532) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384967) (lf 1135033558257041510) (lf 14564384967) (lf 14564384967)) (node (lf 7986798679) (lf 7969885240535582031904) (lf 7986798679) (lf 7986798679))) (node (node (lf 119859250946186) (lf 1026932874152804428) (lf 119859250946186) (lf 119859250946186)) (node (lf 138551150149804) (lf 9371927869829187059758) (lf 138551150149804) (lf 138551150149804)) (node (lf 15101272273) (lf 936838889090973732) (lf 15101272273) (lf 15101272273)) (node (lf 3293449) (lf 127556503011396) (lf 3293449) (lf 3293449))) (node (node (lf 7046832169) (lf 138547391594616) (lf 7046832169) (lf 7046832169)) (node (lf 5973286983) (lf 8043708259921224646714) (lf 5973286983) (lf 5973286983)) (node (lf 893003) (lf 91268860657676) (lf 893003) (lf 893003)) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1335429) (lf 1335429)) (node (lf 12550774955) (lf 113261375242286) (lf 12550774955) (lf 12550774955)) (node (lf 6107537483) (lf 1144016568390189114) (lf 6107537483) (lf 6107537483)) (node (lf 9224444023323630321834) (lf 81373390077966) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3020038157) (lf 3506557) (lf 3020038157) (lf 3020038157)) (node (lf 8781505959783715651726) (lf 119861129461846) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178595533) (lf 1144052852273938516) (lf 132505178595533) (lf 132505178595533)) (node (lf 958547) (lf 127553416003606) (lf 958547) (lf 958547))) (node (node (lf 810731505810817156) (lf 1144008872412823596) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12013854871) (lf 9371909854331165917228) (lf 12013854871) (lf 12013854871)) (node (lf 66526963769417) (lf 1022413881966198798) (lf 66526963769417) (lf 66526963769417)) (node (lf 2089211) (lf 8560118009296671146032) (lf 2089211) (lf 2089211))) (node (node (lf 2617548835) (lf 117656804573268) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 7600977391653600460852) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 1022435875017654328) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195173))) (node (node (node (lf 565253) (lf 3440993) (lf 565253) (lf 565253)) (node (lf 11068532859376786243596) (lf 119858847760436) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12249124497688531386436) (lf 8412724216084984234060) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16980484325) (lf 5903633724897170210836) (lf 16980484325) (lf 16980484325))) (node (node (lf 783705509597364358) (lf 12080701492) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 132503030833297) (lf 126458870415456) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728595) (lf 9371981935014948159574) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 107762474844186) (lf 2023603) (lf 2023603))) (node (node (lf 3825410069) (lf 918833288956182580) (lf 3825410069) (lf 3825410069)) (node (lf 12416622745) (lf 8043591159733843034158) (lf 12416622745) (lf 12416622745)) (node (lf 14698569931) (lf 1022425976996937748) (lf 14698569931) (lf 14698569931)) (node (lf 1720444884832075838) (lf 972880885953790008) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 99517413499043) (lf 1026940570734198874) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042086981) (lf 8043744285419708792884) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563297027211302) (lf 15235317828) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375413))) (node (node (node (lf 598033) (lf 3391851) (lf 598033) (lf 598033)) (node (lf 8707709976289488486564) (lf 131953878499386) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523139599) (lf 1026933971449708622) (lf 44535523139599) (lf 44535523139599)) (node (lf 7449731119) (lf 91269397528596) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956877) (lf 15435874309) (lf 9731956877) (lf 9731956877)) (node (lf 1466531) (lf 139654083887216) (lf 1466531) (lf 1466531)) (node (lf 12544308436063486623812) (lf 9371981940512506298464) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7852564533) (lf 7231952427191074488352) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269787) (lf 927843786745823290) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 963865983540953134) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123159933796558) (lf 16845586458) (lf 123159933796558) (lf 123159933796558)) (node (lf 3162371) (lf 13960183888) (lf 3162371) (lf 3162371))) (node (node (lf 11745419427) (lf 1135032459349426276) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821735768226848774) (lf 9371972909123995729972) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500738601) (lf 7231790286609372577804) (lf 66527500738601) (lf 66527500738601)) (lf 3375425))) (node (node (node (lf 1646761) (lf 3539315) (lf 1646761) (lf 1646761)) (node (lf 97318524510375) (lf 123159127523406) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712209) (lf 117655797940308) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992432) (lf 8560172037099036901396) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403094675) (lf 837764097616855084) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 8264979109117012951084) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 1022395190134030348) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 118757993938976) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214813709) (lf 1135019265209892940) (lf 2214813709) (lf 2214813709)) (node (lf 8523341871) (lf 9371954891426951331886) (lf 8523341871) (lf 8523341871)) (node (lf 1843361) (lf 1044959919126413348) (lf 1843361) (lf 1843361)) (node (lf 3244303) (lf 8560262142076933308496) (lf 3244303) (lf 3244303))) (node (node (lf 12416524455) (lf 102266124582956) (lf 12416524455) (lf 12416524455)) (node (lf 7047028805) (lf 8043744288718243676218) (lf 7047028805) (lf 7047028805)) (node (lf 909355) (lf 96766418878476) (lf 909355) (lf 909355)) (lf 3342663)))) (node (node (node (node (lf 1597575) (lf 3277145) (lf 1597575) (lf 1597575)) (node (lf 11745452171) (lf 123156980039726) (lf 11745452171) (lf 11745452171)) (node (lf 13758980291) (lf 9371873843126332932172) (lf 13758980291) (lf 13758980291)) (node (lf 7584194637) (lf 6789122473134578204686) (lf 7584194637) (lf 7584194637))) (node (node (lf 112709673787531) (lf 3408255) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288719405) (lf 131955757547606) (lf 3288719405) (lf 3288719405)) (node (lf 132505178579145) (lf 8412724221582542372950) (lf 132505178579145) (lf 132505178579145)) (node (lf 974899) (lf 87971265249306) (lf 974899) (lf 974899))) (node (node (lf 1252013892092182534) (lf 927837189676056622) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1107989974287270054) (lf 8412724198492798189612) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 103972048137830297449857048) (lf 1022431474152505358) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1711436586065756268) (lf 1044938479454978096) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 11476983971) (lf 126450682986503) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 8855355988668131672116) (lf 13356277955) (lf 13356277955)) (node (lf 134705812644005) (lf 124807724630084) (lf 134705812644005) (lf 134705812644005)) (lf 3260711))) (node (node (node (lf 1613957) (lf 3539297) (lf 1613957) (lf 1613957)) (node (lf 95119232770189) (lf 131953475846196) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 9371954907919625748556) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484269) (lf 5903651739295679725588) (lf 16980484269) (lf 16980484269))) (node (node (lf 927837190347636870) (lf 13825064965) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1080961229026295952) (lf 139653010145376) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6107586627) (lf 8855446081551400173658) (lf 6107586627) (lf 6107586627)) (node (lf 1859763) (lf 8560226083593100328986) (lf 1859763) (lf 1859763))) (node (node (lf 5973155865) (lf 981883683739484212) (lf 5973155865) (lf 5973155865)) (node (lf 11585104751532957909034) (lf 7527109347266800336942) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1126020317460381850) (lf 15234924564) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2089199) (lf 7969930289725995352120) (lf 2089199) (lf 2089199))) (node (node (lf 125906229502117) (lf 119855693889626) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 8265123228703135580212) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608413863) (lf 1044959922079203408) (lf 128108608413863) (lf 128108608413863)) (lf 3506485))) (node (node (node (lf 1253511) (lf 3375473) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488437388) (lf 113263388508236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920480632667160590) (lf 963883578008715342) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175194287) (lf 96766955749396) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715085) (lf 16107233392) (lf 10805715085) (lf 10805715085)) (node (lf 1482805) (lf 6641611587432091074604) (lf 1482805) (lf 1482805)) (node (lf 12544308436063486509076) (lf 1035953266674679908) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16443547829) (lf 101165807632416) (lf 16443547829) (lf 16443547829))) (node (node (lf 6107127819) (lf 1026922978548154426) (lf 6107127819) (lf 6107127819)) (node (lf 103916399665325) (lf 95665565368366) (lf 103916399665325) (lf 103916399665325)) (node (lf 139652608213198) (lf 124807187529760) (lf 139652608213198) (lf 139652608213198)) (node (lf 3449251) (lf 118760007204926) (lf 3449251) (lf 3449251))) (node (node (lf 2751782949) (lf 1080990363332509798) (lf 2751782949) (lf 2751782949)) (node (lf 7896134315035445444742) (lf 9372026952319524274228) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1080992019110461640) (lf 846761401736445964) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3506497))) (node (node (node (lf 1812045835) (lf 3424633) (lf 1812045835) (lf 1812045835)) (node (lf 97318524477583) (lf 13825409102) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192783) (lf 1144037459110920276) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194321) (lf 8560262109091584475156) (lf 16175194321) (lf 16175194321))) (node (node (lf 12013723795) (lf 94563637493767) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 9371864818334892130348) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16577650887) (lf 1022407284762116108) (lf 16577650887) (lf 16577650887)) (node (lf 66528440164409) (lf 7010555471708161441828) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 156132798840844) (lf 1144026464598868044) (lf 156132798840844) (lf 156132798840844)) (node (lf 17114325179) (lf 9371972905825460846638) (lf 17114325179) (lf 17114325179)) (node (lf 15101206689) (lf 124807187660848) (lf 15101206689) (lf 15101206689)) (lf 3162391)) (node (node (lf 15637749925) (lf 117659287601196) (lf 15637749925) (lf 15637749925)) (node (lf 13490512069) (lf 8265123232001670463546) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133264657432618) (lf 101164465455116) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457357))))))
set_option maxRecDepth 524288 in
private def p32340 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x222c3b950d381ca01e2868c04d009e0c8a4e2c3ad09ad26e64dc89b700f1270e4e189c500f1433e3cb8768a19b147c3b6c0590eda207a865c76b10f220224eec71b06d927664ec89dd00f143267c3838e905b054c03c47398e321c6c0b6416f8dda12f4297882d107a1f3c45283430bee1ce20b6c16f004205b2863c24706d943161058342a1870acc860c65f052d1c7e7c586d10bde1c7a29ac3430fa214d285fc4c1074e0f7a85ec327063e03f40a28128a177428c29f86170992131c10c8215005942e60c48ee6a16f18ac39247d18fa21f8c4174fb99f72209240cc88110313f1638981611f8942d63f187d090a7219c429489b91361f1c399c70f0e661a7c19f4835906a159a859cfbd111942c633b829d052542be25e852ca15b01dc160502d8c4240b2855c891106940762c1901ca1531bac3268730a14f076c14a50a581b602e2851c60f0d7a14fa850c3cf0b6141062929040a13f178484ec2010671426e2808326a133125c23a5097853e0e4a84ac41d0891424e2058078a1231db402c4f7f8e36185411082231efd423e25e84e68b7f16fc2f247658eca1e8a83dc64720f5209e4138730a11b05dc119508b8c8e1cc242cc8590bfd422631a9087884e41b2842c70d0dda1cd23aec75d111d404e23d8678904f1c4444d889f0eca1d744468827202617bc39250838c6a4206250844ea0671c4420b8629206541fe10e8616a0f71c44292907b208141f63eb8392a0f7209439887650d2641e6446871ea0ef227441250418e2214c429785f520811cde3878736a0eb1c6c111816706b541ce1ee8190a0e3194c39b483b8cba3fc2292c70d1136227c3b2875d111a209c29247618ec220ea7cec71b1f391496298852f0bde1a5c38f45218a16139a15ec52100ea149215dc2bd00de0aea837c6fb064d41b632e8616885310a4212802ca0d71c3c38f9069a04a419e38786eb0c9a1cca2dbc5830b6d41962c5866307ba1bdc2e35063883a40d25d9c6d1176541860fc81f30b49417e2c5858f03b921563b288550bfd1c9e39385ff111a227442a505d8ec220b282dc70f20ae1c7c82cc88d0eca209444d8faea0af1064329870f0d261a5c39884b10a5941564488826a0a7024c0b2842b00594146211841f0059413e39884b18962209a826c02902d5412e04983a9020a00b2824c3630c7e095a823c27d057d41161548676a087408c45050418d3a1cc281fc58d0b1e00b281ec6ed0e611ffe43387fea077188423d8415013610e281cc677206f223c4488860a03f3e1442f47af8c42407c33b87af113a217a81ac6411fe140ce44f875d104e226c3b2888d0e3e1a5c29650318c8e40be3878732a05b0aa433c502b8b121b6c31b85a4a053087414b50278b1218ec7f85025a016226a80bc70f202d408e4408850a0430834138501f84120a84138485790ae17fa80ec3cf0b6d206e42988671035406e23b8678a033038415f501784120ddc14f90098e72402413850158bfe20ac4338858a0271c4429686970e45404625c84e4a01f1824300900e8e631c3c398500f8db61692806c8252017227444647b190ce1ec2804c7b110ce228a803c0bf017a008403681288edb21743b6500585b21b0c0808320860b00f40f9819d03890bee17d86b10609029601c82470149400e07d80f90d85400616783549fff1bec0944ef3859a0c82089c03b059a0b6408941918df20642777c4eb09e21b0a776ceed1dde0fb47794eed87de0fe47764ffd833a070c0e086df05fd3fee0ce81c29ff301441d2841d07bd3fde23683a507bd3fd60cf822487cb3df47f983e507c611941cf84489fe70ffc20084489efb11b47be4ff18e36085c30b4fef8cc63fb620e86169fb3084c7ec4feb809e07dc03c4fe981ee044a7f3c53b0c2d3f9607b814b02253f8e10986411fc3108430b4fdf89fe13e43614fdd829e062a7edc40108ca12ca7ecc66505293f5e028840500f13f5612382c09fa7162c38b86f10d853f461268fca9f9f3f2c053864104ad3f3606f818a9f9700e4052479791161e5a7e4c14f03251fb644487ec9f8f127403c4fc5868a1a94299475f835a1d7a7e1c40f00f117b62f68727111a1d943e3886d067e17ec35345ed8bda17c4353833f1f8321c444087ca8ffb03d408c475f876e1b5404d85810b3221143af87a70ffa08d42fe843a9f7f12e428584e49f7b22743e34fbb9f5215927dcc89d106512c63ae889e895712ac03884b09f070a7c7c142358c5a08d27cdc5810dae189c7cd4fb7859e0c0a2d1c5890b453ed63c188790eed3ece37d86c29f631c64210853e9f5f1c3c32984190e621a742964fad8e2a18f4210872d0d5e14fa3f0c8a707261d8e3b187e09f570b543614fa99f0a20ca7d3c7250be20cfa7d2c6d30c561c827d1c71b05aa0d527ccc3410d323e627d0c89f0f9322443e44235813608d27cfc2c5067d3e7616a821d06a93e6e0d685989f330d0c2f887209f2f102c2f34f958e1e209441387650eba223444f871f0bd61cc27c9c70f0caa082439985ff113e215e44888569f231b1c31487209f1f143c3748f8d8d9a0cac3834f8b8e2212ec2964f89853e19541bb838f0e663e1e3eb8f85913a226a7c1c18907253e0604d817e9eff14fc26384c9005906462c5866503b6171a0c7c18f00da06427bec3a507cd178603680730581177e2ef80770bc1) (ReplayFast.packedGroup 6 0x44068809006a27306fc17e471fa0aa1d7438f5137824244d63bf875aa2671b6c2d15131811602e27dccfb90acd44be26b912d90262122895c6290e4144a636386292242449e8068720a24b037405e51238ec21592890c4bd223f105c29647278e1a0834393511983f60722888c2030bc5442620c852ca203135c871c8111051437620c888d20ee3e2a86cc6cb0a221c0a869c3b70b2943162878702a17b080c2f350bb9032139285bc0db017942be1048844a1430e7c1f150178b9a1c0a805c7570eb540262868702a00f105c7c54ffd809244627eac719217514d638985349f9f1c3c80445ed8e1a17b27d3c70d1f4d2e260258b889f8b16248844f9f85b2440240dc58310353e6620b8fc49f13435c85e416f8e2605ba38fc70d0e3d1ebe15087ae913b00f47fe489180723f3a445c70d1f3122263878f8891031bbc850487f8caa405a1f2c05107c921e62c1911090ef1c4c7cf4875808a4362439c58321c521b602790dc90cf080486948658e1e402a42ec7132189216e38890ae90b31c3485b484d809a401a421c0e11fa916d62c185b486871c4c1a145958b0216522d8c5830b6106c601a81b0836700d40d941af806a06ba1dcc03707710276018809c824301140904123808a048a08fc045023d04460198110815f010c05740b1808602c2059c0430165073e02381ce839b011c0e641b5806a06d20e8c04703a10f4e02483d287ab01241ea43d180920f421ebc04907ad1cd638787348b67160c2d947a591221e923fdc8910ff5203e448880e907b2244421476f913a1dba0cdc89d0335202e44e884c8fd321743f4479f90ba1e7a3bcc85d0ef11fce42e880a8fe321743f9479d90f21e723c1c8790f051f8e43c87f08f831f8c3e047ad8fc61eb23c8c7e30f21204e41e8812900320f4400478f907a1e3a422c86710b120c64338864873b22041ce4823910221fa3ddc8810f75204644088108fd7220442247d58faa1faa406c7d510451fde3ea880c8fcf1f543fb47b590621ed23d0c8310f411e6641887988eb3222c3ac47e591161f9a3abc8890ead1e6e444879a8d4f21dc353479390ea1a9a3b8c8730d4d1dbe43686a68bff216c2ff439d8fca0e720cdc793033501663b880588ed31dbc02c47678ed201623adc76700b100463ad80108eb31d64008511d876e189436a843b012a09740d18598a0e31c3c838433f8e260cfa1a3c713068d0d063898340868b1c4c1a247258e1a1c927c8c70d1f2114c638885308a5b1c44296452f8e2214ba299c7110a65165e2c085968b3316042cc475f8c5a1d7a852c04b21493b5e2c58ed6a1ef18cc87b50bf80a242fa861c21321853ffe0268ffe814b038405250618b124182824c2172091446e329903ca0031c6c8004f7d80a23df27fbc0511fed3fee0f98ffa9fcb00ec7f24fe980763fa20eec04f03b90f8e02883e287cf01441f343e180a20f821efc05107bd070e01e81c286bb1c6c1ae453f8e3214fa055c0390155029e01c80a68343163c0d043ab8b1a0eaa08cc03b0231045601d81148177012c05d40bf809602fa2e3c58b0b8d1ff601d87fc8253013409440bd809602f205bc04b016d02e602580b8815300e405440ad807202b208bc03b022d046e01d811a8b4b16242d245a98b1216a22e2c58b0b89170e2c585c28b83162c2e041c1807a07020e4c03d0391071601e81c4838f00f40e343c3807e0f0a1e0c03f07810f1e01f83c6878b00fc1e243c9807e0f221aac71b06a90d5e38d835686b31c6c1ac435b8e360d6a7d2c70d1f49169e2c485a68b5716242d5472d8e2a1cb2231c04b08c543b631a90eca1471c64851505f809e417a3abc75700213b6e06880d51db544661f690e0971302dc046808f0c2d2cbe5978ae7854e0aa45734b2f97120a7c597511787c616341d386c2a22b184411182210d86130e26184c50059444e0148021085d444632685b288c70374231808f017109e613c8277063d443e10e837d052d4436025804f0529442e31381ad046144262c78611038a0962883ce071ce205ec774510582a20652881c17502f63782880d0d7004e03f40ee8326a1fb0edc87e50ff803600740b550fd9cea3adc0bc8e08a157062455e4e9d9f0a2102447d0ab111d1f1e3868e9c8ecb1d943e350798d9e188c3869078a1f71b3c31187218e1a1c8287cc7bd0f53219c3d450f7807200fc2508452a1eb10647c54e9982f2353a723ce991c8e05e46f150f39f0e0e42391c70d0e453e7e1068f9e847308e430b500b897a14ba74ec7211137402c44d480590ce20126f2c37706ea246a6efcddf1bca05e474e4ddf82ea05ec6ef50eb835a43aa878c2c505c943be1728847908e219c3de50ed807200f4159821304b143ae36b85810c4e0a7c10485970462211444087a69f833f0435350e98cbe08741be829a9dc3019403482b89daf19642e14ec7807a00fc7638ee10b263b5a428cfbd0fad2096412889d10661592401c8511102200a873c2d5063d439643388468eeb010c44487750161438e32685b08ed721e43b58058a1c31244865d0cb00b1433e02c90cf035d437e42288811125437613e81dca1b720743bfc8890efd434e0a790d290df224443786a68efb222c3be50d981d60482254c4a900f1435e026804f064d21c644088710d4d1ee644887b8a1ab22243ba481b8dde139440d85b08ee7)) (q (ReplayFast.packedGroup 6 0x457e32485830b9e457a97ad1510e0d06de0db92baa5e7174c38152f183b200b27f7c58b1fdd205e40b84e6a5df0eb42ca4fab8e363eaa976cf8521514bae85a88a7205d4ace313832b035a4aca974c5cb0c8a4112973c2c720154b9616686fb06414b8e381880b0b614b8681792df8bee0cfa96ec7bb104621c417384cf0e0d4b6e38292d99046218a96bc2a9046143c619590f0a08b188482252d58e02135a3b8c8450ee14b4e872882aa5a310ec4008848a59f102c1e452cd8c8e0dd492f52cba0ba225c39252c9a01a14ba963c851071d4b1638b86f524e521a64008868a587191c30f84870ce94b06105833ea547191c37285d3254640ba95fc4952129456e45188a121ca208c2cb87050346456a95ed2ab11454aee1678fb705fa052c08a52b98c3a1c9241ec83d10c14ade92688a0a56b174c959c597255f4abc38252b18ba61652957c83d10f9479687291e4a55b172c2ca52ab906219da954c11d1de54a9e7c287309f533ea439852a5a03e1cc28dbc63b236d472e38d91caa547407c33a40ff820203fc36152a18106035c7e580a724ca02dc94fc41d0cd64a1a94ec7e70ef54a6e332829288a703640c5444b88a61814225529985b608841ad5297829204527f6c3c5078218e47f652958062033c3ad44418b3611041e152938c0e185422752918dbe16aa947c7e70f111ed63b487b5055d4a3607184b2a40301cc900528b823e00340e652898c02182c22752878c824742942c7d707214a0e3cd81cc8eeb02043ba528181ea045293fc61d207149f630e91bca4f71be433281db0b8549e631f86b78dba1cb2222c43d088a185a192c1e9006a01140989090863b0c9435b831ca3c308148f05277943e2ae41508a02a4eb040c3615273859a1b0a2cfc59f038949c62d085e8862b03dc08a4309862a0c243614317862e1b0a937c085014d49b6048816aa4d7073c934c79b0f29499e16c802c83a304843c387a103a1499604180d701711cce7c28fbd0e65498e3ec87d70f923e1439952618d7e1acc191525f8e26497442287cd11461cca92ec69b0d46496e81792599f420cfa92bc1fb038940e681c8720a4ab07f40e15253825e490c078877724a31e0c0905093807e424a007d09100b21e143f38121001e0f42927c80f10f949364118704a49712f425c8c7ca4931ba428784e4a41b48341c752478d3e0cfa922c14b05e20ce2921c0810161394e0198037006a394a920c6f90b8d36fe1fc8dbea47f065c0e74cd999b21734668523d80de01b419c523b8c5648e63688720a46f01b405b52359da63cc42b18f2ea46748cc5f186d9192948ce36586cd176945ce3699172a4630834139522f810602da850c3ff214148b641188a0a4570acc1c25229832e06ba913c2450385489636d83c50891488e01f80390899488638d82d51f65487e0a6811aa43b1ac41ad51ff85aa47fa16ec2dd06b5486e8128722a433037c05652178cc6185a90ac08502d5484e0d18234a423022c0b5520f8caa40ba906c7a50fb1482e08782e6a4130b541904bbb98ea043c5dd52078d8e1c8a902c2d506fe0d5a901c6250b31480603682bea3ff0df48fec21d06b947ee20b843aa3f3043c26e478ba0ee1e2a8fbc6e50e6947d608291f3899600940b551f183b60c9a8f7c6290e4947b619091eb81fa04a27cfcf9f03ba008c0b551e98d3a17d429651e780da04527e7c6551f9d47960d18596a3c7198c37b83dd0b81478620885e8a3bf06b436b8596a3bb195439b51db8da21c8a8ecc6e710e1475e16b81dca3ab084c14b51d38dbe1b0a8e8c2130c2d2ca6311862b1651473e25d852e8b330edc2cc51cd837e0c0a5cfcb9f08f22ea28e5c2cf222a40028e4c34f0d85471e2148616a2731b7c89c51c58e42409439a51c3a22a0d6a8e0c639237f1b7c2d1416f82c205ba8dec6d30e4146ee28684e6a373143426b51b7837e16928dac2cf06ad42be32b90aea36717242e151b18da61c8a8d7c76f111946b63b58776a35701dc03985288a4312e429046a78f821a9a8d4c41d0aad469e2e485a482a305442948071032546968068530a3470b3c17f424f849e185a8b2c4b922c91df63be8766a34306fc31d85aaa33f18e41e2519d8da2466e895900d200d46662f78720a32f0d8439651958cd6185a8c9c4b909ad464610b8354a31f0b3c361518d8da2142c391888f0acd432e1fd81f1091f432c247518b8dca1b1c7ca5189842e40028c3c0871f951c7e25d871ea30b0e8c1e051838c561c827cacf950a5a17bc2fa917b8e424094398471f8da21c7c7ca852d113e45ea8c0c50f0acd1f8e3f18808a2ff17ac398517d9f0a14b48bdc5f50e6145e62e483cb0b8145de82e852ea2eb40943905173821e137439091719026225a8b7c39f07bd448e89584792246225a8b6c72121660d028aac6c9097a14348aa516b8cc21bc42e385c103f217a28b4c0fd1ffd459e82a852c8fab0ee43ea8058a2cb143427251638d9216528b0cb8908e9457e44087031017202c43d48178eba205a8aec639077e168a8adc32905f9456682e8792a2af18dc8995155876e44028a9c08b016d45463ae887c8e4f1054393514f82a614a28a6c6c90b9a1c128a5c2050bcd20d638f8834a2931c1c8a3c8231051451610e8354a287449c2985141858a0d0289fc08b017d44f68018116a2771734869c62521a5) (ReplayFast.packedGroup 6 0x3f2a8afc6ef0a1a457a9e8c6c722f54f3e3208fcb08954f360d68efca7970f3c40dc5cd10353ffe7ff93850d854f26848881f0a394ebe19993af0f8549d60829274847f08fc30b53c7832e07329e2c445014d4e5e01b83f321213a9e0bb8ea6810302049cb53ad9d4e4eb472d53c38802119c1ef53c18886029a9dfc46b01ba02e212fc4670171095612a860704bd4ef69d7875aa77715c415e478987aa1f9c3c481208b7716ec0ee865f0bcd4ee62d085e4a76f00847e547e98fd2146a9dac40b07894ece20283e2a763102429353af8efe047a9d6c1751d994eae06f80a6a3a70b348e953a9873e0ffc1e053a787da0f429d2c07d018602c29d1c0ff0251035e04180d7014d0c3e07a8128860f0c3c18386c2a74323c44768078a73f004c00d8078a73b400c08a539b80da01c4294539980920e5c3ea5395840a1792043c0870112185a928c4f3272903ae07592508a4710340a384f30a454c8e0f99322a72f11640585395828e47aa9c9c0d71f951fbe01c80df00f11f961f5839707a20ee43f287eea7230dcc43b538f8d8e1c829c6c37504161cca93cc36524f10a161d183c684f709ec1428616846f08b404e422f845e17c411b5271881649c29c5c197008e1d9c3b487970f4206bc14f81cca7131e840e7538780e201bc1e2802b03894e1627d9383820204a29c0c47107bd4dfe0ee8023016d06ce0ef819703654df610281fd0b4900163f89091000a0f429bdc4b3095a18cc2284fc381ce3f0a9bcc081015d0bd617a9344a6ef1b7436d81c4a6eb095c12e80e1014d494e0629252a69f18449a75373818a347a9a7c25d269e096a9b8c5cf1901312e2e58c4aa6df1a2c2ef4d3d827a04d469e522f81ae48ba9b6c70115894da601e803904b94d8e6c8838d1afd4d3e2c4858f24ad4d3608a82fea66b4cd417f53378e0235b299ac321250305049405333829206520d3c63f0d5a069c39650cf832e433a7f2c14b0629341e06580d31a0d31de010811498e731cc63b4fc58616475269bc01b00ba029a697d265052927266d185631b4d069e0d385711391349e3c28120982734dc2718d269393304c0d383650b1616344e48bbb07c632ce2a383e0977701d403b833893930d946098fc5034e1d2c35986bd0ae62724283811d1fca35a24e4cd691b72175c6e08fe509c601144e492451b8a07dc65985af1af527266e083ef027a2724113933f048e371465985af1a5e2eec6de8d3b8ce6362a697c58b0b1e34ec6998d2d1a5e034c0f78673006a07dc0ee82610f693f969998fe5267e00e40428d4d009a03f481f53339aaa35340ba87fd1a7d32ce2c4858b195232cc2e98cb0a547186c9514c1398263f162bb81a69a9f052408d4c8b990a172c6454cd39852309c2e68c24999b048460ad0db0a35304e6cc8d6918264d8c99f4c13999a069c1b1836519a61d2c6d98c130e02487c6b34c139a9e16242c5934f02c2304c60785cb1829334e1b28cd31aaa36ce07b811899a705dc9b18d08999b37140d385890b161d2c2ef41a7834e063c6b449c7880e4d4a2ebc5890b1608142f280750671069e7e2934d06c60d944e385d7034e27262c4858f2665175e9a689c70bae0d940c1931126c1271e9b48dc48baf4da47e2934d06c60d941268247266e37140d3c589034e17342e78c05199a1d1466c83752669069e2c4858b180e271c4e48ccb1796174c2ea85d7030a061c66987690e8a1e8466b83751ae636cc0d3830b039e35ea9b5cfbd0f6d4da61b285890b164da42f280750672162c2c485df0d164cda9b4c203040a4cda9b3c021014d35862c98d60a6cb04bc0905363848e4ce26a5c049008a352a9a4c5890b161a242ef4c738b12162c63985cd18e14cb635986bd0b161634283846507c13f169a683650b12162c31f9347265a4d247e29105032a01d403985e51b8a4d866e087011b314d7e348935d8e861d4a9adcdbd0ac637029acc3450bfa14ca9abc5890b1e07fc0e250e3a1c613629aac4bd0a5d4d4e2c4858d07894d460fc831ea69b4d3455d534f8c1e1af429f8aaea69b063c9a350d18d661afc868534b9aee350c1718d9ca69301940338194a68f06246b453458296046a9a1c37514954d0644f87c906814cfe684817b1a7d4cf62c4858d267710241e253399ad24cde6cc838d1b154c466b48d0902f605dc69f93111aa94cb6996814f00ca065299ac60f0d7a16242c58c051792332c833889f0f9245040ab81610a7e32ea999c1fd03894cc636b859305c94cbe1b18a50a65b3f247e2c06f01ca037c7e2532b905e42d41a053298db61cb2428c85107254c9e32386e5205d46de36f91b68b7f10142df476d8eda146a3f1c7e3091913de3008607052d100e0a384f70806149a2dfc1f90b7d4c961cf83c48fd31fa440f4505825213f627e85050d850c5e7ff8316a64706740e0532181c23f2a98fc1f504061712924c4bd24914c7616a931b8df20c8298cc2db04420d5298bc5ab03fe168a98ac639077a16aa989c64104b94c460a68fe8a5631b24958530f81c2039c2264fa98a221b947d48566a61b039488252a7a54e21ea0e4c1fd039120d62888834a61721ec38348818b062202984c6c10a723dfc1ae5307a01a14ca982c721201a4422981d183206e4112980c6e90a1e1c8497fd1510e054bf637a8faaa5f70af476852f9a07e3eaa97bd2d90ce9))) (q (q (ReplayFast.packedGroup 6 0x1c6c2b982990a863cb41a885390a761b0c30b86f90cd93cb616a835d0c2a0884111853f28ae1ad426484c7007e435c016429985aa18dc36d85890e360a641ae941f21fe515c79686fb0df2157c8138617230a517c18e80fd025205ac03a8025010a4a241e0545fa0c207728c2c6370db62eec9be914b0382403a813c03f083a109421483c101fa01dc5dd81dd06393cb601f90ff283e1b0c93a904b074605ac30b84cb010a13ec94483211776461214cc2d50b121c6c30686150442088ca2b82990df61be42af90a108ea02dc038806f0bce3ca60e085a4853300fc36190d709860e8c2af802d200a2eec91e8fcb053131ae6358c6f86e250a43a683710ae215247ce8b2f05762b64551850d1e3531ae6378c6a9c531b9c32285cf0b66202c3824c6f8e9a38a456c4bab95b2173c3738bab0d962ac452184bb083231ba714c6cb042e0dc416a835d02ae1bd439f85490a8a409c551841301261434374924b02d603f419083290e0e21f482a8533156131ae3a685450e9a1bd416a8c6b15aa2b6415d8b2f06e215c42b9854b0a92518431c945f06ba18541118449017e45bc551850d1e5a3ca471484591501518e3108232a8bf517c1b7546195022a8c536850d08f63cb28a4cf8903965182635c74d06e20b5437a91ff0a9615242a2815728923e240e5945f28c233bc6628c6b17b232d436584bb08320cac28686e9229214caa30cad50c8a2b6436585cf0dce16cc811885310c6220c82287030a1a2c52a2fc5890e361b7c8e991f3a4ea47caa2ec711097621ba9a8c5a51f2e16aa8a3cbbb229531be195914698cb16942d5840b1f2e452c9a84bab975631945a98c6f0db212ec153832b0b9e1b9c382888310fa20c482a86770bde14ca8a3c533228e1c12a2dd2d90e055166365915ea8af16ac98b81c0a8ab134c79345ff882e17fc42290b510563e62a29d03d097a459e8b3889ea8a3507c92a544f810a02aaa26d045269b215442f51e58ba61b2430d92bd264e0a7445191e504ad49561679254a5771b7498c82cf23120d5c92ad2bb01ee3edc92a82fea5770b3c95d81c300e607f49a64205840a512e20285e8a893076ca128327063e00a4a23c145025151160ed86f924f60c7c2e483290e09510e2e48676a8830874800543f854e4af2a1ec5d327a150ee10d81d7034142fe93d8191080a42fc7fb853ea873188c3678596a463189c328508d82ee0e4a328c29f211a425a137c20d0b2e16543828703065e0cc41fa81af0f2a1e5c3cd8767054a0e4c062923104de19440e753d18c964f42a1bc1d9034140d62109034a34b105c8d290fa9f8f128c7e35299a83e4a62a1ac5d328674adc9935431977650be10285e8a57b191c30d93270ba64af2a16c29f0412442aa15c20b25ad42c6332927b03b617248585411911a17dca085429842e3e8aa13c2130c6a185aa12c19124f6508e20283de907718d4213883aa8430b541ad52578c824c4c92b825aa83f008c013816a8fc3195415387e10e6d450e20b9142a5b74b6c33b53f7a45a4c9a9f6c20905423e9488587ad113145d62e085c5060a4fda254d175205d129e25384a8a7d746f48598876a75f0b1496053718ba64dc2075c12d01d5470e38d91c280030fbc00043b987ea0ee29ccc3eb27314ace09893ae8daf1b5c95952258c7a489288ac71b2229445e0289116a3271b448c953d58c3a4fb29e8c61d27d5497637293d08be717cc92e5101897644023d7c64b0f5d22760f9889c801f04cc00740818192020211bc0cd046d474e2c491d28b7707e42dd514d8aee063a2c3c42b27a91616373914c8337161c0cd439d8b0a0e72122c0e10489349e0ff8d26a7c311ac8924441881e11022cfc36127c10c3e0ff859e8283050418745238ade148a938c1ff24e148a60ef9228a563186c958534f8c064d3a440c64f1101489e0fd92269653187459448798dd621e243ac12d10e921ce375887290db07d443648438402210a9c9c08327254c960a4831487ff0ffc99251a18dbe46828b7c3ff22dd3fee01e8ffaa83b0a9ca0a541b86fe3e8a168c2d305a1506682e8532a1e31b3487854178dd221c2943d287087e0962a0ac373258e4e42a09d0b511321c8aa08cfbd067d503e180928106454bae1ba816125d60d0aa06c5eb0be2496a84dc19103b6426a416c201105909160fd824505810bd60a582f4a8170fe406a875aa813038c05653b98c7a1cb2693c40b27710bd617a939c801f138c002c0f10241000602484e3001e00140008d26a80f01dc03882be8ed70114099876aa80b07048df81c2a80701dc03882b90cbe0b02a00c65d057d4bc602792f0a7ff03742359130a7fb19ac23a53fb8c6a1a429fcc0e127a54fde300860d04ad3f0e1018fc2a7eb024c0488616a783038c9e042d185a200b29f9c65d083a4dae31986168fd30b149c8936b05cd0ee63f483b8a31f1c6c8c74b8981b62e229f8c415086d4fbe28887070d3a135a9f6c2a9230640de81b8678a7d70a9c33b53e988020f829efc14903150a669ef83c085230a64306829084e7192c13953e78b06191442a53e594ee4f8e2a4854b14e54ca631b9328a7c3400436e86070e594f7e9498feca7bb14fc260855ca79f4f3c22453db8df6141a9ecc1b90341467e8cf844ea55b186c95653d78292045418a80fb0a7d4f560128029098e05a429f53d3810a) (ReplayFast.packedGroup 6 0xaec5978f22a2eb1d1c1b782cf22922cbc15d9174a3e3397c75581791bed111e21f84470c2d45d61bf8f22a2930e048fe4847897639ca0e4c1c9108e2b7288cceaf1dbe05dc6ff484795ae49e4423504d8c364ad2739c4170a65211e1b18f33108d398e04380a69a6b085ca1048479a6a211a72dc54102d539469ba808504b934d61b19201213a33bc79c4cf58c36174c958883d0ced211e82481a3042e0d8c31f872d0d620d6c99492331b6633d430d8d35054e2e3459e85d3021e0cac2cb884705d134d61b19329042e18fc39686b106b636cc67a825b010a412435481a71a6a028c72884210a8640d42b9866d279e0ffc93891749ca30c14a0f816b038a03f40fe83229a6b029c9c3923d1e4e0edc6798f1499eb2f5c5bf810f054e396a0e4c1c915b9338e1d086168533038405641c999c604940e4829919cf3ccc15d4ce1a8a20d6a599c63d257d2cc65958b3116662c7457f8bdf8daa186c2e984bb076e105c5ef85948533072414c4bdfa5a614ca14ccf1d1e660a620e4c36103922f7c1a593f90bc2046c69a910697bf47fc15d41c999c20d2c6d98e73209a2f7c6738cf5021e06b41958e510392398a826c2a91e4539ce5958b3115e22ccc2e9810f065639cca188e6299c32b5c50782a919de33827e9c64b0ced3e7643e87b905cd338e671932915b93d160dd802c9e7f0ef42654f3386fa3e726f9cdf31d993c4ea2b8f2907813a9e012904c9be73a9c6f94ce399c60d8456e4ed18826185a671c12519de338a733c075031533ce628832b174133be56d8ceb86562912672cbc706563322671cce3069636cc79d923d1fba4f4c8834ce3a3fe0aec14c8ce19e2a48f49a28fdd175531be374850d0e0d2eae7698e5f02ea3aaa5c5cedf02ea39a214ccb8b28c22cc2092c12505321d1c6374299824a0dc4a148125053231bc1b88f9d175532e62e9947a97c701441ed802c97570dc495d8ed115b50c4e0fb81dc824b0a641b8812506262f8c1af82170dc22eac16a86f523fe36cc2bb854b0a9251247c485df039632e46758cf319ca2f7408785cd1d0132e656c86cb159e173c71483891df12eae1b8871b15aa0b541ae81570dea152c2a4854519722b3c3228baa9973162c8f98fd297c71bd416a837117c647fc2b8854b0a9251248a485df19c233bc6758cb50ba614347bd4be3965e0aec56c85710a922a8c4f6c50d1e6127ae2e7944c8daf038c9e94313824a2b72140d2810601051e30d85cb25d220f48ef412585321ca43a3872b06c20d8c0928adb06e23b440a3923d213e47fc10e85430a7244c41488297062618247d5414786e2150476891ff1b6605940b3828117be27b44f58cb90656043c81f86e90a1a399c0a386d685033b448ff8165043a0b5438d85711da20dc45f185e102520c8418e86b305023f9a5f1c3712536177c5f1850d18d615fc671832b070e2f5c2e98f3299c73c4c7a286731e7d2f8e6578bbd162e174c19582a91e2d04961b183610e8e04945f18cf5166633a415481ad021e338c2f0811b22323952671ce5f1e02046401381c6824b1d1c1b0923306c61cac3948371024a0ca491e9345213e3b4410e91ff2536519c37386d719c6072c8b0c293052219ac8984ed195ae29145648a0f28fa28aa6c9c60d0c2218548b041258ae204920a3c71b0df24c748028147025134d62f0831781ca062a092c2d524660dc438d85770ae63b448ff8db323e21bec190831f213613ec0928127062e177c0b5858d28f20f1c6e093371a6a134c6c9533787124cda8f8d1ff1b66087416a83710e36157ca34866b23e217848f58321263a0c7437186b30396338c30b832b083a2f5c5e38bbd22aa2e828f8cc6b28ca47c2768c37105763b4437d8321063e13ec092812726720c5a94dc1db253542b62f090ad0a4d51fe10182c0a8d32f7c65c810f0a1a39f28f8cc6b0a1a51a458b4ed1857651fc2868f43070e3cc25c5c2a9053e2e2a676c6f923e11b5e5ef8b3119ce33b42e686d699c738a45ed8b2d19c6174c36b4c6b98d60e1c1c48ed0a8ff32e46578bbd162e2da4a3ec5d321d551ee2e78ce2a8f3024c042844ea8ef49d40b550ad80e242b2a3acf431cd2134c79e4c6b9e260e2c76e4299853231aaa39c4bb0a6551c612d80d723a951be9408ef2a49f493c381546d81ce0b02a35c3a9099551a61548f14a8cf33b45968bdb021e0aa472f5465865614345de5461854e2ba214cc29926514c5e14990a5053514f616d941f06b90a661b8853d0531461631b86db0b12507c87f8f291e5a1bec37c93172806461418e80fd025205ac2f0808b0521500e30b809302d603f4149909f06394c5e0ea9323204f179c2d2453da3fe087416a836306c21d1c31b86db0b121c6c2b993170a86150429e816702ca14ec37c8617204e01c4a018f290172075c14850278c6e1b6c813802b03ae403c944939326420a42813d185204e0c74094806d0bc202e414853178c6e1b6c2c4941f21fe515c7948f2d0df6157c3358617084a3fb214cc3710531403e1e085dba62e179c2d1453d8c6e1b6c2c486c3098214f47c486172646403c63294370bb616ea796c6370db6515c01f8f290b121b0c93a904b0746185c2658f2d063e409e99185bb201d3cb636d86371e524df40e08339201e04942dd83269e53515c03b840b1e510a6616a836306c21d1c31b86db0b12)) (q (ReplayFast.packedGroup 6 0x525aa5fc6f903b60c8a3e9c66f05762cc43e994bd86e652ee1c28f22a9730b3433785d325a251fc0d18300a9030ca417894808fa718845a78b7f01361f4aa3cc2cd0dba19bc99494b905fa51e448a8f1d03f63d6c16080710bd14b462e992d0a9734ca43379479122a52dea5a85df1eb552d693d8205032151e633782bb1e394d6630d8597209a210434f8cb9a0ee3ef49ac49158b9249ec65c49118ee20aa4a518a0e841f186c2c08911122a1c4c95f949d160a2c74324841909760584299882b105e439441888450f224ac433a820f042205fc0be83b1076a4a540858756874f52bc3378f471b3252cc2ef92bf0df206440ed86c3074e0c8c27e942482e751e40b954b3875a2cac1ff92b10322439459688830b0952c6224844b0c2a182c9c9829506160a5aa57c5c90b9e49ec59654ad8d3e1b9c1a08345165a0dc4103929aa95710d473d54a99eea10d470754a7a5220c041d6810909b92cc657f866f1661529657f866f26522cc6595883d160a150c58e81611661528e33792790e9952862ef85e90df201d49ce549f82c2211a26dc6cb0b4a0c042e4810909b55276210857308914c562a082ef262a4a442d283bf2296526e2a19424a0131ba48044fc38b56168c1228fc30895526634f82e6840716942d58203275206447cb549782f63be2a4ac16d1d551fbe36585a31e6a0eb496a409f813e0aec4218867287637642278de92096440a04fcdf70fde027c0b98baaa1df36648778f46a927342470990efa1de4e72a3fcd8b1e6a177c37c939d00ea01cc2f453979bfe3c547a380e128fd4b46310859710961fac3d68863046217dc33b524f8f5208ca877c6f90bbd1f4e96985f521dd10e672f82991bb10dee20b809b05521884084810d0602068c0dd81bd045e1e8c3d587a90f5a41dc40087dd10d6211c21d843902ea0eb42449397072650143e985c91fa60dea1ddc2ef289a4a442d283bb0746452c37c91d2a1df0edc96892b089b7493c26d478b8c4206b42e9904d0b2e1a7c8774181908e1e2c0c054919e3a0a64702548f8c36174c33a548d97764d14a178e80a9171b2c1db92b1225a1372a44c47b0ce920f632485d30c360edc23d92b1107a19d2a42cf39268a39baa41c771024a2972963d2c7275d4c962bc857f1ded1f5e154820b10ba1f343e58fbd0f5220443eb946309b205ec1c9501b8552082c310866f09760584a418389290a025404b94870462068c99283450f9a1f3c418905d20354c9616182cb06020424940932502fa3a0c74f878d023e15fc40887851d7a4e5c26e54878f461eb483b886b203714cc20985f52036113a992c315264a17847695485846605fc3c787aaa907058425d82a9041621743e687cb0f9e3ef43d4881120ba1f5ca31853307260254209817b08a20eb426e54818552082c1c787dd0fb21ea43e49463068605e472f53759d5e36cc73441bf837e515c0129374a8cb0584559545d82f213728d9c7b1106209c433b81cb23654cde0e58329063d4a1e10682a7258e0cfa925c5830dce51728f9c50d09b1397610388448ee31d243a38125250e39741b48a5b15aa2b645218a0d0e260b143658621041615c42a585490a8a2a045518ab10c92492c374850d083236943b84e5d8e921d1c52d8ad523e6290ca0e8a29042619a41c1854b0a924cdc72e43478e2620a44178871216a17ec1a352dd8d964b72204c40907814cde0ed9425004a4c5a943c125250e4cdc3a4874729054cde3a3933728ca0a74514948502c25202a42c747041a0b3437a874915aa192c1a187cd1f7a1ec43eb8271071e072c1948743063d519e25d923284bb181430a825ca50f1d243a3948328cd338e1098ce30c82084c2c491a1037e4a1a671c5890c7646846719456a9070e0c37a82cd0a961524a248e5ca8fb00f401c8254a8cf0494a33874714521d1c3a48ad50e8e4cdc153946528fa52062a28ab0a8fb05843a18ea8886710cc33c544da52251342d25467824a519aa34c025005205a2a33c54502d951963a38a5aa8c346848db91d3074651328ddc6e92375127624e83c4a8af46848db944d88160f02a18c4952843107422753878c96411299bca5b06e628a20b9d27502e5473636f91cca5a70edc67a4fe18c663f828f6c78b02fd3c4691e8fdc97b3026c3168232965f01cc03682b8839339bc702817b1dcd049609287490e962b72092c12503920dfc59743a1874210ba597cbd9053a3c443348b2f23aa4aec8ff808b05aa1bd42a5854502d644c407e8f25a47a0c82788cbd90e8e2b541538a2897bb07dc19c4bd9965e2f741c092bb17b250a48ff82470aee36cc8834bd9965e2f741c092bb042e1d1c94d8bd923fd397656a8ad915462a04a2c8ace97bb0dfc5ee4be1842e0b3c1af835a97bb2cbc95d821705aa47b41ae4bd99b6639747888bbb22963c940878bdd17c2173c5ec4f11a3e63c428f6c6f50a923e24791920103ea0ce48f652bb86be4622919c4190a65404e3249012a2eb173c33b4b2f8e8e45d491992bb053a2cbc1c0821d0cd251042bb82971b664e4c88352bb86fe45d479991751e330aec78c52b5870208741ac5233a2ea48128fec32b1e1d47ce521832b15b145d62a2917506a247cc334834b23fa0a7414b808b272615dc0b580f7220d47f68ba834b0aee47f42f093f9062a441a8fec34b1e4547ce8ba834b0e8e) (q (ReplayFast.packedGroup 6 0x1b2c30f81bd17ae31a419582c5021e192423d82e70cea20c43de41bd922a19bc1db883d1ede2eb42ef832b296a3cf20dac9150cde06d45d08cf3037a30d20dac9150cde06d40798bd719860cac0dec10f02c252349ba41b58d96210442590770f82527c5e38ce502e5066e33584270c2d05ce162920a821b19bc3a6863f054e1b2c59e8b4f06560b14087948505ce1ca43de87b70f8243943ff9077110e527c5b780f316fe0434385850d0a822da2086cb4f0c3e17242e786730b462e1c1d693a90df24fc42e0866316a903ce1db92b081cb16942d587d32295027e19594b71e71025e1b8869f288901fe3b894831222528c337874d0dba1c4c38a812500fe18f49dc810d012e0394310820b013e03cc2f08173007a068c0de824504620b043d1805d09463f0c22785a10826108493d93e7198e12ec0b0948682e74a441df817281e7027c10585890d963c54201832f1e6a102c2c88261059a0b7c94883011e024a04a5f8f9703aa3c240d9819725061e5204fc589059a0cd419b82ef05e250ec94885a5007e0efc7cb86f90322474c0288fd7262a3f1c04f8095089e108c2618ff881cb1dc4a41891100fe043404b866f0e9a18f436e93b929461c540928917122652bc0cd80f30bc23f0c1df817305ee06f412292710582039474041738b120b342d28301217a1be49ce40f3824a1dc4337874d0e2a520c36e8911294601fc31e93b9021a025c0cd94af0b120b3479a80f305ee49c472f949d1e4e2c7426981611e623aac2bc841102e61be42ed40f39e2a0cc4197859101e5066e48989170b120b3419a833705de0bc498a8fc72522169458e83bf21263e5c0b086f923a605cc04f8eab1c8a05ec4338e9e812f19bc3a686dd2772528c38a89150336083c0da8097048a07ec0e182c1005601c425184da812f17841668301250243bc08a94bf0662008407485df014a37147838e9729264e7404b86fb023e42b43c28f7b0a260c92107c9150cde525a0cdc9150cde1d3431e86dd2772528c1668715122e244c0cd83a7065e0cc40da85e1041e0c0412281fb03860b047e3802b00e2136e1e2844a841f2cac48a866f2502045418a94bf0042177c59680a51d8a19147098cf502ee0eb410741b5859a51fc79a83010bbe07fca2581908337244c48b866f06520cd419b94b31f8e52c4421844a821b1dc4337874d0dba01fc9dc863d29062444a5187150d96049415d8d8b036a1884105810d08063cd40cd840b83460bdc93882311cbe527479387a709a6208c79887030af215f437181731755066e488866f0ee2520ca5182bb024a1b2c03f81b5021a1d3436e863d27721884201819b1e2a0cc419782cd25220c041d6810925023a2c022901b081610849eb8ed3071252ea205c6cb16de0dcc32587af208a072c431832310221bec26f850d1939066e337874d0dba066c9dc4403841617242d281a305de08c478a87a70f461c044088fbd1e621fbc2be86a51da60e2419f410d836a19bc3b894831222528c15d874d0dba01fc31e82cd0e2a1b2c201947f1e6a397c086840b1e2a52e4180832f13b649c480d949d1985102ea1791e10816515479844038cde1dc4a41891129460aec09285d3297a2dfa0dac9110cde1dc4a4194a305760494a5e8ae881e70b7c7808301036a4a043ca8e8b0efe047c09180f30dd21434201448986e64a1c1c7869f249a1f6a242c1db063d10262e485cf24f62b42201d291075a136a0cdd48102170dcc515407f8ee2520c48894a3059a19bc3a686dd0e2a1b2c09294790e5601fc2c483bb08121414310820b160a042c4bd897f0806411432186450c92066c6278c1f04061be4a5f81bb23a609e408091c68807218c43088110f4a08c40d194a7289a12ec2c38c34833719143248c4f183e0644a5f83dd080627b4618410b84161884166866f0d96026c5ec93970f4e1e8c3d587ad065e0cc44118fbd100221ac822867b0bea1914244848508760eb401b83af2522068c17b84390216134c381869f0dc60d1419f815d06e20c7c0e581db0336279c8054b05841618842e485cf0b4a49ec0d18c4f04621e8c3d590771002527c81d8cc70a8631b2282c66f077616241668aff295e187c7cc85e1040606f41608071160a19dc4309055293e2c742c3900f0df20644a5f91d302021412582c2cd0c8a19245968b050df20644a5f83dd2706474a7ccd4af15fe1b2c79a8b311bee3e644318861104641543e4949f163a161ca2682f70b42397c793817909a652b43814f9995fe187c33b867b0c8a10d45968f270fa74ea40c844098cde1d3438a86dd0e560eec15d8f150812188410587d3166237dc04d8b4f06e6192c33b886110d61f243b1908d06852cc60569219015601b40108085022a2eaa3e9c5c90e0206a42d28f31004a00a42c382f70afa05c45d544098cde0aec6c4871315fe2ba430f8373041a192c2ff8b1d0b0e513417b8e5f035219dc430886b0f921d8c1a18175072506a62e487010b461024798407fa8f21b7438a866f0fa62454a4b8b31041601fc6238bd90f461eac83b8fbd10023e6481d8cc30a8631a203fc915059a19bc36592d1034a06a4a5c81a3006a178414c830121de045418a949325020cc401480e9297e0f1c2ef8f6f1d8a3a5c1da83b100fe01143ac80970ecd525e19a82f1296a177c79a8e8110860b04072ce1301ca) (ReplayFast.packedGroup 6 0x20c4194861d0e8615dc2b8873b0e7e152c2a48b6f05aa0c845a4821d23fe47ac03685e122620a5a5a4cae316922d44154901296df0ca413082a727a20aec3808b5598d63c82598c6450b9e4114588c1a916212cb62a2861d271e2254418832b06fe4aec5cc85770a962e8c4ed90129657085c30e86450b9e1b9c2d993d10cee072c14e8b2b0cd20e041494b2b966e2c761bf92ba960b18749c74af192fe01fc30e85490a8a2bc443e875d24712bc626f8a9693db18ec2d3497f80fe1b4430e8721111a41dc25d897f0e8615dc2b8852d0bea276c93f87011ebe279e1c48ef693b70e1c1c68ee892ff01fc368861d0e42224c41184df111a41dc2b0854b21ea4f924a9c033006e13724a7c5cf0dce1c1248bc6390b4d245683b900692230cac201489d911a41dc8e7486b842e506a433c1610f7e45dc3e7484b87f646b23d7c1cb0f5d1dc61c4817c80ff1dc403f8ada8ff7400c08c40118f4200423f7c2d72875087e10f821b00591f9e93a81688fa73cc42be8ed28fa30e2476947bf86e608341a147bd8c4e43943d485ff04660eb404a844a8f5b134c77b45ff8c4e16520b9c32b02e5128e1058bd9013621741c5817e80ff1dc403f84a30e962b5a26dcb311bed128e3b88adc8817026c702440986e608340de4403821e52121d3c64f10890e7604d820b02c2527c0c0882b02121ea49098300841f227417d41bd82c2527c3e88342824b1304361410d8c9e215204bc1610a6501fea41810d024a1dc4337874d00fe025c1d38a45037a1ef4a4181250ee219bc3a6807f012e0e9c522832b058a1c5436581a7253e0e720dec2c5065618f438a85c9122a49ec2c486db094606f42a0929f041e100a1d3c7712906102c3b8807f148906f62e494af0b4a18840d180e483531b2c80440e5841608c487c90f0813f516c822409780fe1dc4337874d024a06a404b80e506ce4ca448a809e836b178408d40e58ee2520c03f810d0352025c0728a6f0cde1d3438a863f0426069c0cd82c506561b2c08782e7290a1eec39487db071e0dc420487ad037903963b8866f0e9a520c03f810d0352025c31f832b036a136c61a810f02c252149ba872917764d14a4680e50486397a0dac7710cde1d34a41807f021a06a404b863f04260b14195861f074e17fc1b881b50db64ca43d6c7ad0486080a3d6cf351e2a4a6c8a341b5836a06a20dec32b0cde06f408792cf291a3d1a2ffc38f0fba1f6441887c925be19da1d3c9150db60e9a04bc1a9021a01fca418771024a2e8404b8af106ce176e04d9490812f025c5e3861f0f5a19bc3a687150c7e069c109819b175a192441e847b0cee2f5c43086db26521fec9f883ad0b56090c2b98f2e812f187c3d686cb293e05844158829105e20c441190b50cee17dc322834506862f6c161809689130dc4a2241a9821a01fca4187710cde1d3409281a908170caca0e8a2a83531b2c59e8ba106e60834325861f25a62f5c36d863726520d9c24481a90cee218c430882320aa1f24a4f833f178e1a7c205870283532e8438985c90b4a090c6c481a90bfe161c5e344898c9608341b98489071e17242e787dd0b462f6c3d893a90df209c40e585c485571be42e2410d80fe520c3b8866f0e9a049415482a7021a176c1558af1295e1ef61b39329013d0aae15385db0c7a1c5436581a704264a7c155832b058a0e763de839d1565083e25d82c50d9617242e7927b18da043c0b0841905ce083c29947bd8d96161c2a094250946043c17387c1110e137c38286e7196d128e36585cf196e043c7ce84de880717242e7927b198d0aae21882ad05560aa414e86cb129e254c2518bc7097605845d684190a6620a441788230f2242d420187ad0e0a1c0c1988387071a144c1a1817f0ece08443b9809c8f5b17242e7927b17b51e9682a87c90f2b14cc3abc5fd0685128e2c3854103362ef4a1284a31759176e3658b3d06560b1408782e70f6e1efc3e08fbd0f1e221c26f8b690a822dbc0b08341071605f226fc6cb18dd0f6e25c91b8868f1b2c925410d855201fca4187710cde1d34092810d06ce5292086c771290601fc337874d0e2a1b2c092863f034e043410981b50db60d1c2c3819b07b62e8467982c5021e0b9c3e0888709b61c2c28685411861136e2e485cf24f6313a1edc6cb0c3e0f6c26d832b058a043c17387bd0f8220c4443870b0a1a137c282c6492911137e2a08c6089b72eb42a09425177a128ea2c8bda881714342a08bbc87b7187c2e485cf0ce616942d1927b03460eb45ed8c6d21e24fc440087be868f1b2c1a38ba119e630d4162839d821e12ec0b082e719721eda1a3c66f0e9a1b6c0868213034e18fc14e87150d960e9c1a3832b058a043c17387b70f8241dc443949f0e161c1428686e7193a0f6c66343478c3e0a9c15682ab053a1b2c4a78953178e12ec0b08417293e20ac414882f10a620c44118791216a100c382870306620e1c1c6850d0a260d1c1a1817d00b21d6c16482cb0bee084426987e70f361d5c33a81cd073a11ec2d983d688071a7c373834117b60dc494d43db8cca06440ed83db1fb2185c1ee808f085d0e9e2e485cf0b4a49ec0d18bdb198e43c4192d49f041f41dc3db41b584261dc4337874d034e18fc03f94830e2a049448a81b50b0e066c1e381bd174233cc04f810f0e5252347348f47023601cca5041bd922a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a0c3918895111a22643d490770ec60b540c2836f1e66056ca33815706ae0dc45c3415b902e056c38d818500fe1b443a486330d061c8c5418b3d040e1c741b78f33111a41dc44a87a914563e2ca1885ef141e025414f8232830b056c34182d500fe1b4425d88170e921c8c449881112a622643b1888d20ee208c3dd8227042e0ebc541946702ae47fc1ae8a2b19de291456d88ef06e2043c1c8838f09ba136417482e7030e061415183f50d3e0b1c3b387050f2e164c0d843af842e0b5438d8633094219749f98fef0d660ebc1be91ff0566430c045816b27f603f42eb8320875f107432e86330942151c1f29083075e11d2341c15b102e01fc3a4868317c22e343688723111a41dc5ca90f515052e5611186150c1a18cc250854728624afc9c9932108ea1a441f285d907fd2e368ff807f0da21c8c44c8763111a41dc44a87a9102e1d2438e835906e2473c5c3ca2b046a283a59ec6330942197420e8fef0a8e0f94a188af9a72611d2341c07f0da21c8c44690770ca3055c8e744038d5a162492a43b3842e1c6c9f98a82875f028405180b6846b18ac328415f967a0cac5c6415b902e1d2403f86d10e3a08d40ad8c51186a2e8467984bb0e46224c40887bb1046043c17482e7290a13740d1869f06de0eb438286350b92164c2d38c4682b708d403f88170e921b4438e86290e42224c3dd882302b633246728bc7021e0ba4173948503461a9434f836f22e61c1431a83ad076e17242d38cc282b701fc40b8749046a1c740ad8c17172a0cac1b5840282b701fc36888170e9218a4390888d20ee211c0ab88990ec622543d482350e3a0b540ad821706de0d5c1b88f9682b7223483b884702ae47fc16a8893102212ec4a988990ec61eec1ae8a2b06e23dbc0ad815f07660ebc6778a4511de0e441c7810f030e061415192e705cd08d640b874914de205c3a48235156519f6104829f17b108d603f86290da2205c3a487230e3a08d47b783b71e7e2e1c60886830cfa2be41b68589013636b47028f99810e02aa7b7c88d20ee211c25d8893102222543ff8f6e970f0eb41db91a1182108d603f86d1102e1d24391888d20ee211c0ab8629112a1ea43ff90e5059a2e1c8ff8f9906e20d7410386071f86026c11a8bd923f6068c14f83ad076e4a445bf4fc3902e1d245074f998da21c8c4469077108e22643b188950f523e5e507815723fe18a43288a2a9edf51748fd4f3f875a0edc608862f237d19461048650970f18d410b8be106be39440df81570346211c5c34f3d8b920a74348449d889e12742284ec587fa4f2274bc21706dd331e2c3945699730b443614c9d8bf61a8c19f4c9b853a09621acc35d06b20b3c1b74c6f8fa23c52636c6390899313e6278ee898d705e46f44c6982ca14e497c4c4f86963b9a5ebcf2306963c725c3c59919852dbe2e483ad0b4525fe12a825b034618ec2cc8bd6902f01fc38e88170e991dd6064848d0eea201a40bc07f102e25fc5b78ad30da215145568b870e45307e446872296df2b4c3a185710a923d7c2868a9e8e4f18a432b872693cf195c422497f80fe1b4430e8721111a279c2a58545155e41dc4bf484ba48604ec42549e780fe1b4440b861d0e42224c4118b6f0aee15c42a48545170e2a5c28689e709bd2dbe03f86d10c3a1c8444690770e8615c42a4854516de2a5c2868f5e97df1c0c26692b097b7082c154885d211a518a5d6cfbd20ee12ec0b08794975305d426c4b87911a41dc44986d10e1a12ec8e790f50a5a0cf49f185f9282d2dbe87a8f5f0a1a4f8a5b1c04f00a2171a3cfc1cd0f3e1e12578c64522e9205e40b8ad3102e295c40b807f15e2151438e8b6f06de3ccc1bf82d516c52dbe16791db111a41dc1bf8b632292055c8e78aac96c72d8c19486f50642152c9408aad0576476c4469077112a1ea43868b6f070e28245128a7d0c56082420c9467046642bc0bc8d3096df476c44c8763111a41dc44a87a91412289453e862b04121944a334b63a3b622643b1888d20ee224c41188950f52137c5568a09153e28943158553053e082453e8395046605dca334b558656137a5a8ca09053e2892578c81700fe0dfc2a28af096930f2c2db4af1a576085c368872311262234411907715e20cac16a854b06ba055c5a44af189be2bc25a4cbc528ce2ea2578c549153d205e03f881715e12cc61db84dc8fa31f447914b2d82ae14ca595c61d24712bc62a28aaf0c3a1b44390888d20ee152c4bfd0f514fd205e03f861d12fe2bc4194832b165a205c5c3854510621c5c5c882cd0dea2cac5a1943d27a230042e485890c721b7c8e985a30e8615248028f3e96571bd41c1854b0a922fbc5fb944928b2300a40bc61d170e2cb42a28816928306740ee48179062214c194832b12821d0c2bb85710e76152c2a48b6f05aa0c8418f811d03962c1440b944915c60aec5b182a90a1a2d5240bc6d11636326c8c184b90dd2143440b4b058c8a173c37385b29283250444a8b04928315144188853042e190438b8b2b06fe4aec4a0893f17861cfc16a858b263a185c1ae80fd0a7a4142596c5450c3a2cb4194832b16a248e44498823112a20c45c882cd0dea1d0c2bb85710a96152418f8b6f16922cc40ed8c0296a315145a84b87912a4e3a5a8c61d0e2e1b445f38b910dea1c84a308895180243940794b2d8c3a2cb49c788950a8a) (ReplayFast.packedGroup 6 0xa9c7e943a78d96174c30d89530e160ca417e83a705fd254e441887d21ca203c2cb84d90346042418140e584160aa4310927b032217249d485ab0346039496b8b9b0f4e0b34411909b035230b248ac8311071027e32285cf0dce027a26ec5830c8a27aa0c2c2a709b903ce28886cb01e6174c0c290e50d3a220c381484188f614347aa482581e6174c41e90e518c6220c0d4855319310ebe25d861f0e261b2c51c8a99058a0caca0e8a1f04260e0c2a9900714ee20ac414864910620ebc8588ab6902f0caca0e47599dde0af2393c6790cf6191432585c9180649ec5a14599904a401a26ec64b0cf1126e01f803d0b550e9e08481a309b244b42cb426f9e8a51320c3c3812881061636583b7225e03ca0afcbff1812301407989151081056e365881110461c2c38385c90d3a27142d141599776453a03fc07f102e1d2456d407f82b6205c3a4807f02b21284319842108920eb436891db112620441ed8b8c82b3205c3a4815914dd057625c91f282b3061c0c2833b00fe1c740ae836d0c52205c0ad874923b605644498811112a1c340af850d23263d642bc857d1eae3b9c21a838d2921061e0c2833b00fe1c740ae836d0c52205c0ad874923b605644498823112a1c3426f815f8676161c2a185411b5250941d3415d82be061c0ae8159102e0acc32f807f0e92476c4498823112a43940ad86d10a861504137832b0e322ef485f8ce309b9057e0ac881700fe06140ad874923b62254872871902bd061e0ab807f0c520614368916d00fe1b4440b8749030a476c44a90e5112620440ae86a50f2e055c19581590426197c159862902b6225c3c7882306761c6438e818719c61504657826f8a1a06a42e493fb0af24c9411ac38d1e61061e1b5897f1e3a02541c6817e82bb056440b865f056643b431a807f0c5206140ad874923b6098444c87631126208c3dd88950ffe439438c86d102be0e440ae815709be084c88687190a823f54209817302ee2ef421d8ce3076e32ba0afc2b3042618d432f833b0e3a0dc4861947101ae0dac12c8ce3034616620aec635044e22643b1888d1f7a224c4118811112a201433786d1071e0e441a1916d01a217dc2fe86a50d3e254c3838705030e144c28a81ef08ee126c3da8049008611744c9415980fe205c3a4818523b622643b1888d1f7a22543d4815f169e0dcc3df8159046a2bfa0acc18500fe205c3a4815f169e0dcc8ed888d1f7a083419f82c90d3e1a943df815d02b225ec679897d12f20cbc198832b11321d8c4498823102222543d890e50676056c3688227198e311c311826f0e02175426c84d702ea0ec43ac415f902e1d240c2807f23b622543d4888d1f7a225c3c7815f13b20cec38e836d112620440ad86d10a86150439384b90a1a13647ac857d02ea3b9a0afc81700fe25ec3a4818523b622347de889310222254872833b02b61b4438e85430a821c9c25c879702be0dcc4f2415f82be331c5bf49e586760e147a6836b198e2b224bdc8170e9225ec53749d98f7e128c574497b80fe205c3a4818523b6224c41184df111a3ef40ad86d10a861504393cb6918c20dcc64e8726874f2c5c6308cb7041610541d347d3897246ea0dfc21323aa4c5c9328ba0830b205c3a48a5d102e06fc32f815b0e3208745e38185094218cc210949d1fc2113c2c6858921464ed49fc869089bb32bc89d8cb6830b06fc8ff84dd00fe1b4440b8749178e061444a90e5037e087432f815b0e3a059c799837d06de1f4c6088427262e013c0eb81db03aa414c035803f007a0194033897b13ca4a4489d89d898231c6430b8c110ae214346e047d382b6205c3a4807f0da21a1c31785410fa614343808caf21a630c226ec07f0da2205c3a48bc7030a224c41184dd02b5304638c85410c2e30c458b90a30136513c6844bd7a62e075c8294bc7902e056c0df821d0cbe0acc88690ed0e320df48ff829302ce05940eb903f20a6509a5d0c19d04b12e5631983b38842113a0dfc8170e9229740ad88170e9201fc36881bf0766128431984210a82527422783ad012a1c8c449881107b62c5c44e8b688fa71f4c1c4838d17ad1f4e3e98387189e15f47ac834b1ebd0ece03f86d1102e1d240df8185112a1ea45078a6f0cfa28aa0dfc15b102e1d2403f86d10c6a06fc25084210a8211241d683b3172a0cac5de872309721434449881109ad2e2e5c58eae972b01fc40b874902b61b4439188931046137626f8b8c8767056c0df8421102e128431a844f0142028c05b835f02b6205c31a84a1084211242a0854322de1d247ab8e2f1b563d4c22c83b2837f205c31a874900fe06fc675807f102e1d2431a81bf23b6224c41187bb10221b44522810f05d20b9c0d186a50d3e137438283ad0b2617242d38ac8971b150455241bf842e1b445f0835f1ca206fc0d18723112a43942ccc6d114de2b243148598970f224c41184de913b18ac8c1829f04121d9e9278894830b460c7c88afe82b7056c0c288168eb31d641c982a50ecd004600881cc82b701fc44e815a967b1c8c446907702c2473a44ec1610da2227439148ef8b06193c20c8844820f049c26281068f2f434c1db92d48d07176493d43af8b064762163c50d03522dbc26b41b186e62eb20c3c8990ec6224c411838f1e7a1c120c2c7491565056e40b87491566205c3a48a5d00fe205c3a486d10e3a)) (q (ReplayFast.packedGroup 6 0x55c6d9818f0a5e20ac418873d0656043c3d5d3751ce2393484f87598716397a39ec3830dea1c5c5768bb9213646145e592e91791057e0a8850d02be0ebe15d83af0656043c2048f1509db4d1472f440985520a9c57243af8e222ce45768bb9054e192c10486210aa636245d28419202a43d20ddc07f01e61d54997886b12222e4a0adc3632851054625d87550c7a1c5c365815b02a219a41c1815f06ce47fc10e81570a5e20a440884d9021e2bb404f8bcb0b16076ca01415f9e6629420a8c6f502b61d5415d81bb0e520d9c16a837f02a20ca4195832116720a9c7988d8b057a13b47d5415182a20dec90f815902be39a21bdcf5f07163cc20a8c151247a05647e48ef6837727641958b39054e3c720afc10f1471056e204875481e701fc072815f01e6056c556418186523bca0adc0f30a221d5436e863d0302062437a82cd03760dec1c18567107220dc41f87a910a61d8c0ad86210552082c118839503460ca4a37830082b7208c36583af063e0ca44a7815b296a2c6a1d7c1cb03b62c1458d437b8a2206240dd86cb14020dec1b98a1c83770b3437a87550dba1c5c0d38365258a06ec25b83a715510dee10582a907261f743ed87d90f5220443e4946310ba0cfc0bc86a509b1060607985110eaa18f436581890dea0b340c0837b0706061c57a8567013e20dc6018823288a426c3748bf686f71d54288818103120aec39e86f50dba2bd4481890115c60d841bf82a72396063c97d4181859a1bd436e8717034e0d940c081bb258a300425b83a681e714441bd83af0a221d5431e80f314ad1d067dc90f4875f14441bd83ae8ce70dcc1538bad20f913761ca86730e150ebe25d85110eaa1b7431e86cb03121bd416680f3075e27dc154809f09ba0ca439e82bb07060c7c0ed8a548e7b0aa42edc18f1da5137636583950fb6208c0ad870b0ba6294a1d7c2cd0dea1b7438b81a706ca06ec1d38a5281e70b3437a86dd06c20dfc0798329266903ce36e836101e5061e1b0818682bf01fc072815f154e2ae425d87550dba0ebc19481610dea0b342ed84dd07063bcc18f852f2502072c0ed882b06021ea442981a3160a25ec59044dd82c212ec19d84dc8bb749e43aa43af89761d5436e863d0d961bd41668161075e0e0c297882b105220bc3d48823216a137c4a792790bb61884154820b04620d140d1869f0e0a51142e98c651995176e590909b16250ebe0b082cd0dea0cec3aa8717075e137615d84dd0552525226ec86715c90ebe0b086dd034e0d940dd83af0ba64d640d182fd05ea0c0a1d7c86716e106ee8e682f52271057e03f815e83031b7438b81a723122f8439e874127ea51da079c37f240a4aec98c815701e649520afc75513d62942079c15b1052473a072c07f0eaa03940af8511037606040798189075e062428886cb090e15b441b87bb02e628da0c0c511178a0cac0878189030103ce288818901e60ebe1d78b9881e7062428886cb090e03cc30f856d107220dc41887bb1046061426e832b021e1666a4c870689bb1c5c5c88bc1166e0dfc16a9329043a45241b19184837706ec2888189075e28fa26dd41d142906ee28881bb031228bc1d7c32b021e06060a8934502b239f20a8cf4302a23b7a0afc7550d96057c55384bb03022e6c0b0832582e61edc83b852e83031b2c0c08bcd064a05ca0c0c33b03020d9c994895d0552176a0c0c6cb0c7e0584a4f8bdf10521eec411817317921b6c1d7850d03522dbc880415f8eaa057c5e68c3b197e3024195810f290a0d8c591809b0302055c8ff8b7305760a7c26d415f8eaa057c5cd8be90656043ca42836315fa0aa40da9345213e397a0dacf15036a39a20afc75502be2efc087840916320aa404d84db036a10e20afc755081213740af83672651137625d86f50eaa1c5c16a837f09ba14342cc82a90136524426d87290532427c2f08d0906421c9e8028ffe8b331c5c5768b130656043c2a9948b09562c0c58f847b0b123d0417a8e7a89bb0b543aa871714060aa404d949109b61ca414c8d090eb2383a204ca5107770b541bf839d86c64642072c07f0eaa49e44f580e5073a295c5348aad141205840c4809b23da527a1cecc3b197e2c8c604820382c2527c415882f0f521e4485a84a281cb01fc3aa80e5073a29941ce82030a22121c1dd82a9041606245ec856d0ec21eaa1ddc75524f228021cec2030a220dee0b08189065f3ee48e741bb8a2206ea101c5110eaa27ac93c820317ce2bd430f84870552062439389150ad9080e3aa89eb0a22291c0ddc4870b31039616686f524f21b7438b832f06f6162431b932909360eec50182a9041603944da8c3301362f6426d87ab0576080c13c88010cd20e0c0dd8617207640142148c6281cb1bd438b837b23a612dc166839d02c2219c5a5838301ca0c7c8e78c39039620ac4298b04873b0b341ce437b92ba0dec619882519750dee533820b0c421c4c20b84dd06f60b346658409073a52d45b8495d95fa2c6458f837b82c22f7a197c2cd13d649e436e871717d225745ff8af702be026c15486372652136c1dd82990576080c6ff82f7065e0dec21c49eb86c24ca493c86dd06c20b3c396860719c1279614f941493b33d640ac8f388f170cac3c5497f97822cdc2e9897e93270e048a2497f8c36254a4bec6610b8125ee310942a92f318fc0d391d092a7) (ReplayFast.packedGroup 6 0x29c1c582b71e392ef60bc81751c0a3b9c06f8fc8976f03cc7378bb71d66513c0c781c8976f05e40ba8e0524323b9a5b7c389031e3b9a0d8cf4d07061b2c0c78ee7215606c452847dd8fba21f23dcc47720591696162871306561ba428684b90d96137c43e87b910de43c42c085831b4a068c6688cd70ea61ca42ec85a48fbb1c4c3e487dc96ab208ca2245db913e40ba10fd0a3043e14fa079c5db01e62be654c84b90a1a137451c4903977a2942079c9030c7a176c36e8b6f232e03cc3a98a990a1a12e40798b370dca0af4528816f154e2be41c28f5e95f3108438a865f12f2280c21087351142227c40c87c909ca21741e5815727ba257624b8af90b3119462868a988bb72dbc32884c108421c6437d80f30d96240c31e854d0a7e176c5db895d06e22cdc58f815b1472280c0b3816517222d5455a878b1571257607987530df61944260890312ba2e44210853f02ca059c5b786e50e6a229c3b188a10f76228c3d48bb70a9a18f42ed87190d962d5451c832b021e0e3c174829d0346287c55a9049285a280a5c8c5890db63eaa5aac2d506fa027486b903e92bb1944260842112062dbc3728735113e1f245db853f02ae03cc5aa81a712ba2e443a94bbd96d228e24aec15712ba29425aacb5514a12ede32884c10842240c29f81570c7a2dbc07992790dba1cb41b08b37175b29443728735113e1f2442e8a029747191c30e84a897430cac1c84b9982ce059486b88cf207d2cf6373864f16792d565b48b5497231c6432f8fe2966f2c5c52847598eb23932328cb6f17322cdc16a89030e2a1bec328837106ee056c86b8a391406287c08791ff043a36cca0f8f2d038e2ad40d68e548ca32e643728b3712062a9c51c832b0ca20d8c5c88a1f1112280a5c8ca39021e2e42328c2d51e66287c32a8889205e280c44f821720aa19441ad4b8d86562e325ccc6e5166e240c31e86dd06c22e641b88aa70dba0d8479982d50df6287c46788d10caa470c8178157113e41548e74b9985aa1bec95d90d706ae514424d91ca97230df48ff8db31ce12e36a16829f24192dfe32c93f496e319bc3a94b6f81e62afa5b4c3750dca1c3c19582c50be64b743e588a125c10d1e8338347113d2d5642e8aec8be717ec2f94b43a75e2c9a59ec5cd0b65202e2e68585101621e259bc0f3157e294458b8aa7097605843d2889f23ed057e0af8bd0963f0ddc50f4877a82621da58bc375157d2c0e32a8377243640ba04ec65f20fd01f603e80c301392bfe32f942695c707d415c497f8b061064086490381e61d3a0ddc7170cd241fa079c1bb01e6240c4bf87550a9e0af45718a990a1a29441dd840915eb0aec7984ae38842153c31e86f5070615442ed897b05aa47fc79990d702ce1ca4634497b8aa2161c4da8ae28d4f059c0b2903e83770cec079897b12fe153c54c84b90a1a1ba42c381bb0d4d2bae9fa87e68d4f28e440b8a1e837725ec389833b01e61084481897f0eaa153c15e87170d9619a44bc855106ce06ec6d282c50d4e05ca574c2bb1e412b8e5fc8bf128b2301a4ecc2a724fd25ee4bd89030eaa18f436e872d06c229424dac551284925ee481875524f225fc4bd82bb0e86102439e8f2292f70b3437a80f324f2153c4bf83830aa251244bd8b1316065164590497b8d962a644bd8ab692ff240c55c40f392061cbc079497b8a1a027a4aec7bf22822ce2481c745104b2af43658903104a1c8c44988230f81245674b835c92071b2c41287231126219e37a8743153220e625c86e90ad920962a78813107220944498823057a063c54c8a510a1a137c77b838906fe3d7a41fc3510c2d20e65538825111a41dc27090f509d920963658722902b24445df41b1983e2a9c0d88a1e90271b2c59e8aa690034b2439147dd993a21ba3edc5d90d211f665898b5515d91f0651c8b5515311ede15e93af1e9614345dc47ab97f22d545c9473d86e6287a339c50d1e9515b641188190a1a15b210fc4c70992087c30b45db80d600fc01c806526f6488a2b6c56d09bd16663198497284115b619492a909cd13b653b855315310ebe1e583cf03223352197d1830e4218a457e4325892e10742264181823a0602118cc0b21f630120dac4bb20aa1d744238533233230f2079c6cb00fe1d54072863d01e6054428881b5065e08c45e2832b021e0ebc26e423183121444365832515d61884154809f178608c493d85c90ace20e441b8831104619ec0d4847f176e154c5d1423195d60aa43108189166e192c104856710721ea4418823112fe41140d186db234d0cbe28884bb065e28fc26ec6cb0656043c26c881510261f044428598865f14440c4832509ba0cbc0ab816123fe28b226ec32503120aec50882a70bb506d60da8aad146e0c9628886cb0656043c19283af8d3a1a947ce8706836b1d540da8a3f02be0eec52b41b58a2206243a084bb0eaa069c38b8325036a4a7c51841b589760c940c48755077606d2192c1890a221b2c195810f09b2205440888130ec620dc44284dd0ad906d650886731459054603f8aa701e601fc3aa8151179a0cac087815f18120eec0da838123fe055c6d9818f0f5506d65918b7305760a7c27681b482a303cc03f815102be28e20ddcba517725094a2c8bca82bf058425d86cb0649054625d80f301ca01fc3aa81510a1a06ec1d7838302be0d9c10e82d523fe))) (q (q (ReplayFast.packedGroup 6 0x1b741668ef3041e435c29b873f1ffe1cac033821e856f0cac372888884df126c137420f8e8a05cc57441bd82a2154416686f50e3219a41c194490eaa435c0de820f0c5e474c36f849b0a7214dc10f420f8d960adc89588951126214c40c8823075e0ca426f820f19410ebe190831f023a072c3e98c5d19422cf464f42b7994a319c66a8ccf097214341d7864f103506f607986cb187a30b48c184b90dd215b4449417385520ada0afca0302a2057c16a80f320ea02ac0b981b1057a026c3288e0282e703cc0a8815f02e606f479984c10df62e44201840b163e1022205cc3f19a21d7c5e8440982a2057c0b980f309821bec5c881bd1e66102c204440385aa204c2c7861108060d6a205c0f302be054416a9075015605cc0de8f3316de1b742058902881305440798b770ce633445c68bd0837b48141bf8165289e063c2cf8119039105ce0b9815f1e6603cc3658afd164a2b94895888d1f0a06f459386e50c5906f636580f315fa2c9489588931046057c0a8837f0dea153c58988390fb105ce0af80f30e9e4814a27840b14cd057e3db8af701e605cc0af81bd057a2fe42868af717d2026c70180ad0156513c90c806d00423ac4772811502ea39b20dec72f166e03cc0a8840917261b941958889168a1bec2608be90e1e1c640de875f180a162436d86830d86301c161858320ce4b7445044098df613045f487191026474c2c684091809204e38c84c10df60c1a3dbc15f16d228e40af8bb702e51ade01e803b060513b6329841524bd0c1e36e927282e7080c0afc15f02e613b43a2815101e606c42a78551057a12ac55c8a7710822a620b9c15f060e303459381730d6e2f42339c71909821bec33941738d964ebc3e587bb02e519ce61f86dd059a474c3618cd10b1a10261db83c71b3d0c1e079867314ce1edc2048af7168a0a7c18382bd17f2143478d874505750c1e57b8b45053e054438c84c10e8a0aec6048d7f0c961f049698b93180a0cac36d83071e1d10260a8881308120af4589850d0e8a0aec40a8b2288132b94260874505762c8c40b840915da35fc3e0481390260af4433829f0e8a0aec3288f1a90cf0af45b2850d0e8a0aec5b9881588123c6a409c15109821d1415d8813053e35fc3e089e51471204e15d8b73081235fc3e08b3906564b1a3e0c6dd25891ede3a292770e8a3c62339c15101e60e0c2a787450aa212ac0d882bd1e963d242868ca308f631720afc15f0ce61cf639e8a508ce71d3c3a186728f57153c0a8467382a2153c15e86511e95057e0d886cb02be2af48958893104619cc27681510a9e1f02339c1b509db2c5c60641b582a2153c433415f83620544365815f2256224c44688231f7a06d4276867307062d0c606467382a21d3c2a787ab0f6e1f62276cbd117262bb41c1854f0f6d06d636581b102a2057c895888d1f7a224c41181b509be13b4382869f1e9a0e0c60692c1164d13b638c85c924f63d341c18ca719ae130437d91d319b1083e2c28c9e836b054419481b507061d3a0dac2cd0e9e1bd418f8ef30a9e0504107415f99b60e0c2a782bd0ce632920a8c15f09da085c0da836302a21b9407982d528523ccc1ad837102ae299c40980f302a21b940da815f09da0d8c533927928520dc4799863f0e1e1b2c5b58bbf0caa0cac81788a31142208c38285c9102a4ca465d481589be32643d28585082a32f48f18c628c5b0ddc90744ed89da205407981b11472280c087809b0c5920560a8815f09da47fc3728a031472205450f49038dca2bf45cd8b4b102b0cac4444813943e211c32a905d114a40ba316cdb3289e3762276c1b502a21cbc0af83610d6d06d61018151957e05440af81b5042e06c436582d506fe0d740ab8aa7108e417444b872315790cbe44b912a836b06d40d8836f02be0d7c167832f154d0f262868e0e865f1b2c197919b16490cbe07986cb0792055c423882f20ba1e4444b832f013642ac0bf43c9a292401c415905d0f52225c197867d16e906d631684ed036a2f4419580f3079118b60da86dd16de13b60a881b58362057c409874f102a105c38880f30d963ccc902886b02ae211c0da8da91056417443e8897065e2f3c5ba8b25065618b426f90af09d9205640a88138362204c0af82cf06e20d5c0ab92bb01e61b2c553884720ba225c1978abc90271d3c0af837f1e99057e0af8a508f4b1ffc87285810c4a397488e45dba09e401a0dec72f0ea5057e0af86e506ea2da44098bbd0bb606f45df45db9206057c4098bbd06ea1b941b28bc1163206f625d8161037a1e942fb85da97830dd410581bd154d240e0af8813176e240a5decb6906ea1b940798b9b186612ec5de836515fa0584105885d25d61f3c2fa9418977b03cc5b48b9b176f1b743978b6f8ea618c4396481382be080e397874e836303cc533415f81e606c44098c3f198230345b7820302bd279619589e484070d941018b2696df330435b815e879330fc9948f3919a22eec1db83c91ea11ade3a986310d6d204e0a881b08463417480341518e8a05420d8c0f30d9606c41188c3f1982303466d8723111a41dca4f423184620daa15bc29f16e508c637a871701e61b2c1b69461056e302c5ff8be90462301431483b71edd0ade4098abc83631d3c0d886f501e636ac38b87550cb62dbc79c82f51cde2edc31a8bbd1d66063c9fa8ee70392) (ReplayFast.packedGroup 6 0x456a58fc03527152c665b38b85079e2d4a4bec6f112f92c5e23b844e9627173c2e68bd495fb204441182c695db2bb487d4af98c6e126a57bc5d90b4d2bb62e68aec95eb186c2e9890325b22bd255fc6450b9e2afa57ac64908fe19d2576d15121b12ba61d685c922ad2b9656785cf15a92afe97b90d89573083419f4ab78c3e404a55ac64908fe523a54cc2b327f529de32e8474943f121c30f867894071c642c586651fc51f6e32c87da93cf1a4422485c925dd279632e91c6938704cc66644818902116a4bdc5810c4a25b63898655041a2112488c7130416188442249038d924bca443c487172d1fa638a87e890f319ac8ea48678a1e15923bed0b5114e1f3c82e84bd205e17d429941118efa0442432c21306cd21062e7888090730cec1b348258ca640ba40dc2130529205637b86650b85204e323865314f90ef631c9051005a0ef422442c78d960b1a15cc217057109be31786df04dd12a6a0684a88b4710742d147e98cd625e23eec161154d1f6632c86f70bb217023ebd02521f51f4e3dd82e48f8319640af415d8d9605723dbc61d0e411eae2c091af21f51e9e01f803908a11e9601381688f2f082c91d90b3067d1e4e365913a8f1b173c2d8473d8dca422a37fc865096240f2339c647207919469fa81708bf73e8499342c789720b1a2fcc085275516de094831c8b4b10543d245a38cba125c4ae83ff089115b637d87fa8a2b196437c815e89db0de432a820d24b51376260922089474fd40b442e18ba6186c37286cb1146228425190e51046165c17087048947174c2c086e50e1e1b2c45188a121ca208c5f7887088172e2423a44098cae105442a43458832279a0b9c4bb021e1b2c162816102e614cc2fe85f91f820d12201d0bb11410f2631785a2877718d412c43a78c564972196d28106390c1e3658515065a1c1a142cf851f7a4b820ebc1d7262d07062e68878821b160c08641b58c9a16da0d8c897236105ce16286cb105220bc82e88110f7642d426c82e7068a1bfc2fd879282bf1ba428684b91032208c2729179035105460e08f29204d03ce0798a990806143425c84dc81e70544142817302be0d8c0d884c10df62e4448881b5050a05cc0af8363042e03cc31f82d506b639440d18f3303621b2c5cd8bd116722f24372862d1d3a480a101c20317350a163a781b582be05cc1dd882482e729440da8173057a057c142863f060e2da42d28ca6860f057c0d3863f074e06c40a88bd117721b941ba84b90a1a0c1c59c8655205e228c45090e51022208c26f81a90b921b2c26b8797075a44cc5e443078e32084c0cd8ba52236228440c84e507960f3c0c88bca850b1d3c0dac173060e100c0da83c90d960a12201c1b114710f260af81a70c7e054438c86cb042619a40cd89790e8a10ac4da8a99156e2ae48af8a76860f05cc0d8815f02a21b2c18381b508060b14204840b27222d941e48b7488171b2c3e590b51046226426f912b1949102607986cb185a2d2c25c86e909be0dcc3ee4403836203cc3658b9b179e2ee41e4cb8722550c1e3aa836b079105ce52887ab166e1eac1d386fb02a213040d8815f0d960c1c0d3817308060cac5b48b77021e1fa2201c4c10e322ce45e8820d0caa1b94817889f0f920cfc161854d0d862e9436d84ed0c4a2f220b9c1730ea6057c0a881a70e32084c32f82b321da25e4886842b085a0ebc39486c2875f0b5c933417382a2057c0d88753034e18fc38c82130336197c1598979221a095c12d8173060a34ba0b9c1a70c7e1c6436d81b90d860b640b943a7836203cc61f8b6917350a1608787e9143d06d60d8832b147106c60af92790e9e0b340af81510e3203cc37a94610f5606c436e8365075e12dc1428745036a0af455a83b70ca23d3a0dacc2d186e30ec28683a68363057c58e80f3036205440c7871902be1bd4a3086cb0b0e06d41e38723199e42ac1db8eea836b06d444943c98c6a0e0c10982b321861544932825a875f069c3e041738c2a10ac21693690059057e0af817315f1080e5e6847b1749057e0a8815f02e60dbc101836686f702aca2780890a7d080e37d84c105aa1ca491090a306962e620dec6f30d8505ce0af817306c2280c101817302be0d8418382bd031e03cc1d783710362026c0de850d1dee383c14c837a837b1b2c6528ca7113a06f45b243af857a2a642868f5f06fe1d3a183c1510a9e1d3a107d38d0f4505ce0b9872f166e083c528830702ae280c372885d0f9642d441188a71532419c81781a9156e19542e4927b143d0c1e50182bd153203cc2868a6702a2428c3978b3702be0db438c872b0ea6026c7af8e0f070a02ac32f8086841f05cc3978b3702be0db40a888132146055c5d6417382e6055c0af836d02a203cc1078b370e7a06d42a787450f1a1e9c3e583af060e280a1d7c97b18110c1e2518a66841f05cc55f8a0302be0db43a281510a9e0af4079944f02ae083c5f48bf901360f22107ca990a1a12e436587d7157105ce0af836d02a203cc0b983710dba0b3438c8b370e7a1bd433490d70e56428c3e08537043e01ac034803f007200ec032806712da126c87e89c282e72afc501815f06da29440a887190dea428c18384b70a9e0af40af86cb153214340b984df10fa221c3e4880f0ec621745d4839082e70ca410783830e8a05cc57a420f8e321bd485183070992)) (q (ReplayFast.packedGroup 6 0x3cc38784890dba1ab4558883b1502169453690350a8219645518acf0a1a12e49e5418191461ea4024843b18c6101407986e509121b742c08a0d06ee0a7c31382091f26104c33e823314da025431990808023012400886dd14b5058e3eb90a88093012421d84890c461b9436282c906e24712024c181009210ec631840501e6058c2a08a9c859342a464c88a083030124202843b0dca1c7c24486230d8a43ec8e2889306e232645554049880a10ec372871f0912188c3628049030247141bb8a1c830310ec24486230301012621d84890c4601240c0c6e50d8a1ac439191c511260dc45aa40498876318c20280f30dca1b140c085410091060620281638876122431186e50d8a1c8c8e2889306e20602024cb031435004621d86e50912302421d86e5080a1b7463488190e5e0cec6478385002206441e5916524f6172441186c50d621c1419494bf0a022a8a008c72f0676323c1c28c9d0876101436e8c6301e631a441186e50912173481181c10b0a078c32685b1035201241ba8735113e41541308c9f1546151c4728ab1150212ec1a38419079a14cc16582c902c6004264fc6dd0a822a8a64ec6dd159d323e21d8c69191e1b745678c999046408c21d84890d621aa40e093370b09323e21d86e50dba0dd4647902f113e1f24357840518d2208c2448c99030232742f886250686327c9758ab0993f055c7d88a6c993b1b74244843b0dca318c20280f306ea40bc451858114522a8c4b68c9d0a822ac264ec4190a8e2a0264cc43b0dca1b143589444991f1b7421d840518d21b9435886a90c9a19540c08aa31452426c5674c6986ea22848fb41818876143425c8180880b10ec3728489191630246458c690809302687d888d1f0a3022202c43b0912188c37286c50d6243ec8bd8893111a193432a88231f0a29542028b4099171b745494c698dba2a4c21d86e5091243ec4468f8521521cc432a8c6899131b9439e922d12052d9e93d8b6698d32a3444d8a1898cb42a43168acf113628a2631c5610e5e301a62fc6e518130dd439a443b8876318c6044c5186ee477261fc375190530ee8128736986f188c91c4c0b82da49bc10b825a979b17f45e6443b98ca10ec61f8c3715222aec6058547154110ee21d8aae967b026c704443b991229645488c630dba1d3c61d8c5f086230dc2448c6521f622548728b3d034631a431183b7111a3e143ff8a0b013610ec2fa8c5098bf29ac61b84890fae30ec31986ad0842027461b8c651576317c1bb8a2698d3085c6344c8998c62b6c61b848906ea43ec4468f851f7a320e39b87350bee491a62fc5430a8242148388c5e98cb2b6c631cc6318ca2aea634c63517c20d7c7284c65952230dc6328aaf0312153c8c68aa098cb319461b84890c461b14390888d20ee43d45484c67841a0d12632ca7f186e318c2448abb152243ec2a98aa1112e1d842858bbc98c71d2461d4c6189723182598c4bb1661318628584d698bb072c7e74c478b962b3261dc6dd15b2122487d8c3b15a6191c4468f850e6e30ec854837706ea311a628c7310dda15045504c4794b22b3444d8a2698171bb438f49118b0224446054c3f89121b7456c862320b629fa61ec6470e6d30ee5488c398dba300261bc6dd15b130d62e58f68986715143aa4c31966e437c3904c0b912a43ea601c4bb2609122636f84891589300603f87548b67224c411889510a61b9c36286b10d5216cc99b870497f3197c5a244898dbe2a2c5fc888d1f0a3004372862d0912302a44dc37d1e660bcc24244899806300437286c50d62226c449888d10463e14202c4890e6907fe20281ff0bd130b6449872097ef41dc26c8175239d226e8ed8bf6890b1ac43548484836b195410683791136476a024c049008e06d2601cc031803300460fc07f01e53046319809c9807300c5fb86c50e464bb44464c0d86ea294a605c6df144130262b08c078dba1d3a602d02f204a476a601c6df158130062888bf917ff225c3b08bbc89e713cc15e4bf997ee1b14391485190ba0a7c42841818d8a1aa440c882309ce06043834bf78dbe1b745634bf18c5a3e843df4bef8ca61cc25f4c6e5256e1cf25f3cc83191e17346444bdfa6e2322a5e8c89510624f425e7c72f00fd2f36115843a85c30b8439e4bcb854e2ada5e4c0f7011605a25e3c32b071d2f16250844a97870cac36687049783191ca294bbf85522ada5dec1890acd2ee623f861d0aca223c3904bb78dca1cc25d6d0f5021e12ec8714ba9854e0824a314ba58d2218c43a74b9b835248b481e479d83be433a3c1c7830f3a4a2a5ccc24727f12e5e12193228223036c5c49401017903b609c80ed02212e4e05580ad289e0a6490c802100da045c5d54b9181c20b025c6c6330d2212843a74b8780fe1d3a442c41d092e1122407c50d10fa221482a880f0ec2473c0ae81750acd2e16010806d022d2dde3889121097a45625bac681010d2dce28791228fa73e940d687d311252dae10e919496cb068c117432fa0ba0cba5a9d43921be43ea4f3c44f27f2279a5a5c417108925fe388897e813b1c6c04e49b58a9e26d229ec2210a79066e38c819a968b1c647f04b4386ee50fa3edc62f0fb520963768824967b1b5490141b58dd606d259cc6d122550c96319832492f31c544bc4b378daa434a16bc2d7286d2c9e31391de964b15f49864b238d92) (q (ReplayFast.packedGroup 6 0x1ba441189030e922ab21dac50d076908ae21d817f0dba17dc3a080f321561b7421d817f0d8a122413a850d04561aa456787c1106e159a3a0cc030e9217de21d817f0022307c244843b02fe09d428686e90dba2bd456a45d58c9e4f2a2d9c19724d648a2023c0470f3915ae58c817e84eb10ec0bf8275163203ca1dacbff186d09d613a8c030dba0ed4558854f15450ed6244843b02fe30dc44b87610a222ef21a2c3b50baa165217cca8115da29ea13ac17f180610ec24486dd0d8a0be487d827511250be617c85110ac242ac3a042758a2212ec408827521f50be65408553154509d641a8bf7111905fe17c8a8904ea122464586230e1a05fc601843b0b021b1487d889514960d14542856b0bee2a342a98a7118ce193c50c83830b6517de6458275091210ec3628c03068a2a142fb855314e117de0bf8c8b04ea122421d90fb1126208c3628a4b18062254311870d0b021ac49828c670d3a28641c194448ad743ec44a86230e1a16042e485cd151a478c5388c6724f628621a2d0fb112620643119301249217242e683cb12fa2a3213ac2750876322c2fb87bd18061b145438a6114e2153c5b98a8484eb12246018c8b087617dc543854f0d8a43ec4498823150a143c6108c03068a2a1c54787bd14e210ec6458489132643ec4468fbd1126208c356865b168a081c36285c90b9a09d4546870724f61a7c50c8373067d09d6244843b0b9a172464585f7132643ec44b8761112a1ec454386230e1a300c2c086ad0d52196c5a28207151a49ec2e18a190396195c1b9827504e221141c684570ad5264e0bf8a4a9223173444047bd950e154460145f785f22a222d2c83128790d1633782f90dba1d5217cc2f91806151454342f98876322c17c84550912188c386817f180616043628419068a19a42fb938f112a439441887bd0ba6192448883cd0cee50e442289fd14c20a740d182070b491ef66018749151d17de2fb874917e917de311938f0ba619249818af3042619a422a8623112a43944189439079a19dc0d18be5053a169632082590706499414b434585f210ec645848902fe1b141a28b410cae298c5fa85d313b10d16311870d0b024e3c44a8c6714310be6601854b14e10bce352853284571ba41e7864f0b4905fe36e8a9302fe300c21d84890456153c87d88970ec22a245428189230108ae601854502ff0d1450c85f714c610ec6458c0309121b1435886ad0702264c8a492bb05e60be40ab818f21f62254446889720ee1d843c78b1518f22c1c0c48f810ace15a46278edf1d9205fc6118477070e1c0411587bc962b46942988b15082630422fbcc8b068a17dc2448c7b16ba43ec8068c4c868b322c2fb84890dbe2a3c5318a870c46160487d834511292c363a18ee8868b063c3d4870d151242e40c4835f13fa082414f867d068a3b4c5308a710d0e168a531c749180517de36e8a930bee10ec32584890ba61b144ec45f78bee10ec24485d30c3619bc60186dd16c231f41c087552576152c5868c4d18b60aa45a3882a8bef10ec24485d30c3619bc60186dd0d8a298c5ac90fb112a22344189077189a2c7457082a9208a19ec2fb84770f79313660186dd0d6245243aa81570a92152c298852f083212f46294b598c3619bc5ac83810eaa4aec2a590fb160e315444a82a9168f19249554a638876122430d866f18061b7487d88951062298c1e68c4d18aa2bee2a5875494c7300c2448a63168e309c1c092e925762bea626c895106210ec244861b0cde300c36e83cd0eaa15242a5912918a5308637490c4879b19241e64aed8dce2bb260cc421089110162028b36981318542244c078c661ab4355849727e60c94348819f010e08ec1124c03980e00445b6c07f15292d9e0388ff9261d2d563749164969b036c13f8ae294c729845318a649633004403f4a658dba29b2531c43b09121aa4532866121f6224c0af854f14c52c562978531097a1064610855318312996244862308761b14354866121f6224c0af8a6314ca154c6018a5e93cf49ec52a47d78dca1f5a4e2c5cd10e5226e28683b7167245c48c947d7a7ee240a2d2c5cd25c512c632386e5112a224c446883110463e1433b8705070e4c9a202d0df16710f362e99488868f0ddc50c42cba0ee45f2164d0f509622fba0c0c6e51811012628880f28023012420284890dba1ab40c084bb0592004416588a3113e229c3d490550ec6473c803852d02ae17f42098be1141a29b4319809d14520ddc91842cb859600420c0c18105931cbc36e874c8303012421d84890dba1ac435480110596228c45082c910a6208c1a38cc50b0a070419481cb063e06041be8b6c868f004416582c900921b740c0889b16d90b2e024843b0dca1b7463242c98022012421d8c63080a03cc37284890dba1b1435886a91146228487288531022208c16482cb068e0f342e6864d0b0a16c40e0832903960c7c0c0837d0a862c621e6cc4d196a18cc25084210a1a12e44e28448868f0edc3c983db19690b2e21d8c63080a150407942c98876318c20280f30092004445190e50cb21aa445087c1059612241648b370b921504354843b080a22843e0801100921b740c08b6685971abc24486dd0d8a1ab431984a10a8210847d8903513ce189c58a42c98022012436e818111362d320c0c18106be060431a86551146012421d8c63080a) (ReplayFast.packedGroup 6 0x96c6db49c381e2270a646c2f726ad322e02e81948d1b16242c5868d222131fe6e084e31a99110e2218d6896c3188c367906a8887110c5b08db68887110c6db4c7d8c9a45ea63dc07526a5110e06f8e6726a5101e2c4858d080e110a5b0cb6126a5050e0a191ea8877013407e843a98f34d4c03a811498d31dfc0914c658d661af402680510a0d318e52a8bfd079e2fca62dcc771f952ffe0258bfe8d47162c2c686a28877163c2c68039087531560fa827f20bd314e34782c0989b091c15d4c39849a4e4a61bc083014930c60f181cc985b17342e58ad29847012c027829a980f46b49bc4c0381b24f7a5ffc03b0b1e163404580f700592fd65fa8d6297ef2fdc1fe83fb1b752fde6df8dc297eb356c2d78d6c97cb162c2c683e30a9a0f825b3cd7109a634b25aec20128d9245617893448f8b1f146b645b58b6a361a0d2d39f1f9505260d281490e9624525a3cb67161f05ec0bb8d28922b063c9a38b46838f0caca0a41a5834a071c3a7486d80e2127c05341a5834a0ca42c4858b170e321c6468c9521f645442c2428199fa35741168d58834b453499c886d02922c3c406891510da05241408247034a0d7c3fe8b5d14892d9e74c8d2a96bb4d2c346860f0b12180c56e8ac90da6188c390889521ca16541d6844d14de30c454a41a582920a0448a81a48503203448a86bf0d5a0a041b74b0f8d1636ba4e4c07100de1b7a48ac1a310da162456e8b531591110e22183c2834b1acc35f82b3056a091c82f81a5063d21b62c4886d170e321a436c58b170e32342e68c94901b1acc35f858b0b1e0c8443692608f8b35846ac41c39392357a0d2c6110c0648ac12c41498ea6162403f8c870f8a2b5c3a9874d034e01fc0e181490652162c30d86c9034a323432286e725b51f163a9807f192916d669984d31b01147e69d8dc488a707e482f425b8b1216349da41c780fe325a0a4c58b0b12177c0a441c38b16070a0a4cad704b6162c3a98b5d038e05246c7807f034b0aa4587414984b61d4c03f8b0f0ea601fc12d82bb04c2162c56b814908a62d740e38d9d1b8604fc6bb81e90ac206b40d2891519e20ccc32292e90f861f14431879b101a408c0e6851f07de16d248ac58b0ea601fc646875300fe2b5c0a4825b0d5a2d7435986bf0b12162c974886320462c1448a81cb281d2d762c4807f190d114e2b887528387070c0e3c5d30b9633c20e1c5890b1651ec67441498b1e16240a4825b038d05262c4858f029207ec0e1825b834e1d320a4c6bf0d5a2d7417f8b670c2216243018be50292114c7fd8fcd04b52f965ae93631abd2ed62c4858f048607ec0e144538d661afc18f832302861824308838508a60a525aec2f716ce1acc35f85890b1e1d340d381c31ff607ec18f807300de062c1c28b5d16e735a49c9933e96cf2d9c1b0874c96cf180c356872d0e992d8e6b985931b6d2d8630785890c06163420383c7889e0f1a5aec6090c22075414a4b47968e2aea5acc65f221d2d1e0798c7e894f1034253852896071b1c5814b418c564e3a48acbb5191a2c3c6498147190d0d5e48a8356813f241c4ea89cf13361b2c04f4b3d86de3cca4ccc0f313312c6614f82a912512c5637286cb00920b2c9854b0780921c1a57ac3af1f652bce25e918a95db42a452a4ae38cba0144025841d21312b56373901694cb194c5db49798cc21bc45b1440b8cba109c38c840b0d2112c630e86c709624e3a1d2c66503b60e944bc47e183121f824c7c98f131a00b2531c71d0e9927663688b0293270edc59e41b7a07e1c6400886c3098e06dc0164837979e2a3a3d3c6150c0e1e9a1cfc41d08860e7c23a40e781c2039c949480f8c7e1cb23e3c2d503b647fc676909b063e1f060a291ea8f7b3d4473784d31eb11e761ba93ae8ecb4e443b2942c8d571954355477d8db2482a3abc63f06c6085c90e872c8e8312f491946a388020f8a350c29d052112e637784b88d37004438c860f085a32e234ac3750dda12f40b085330efa1d5a2f6c6a10d2a1a6c35185ec8dbf162c2c485e48dbb082c1ba86ab8f8e1aac34c92588d5740bc34987c68bef4174452882f216a30fa1d2c5c70b860e94a1142db85b608841ae45d5810e02922b5c7fd064112e6327901c89531cac8d3867685bb04646d982dc89130d7c5f082cf239a3f9489c443b810a00b2092c71902490f4e352869d0d2e0ed61ba82f9a81a12a4a08872084eb004401e803b060107fe7fd85c703fe170a115c2a913e505fe30f818480231b14244843b04ea05fc37484b90a1a08ac38880110c4643ec3d588951126223487288111032208c83b834509ae1364383870321ea0ec407781370b9a09e6272908f07a64a3c08f401184f205fc0088c3884f305fc115843b18061d24079848904ea455453286ad0d561aa436e86e90a1a1b1432d82f915024fcc24b86330dbe1ac440787070e060ca42e485cd0d222b3c13c897d0b861d0c1ff84970c66300c32d869104ea13845b38c0725762b8a17cc50d097243d42ea882902be2b3a115c22b076a10ec0bf82751806122436e86a90aa20be42b58a8085f310ec0bf8c030a8a03cc36e855105f212221dac6dd15621aa460183b5087605fc13a84890ad7198461b815f11250ed6555856b087605fc07984890dba2bb4558422b891210ec0bf827504561b141da80f30c46300c2a28c2d0a1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x274a3c4c629228514be995852e8d1b00ec01f868c8d6f39346358e9e8d1b3bac3d68e4c89a306247264485807600e401e8dd9045a395202dc06700ca01a4035805b2741119e6ea8e4902ee390a04fc32b28e9016e02d809f002a004c0b4409f813e238219ec3cf2021027e02d809f118e1d243a290ed00ce01ac2948049067a0da61b683d4867b0da47ac409f80b6231c365806700ca00e401f806900d6027c4b083830dea01fc294899900920cf420089e9090a25cc23386390322126c7ed86b1089a426c7fb4485802a004c00b8019233a448c4de8551131d0cf638986cb007600fc034806b0bd2274c93d858113be1b9c2e690d91cfe3db47618f6110fa134419e886e813f231c60f88c700ca00e400c803f00d201ac2b084851052224c595809f0bce17a42008191136a3f6c4e084bb200e14b44bb841318d9027e463848511262cac431806700d615842948511013e174c76180391c2200ec0bc8e7e813f158438b8065007200f401f806b24f6027c30c861f0c42169c4b7890713ae069c94f84b30895027e2888039007a1a3420089cf013e173c32282130c7e326c33b468d80d201ac4f189d70dce2afc233848712ed121646388230d1a1212351c95f08022592346c6e70b9e4362242c5110d96121434685c90ba649ec4e7840113c51a361c18c210e160ca446c806900d649ec0c881db0bd20c74200850113651216034806b07061444365861d24722ee444b87610aca121c3468c210e160ca4351927b0322076c24285e9063a126c280863912d11a8e4c5855313591a36034806b0b92174c93d89cf08ce25c22f1d27b1339147e194832b127609be166827480b7016c47640c186c603020c3c03d007e18642d58b2880b747fc2f1851f13460e0437a87c7133a1b9c16a806700b600540098019007e01a4190832706520ce40e58b1d030e23f44d2862b0d8e1c8471488931342208c2c28705133617248e0826e8a3f1bd416a91ff0702019c032803b0026006401e806900d6178c19083390022061c34685510a9e151429c8c3301720f7c293918f16b21a2c28f8dc08d1b47fc00a801302d5178e0338015002616d68f5854f02d515ee2c088550f46442a291d1510e15119e01e803f0c72179c2d3440f935a26a44c28431007e12bc2f189b108f630d2092c6fb00220b3409244018db62be21f3c16b23fd0f5600882cd0d6d0306109863f26d10266027804b0c2a182c14d4057a43e00449ce40538e2a1c6c1b5400d80a600342bf818f00a501566c580c71a450036006825b075a183c301844901ae36f40648d2280a7020c6b4400d9a1203341f3840108ce0f1c351800d1b06351c0668d8709c6020c6ae80c1266603340618d170182096c1d68d330b6a05e404c8d510fca1154898400d901a0f9c68480c3010603040068c551f923442006c80d08ce103c20083c70d460f9c041805300ae0154060825b0a463f246b38d5b17ea358c1cb84e307aa1e243fa800d2711148e40683e7010603047e48d44878f1acc35e83c70a0d147e12d858916ce134c0248d431826164c656446787ce342406680cf010603046b28d851f922032200cd090802033c0418d65019a2c946c2440187ce0304882840d07ce342406680c3010603046888d5d08d61a3c25943e79a12020c1f384010af635a2200c0cf010615f46b243e79a12033c35986bd07ce141c2a3851f1b790f9e68483e70802148c6e084671a99148e12d83ad0c1e180c22844678ac20334061808300a6015c12d85890b1615fc6888d5d1ac6103c62a839709c62fd41ea8c2f19521fb41db881d0a35100668480cf1b790f9e68480c3019e162c2c686a307ce11c468f43c788024cb2041c0830196340c04180cb078e031467b8c551a02341c2078d0d08ce34142d7825b0b12162c5da8cff0b262b02188ccfb02ea33e2041c3c701a6020c64a8c371b45020e2c783c70b12489c062825b081e020c6928d130b2620b42918d210d1a271c188936d1a31271e6908d1b0d661af42c48d0f0a0e138c54d468d818a020c291882d1a36096c1e3840f1a4a163c2c492271a26164c0608d150b5e1a3410086090c221a3c5ae82bf034e0a6c1c1874c8d1b348469285890b1634643808cde8a470314041882d1a36096c1e3840f1a4a163c2c492271a26164c01c80c10b16103429189c71a2a16bc4e8868c938f013c346482d88ca147a346c82d1019119e233851e8107020c1e3846b2149147e2c5858d27d1103e207868c88870e5c1e844078f3e047a1e3c0d11b15096e6db933d1b6e271c6db85890b1a180c12d860f078d096e2218db7080e096c0698dbc84b736dc603935300e216241ff825b080e110c6e2851f101735540ba8d3e8a3f1af4359843b27a6141c6a58c7f26b631cc1138dbd1b8234f45fb86090b12180c2c58d3f0066043c6d5824d173235cc3488c930a3e07ac0238329194632ac65893c9101601fa603cc7b062a31ec08d8c0705e236aa603cc9f04b636dc20386090d7e1624301858f0d5a301c348922718f20bf2603cc9f0886325c6db840704b62fdc6aa8dbd1b8a36646d58c9303e20bdc05282471ae6020c15d80351a4609840218c0698f302940108c78993f046c63dcc7b1b6d3276271876c98ff31fc6dc4c998a96499264bc13d0276365a64ac0d326e5324e9b0851f15a5323e347875484b7) (ReplayFast.packedGroup 6 0x24ec1e5854d0092404449e45d9853a0f9c1bc8655058a50549c8832b09da1f3437186eb0f62278481081cb0d163b5a0e3c90f13de51f431a829d26d20f5410b894d038e25920b9c1730b0b1014473417380ce019403585d90b0a0d8c3a581950a52027c0b9894312760624346417380ce01940ca83e700760b1427686e5157605cc4d1409f80d2019c19c803b007e258c49a809f12b1161648683e706ee176447a86e5065618b445387630b0917661f3865500b60d941b08de511ee083493182cd04ea0ca42c2c39103121d2c482452f80b601940348365057e51f2293c03d007e245a268c6410c3a00e401e803f04aa097414e844d08ee40dc3db44cd80b6019401c803d00d2190410b82bf04b112c61bc820d0d55101620288c6864b18bc19244858c5a0f9a202c3e706ee476c4468f85241e1b9447043e780b622c2192c03d007e2bda170c90f0802241a116c6470ced05ce08784d082c708741be929a8183191c822405b80b608b447082e11126208c28f83e680b708b40b9805b018223843728039007e0b840b1871f112a22348728f850e7a299420285c924f6277c4dd898b064a25c41db889b04b63e6c4d68125128d101602d80c111c21b94170888d1f0a1cd41b8889310462254872822d0d8e058c2c08173044e1c7438785ff0e0a1c0c19484cd10e20b0ca22827510dd0b8606081730c564e3c470422d82e6016c06088e10d8e1b9438e872f2306224c44688231f0a1cf485491f714ca0dc41ba822d0b921c1419584050e9a18bc170440592be273c416898885c300f401f86832522251a116c03d007e49ec4ef89cf030318bc2d341738182238402d82e102e612c42e485cf090905ce170805b0182238436386e5007a00fc48581730302241c2d392910b92176447a890906561c14976887a830305cc170890b045a016c06088e10dca019400981810e3e058c48481db11ee24042c590e9043a066c05c417385c2242c11680c111c218bc319817311f210142e485cd090b49ec48442e1a1da016c3978a63018108b647080c100b600f401f88fd21da268425885c90ba627b44cd41738f5a241a060c05b007200f40b9822d0a4e0b844d18975121a14d41099313018226fc1b289630976252c0b08375081f0b1429742e182e608b429384850b0a016c3728401081e030447e890705c223e4116890b11fa149c02d8039007e14d4480832505921fd2170c2e100b5103e293840102e608b42428585081e0cac0348067067200ec035895f11ee256487689610bd2174c0878e6a881f016c5b4840f13351616200805b007200f44a288f5126e084c876864104b203044a4829d0b0a24d2242c527080208b40b983d506c20d9447b88fd11f21214483458586ea4af2293c05b0e5e08b448790ed0e9908b64738173045a161403480670a4e0b7c19c81ad007a0cac78245858a4e06b401d803d1346043c72a452780b6149c4d1897512960f541b0896306ea14d44df816110ba1f3c82e91ce8a6b18f401c803f0a69149e29383d5126e161479989348b0b016c37283750e6a227c3e4885d02ae3eb40b0893e8a4f1b2402d86e50bc624dc1b0895506ea0b3439a827511420ca441187050b0a149a2f1c06700ca01ac312875f0bc61e4c2948999032a01243f6c1891ded1e4e035806500d2100411390f70bd20b044a488d905523cd22f1c3610d92016c3728039007e0b342f1827519120ca44b08707064a21ec4ab8f8514c91d7e49d836112b118961138839081e121616682750652016c1ba84848bc700e401f80490ae6112a242c6c900b61b9439a94351142208c38287070b0a1724024927b21ee277a116c40102e6016c4ea896f0dca08b44a283d506c2257c166837504ea1cd4194889f114e1f243b1885d07220e3c0ba8484845b10044ea899b00ce01a416f832b0672089c032803b007200f401f8069021e374c727822d1cb2314c225453588421142293c5c924f625c20b9c8e702e6231a1f3c6c900b61b941f3440f8d92016c372851f06ea1cd4450882307cf1c142c285c90bc505ce034806b081e016c2938535080200ec01f8173127e26dc087875f076e240487687ed0bd239da0b9c05b0dca10043878015002618944a2817307ce257a312d0071052204441590e50d960edc31287930b2a2cc42e4810f24f6251a29ac40113aa252c4df86d5076e12ec8038829102247e2293c3d506ca0d8400a801302e21004033806500d201ac29389b9120e257c25d841702c2082c1ba85348a4f00ec01c803f21f9103e200803b007200fc20789d5076e39d4704810f01363d444a583651219103e0338065007600e4035883d059a09d4207874b1f9214a4024868d1c1e05ec73e440f907a0b3413a840100b61cbca5a87530a8610043a9854100ca01ac21884af12d2019c0348527081d20f6200843100ca01ac47d821321da069c31f819b095e25a40878945129220f449c48fb807200fc47d88f51326251247dc03b007e23ec1db810f1ce923ee01d8039120e026c0878dd8881f23ec269850d081d25a601d8039007e3764a558e7491f700e401f8f6b0ae652a246cc9450ba62522137c32904dd21f6022913690df278c484894710ab06b45a9482da3fe0b5483981db0df23e223fac98d21da23ea3f6c9bd0ba626da3e3c32b25b51eb687689d28f471864311861d0936)) (q (ReplayFast.packedGroup 6 0x24c4494891f123a1b4c324930311e613341b584d0802f060402d8017123e00bc4c6864b002a264431488b502e649f41538895106219e4243898700fe260200bc05b1162064c00a88e70c3e22d438686d30e4211ec30f8657082a0194035802f030210c4257825d0026016c05d88b5002e01a444a888d100a20c433c86750b9208cc22e8d1d079610244be826303ba3892119c47b0c3e00ec01e826b04ca09a42048d791b6234e46b7830b05c636520c0c18104b9064e01788dc830300bc00a8afa81cb0daca3e402f916a05cc476803d007e03940c0806900ce0ce400c802f01ca064c00b805b03ba24b44ea86230356258c1b993ea83571bd41bf90e68327016c496865b00d6162c19286f10b82275487d8895111a1ea47de942d272224344b186351fe20dfc16a8ff70a020c82072c05b00d2019c19c8019005e24b401c803d0b9203944ea90eb21f6243444686351f7a4e444b182170d160962072c05b125a1b4c00b803d007e01a431783250b56077435486b1063e0dc41bf887712c500be369866f0656039431190fb112a224c44c90e50f76208c3b182330b921c1459394390b2a1c2c34f86e903560fd4173813909a61d24345868904aa0e441ca805b00ce01940178013016e064c70f8edb008609ac3da4255827205ec01c802f1be237f4068856311561db2119c749065603940338065007600e40c98ec7046638040bd8e6a84670cac01d8039007e08cc732817b1bf508ce195803b007200f42c98e4f02f637aa072c03d007e03940c088d281cb1d24369832b0b92231c024852323b500664738015802a0f9c200871d00b6019c0328039007a01a4035874507aa17a415f833904aa006448682e111e623d4485832b054e174c78b401988020f9c3a2801507aa00f402d806500d20afc58c801913aa4f344a54019802a01a41f3806b08021d142f4805b00ca0afc1ea8b191e3e019c19c91fd11b10056119806700ca01ac00c8365032a005429480e500b63b8401d81890d1a248447e8373053e21440ab8baa81cb26644e540158466019c0328019032a016c1b28ee106c200e400a80131236256c47b8189053e12146f18171013614d44aa409f82f605d46ee401981ca0f9c00c854f07ce01a40338339002e016c0ee801502521d0c18e40198466019c03585290a5e027c1f3874500ca00e401f80190966112c28f401980b6019403483e70e8a0afc39580e50a5e08cc01c8013003200f40358667016e0d9c12c86150f4e12d423a855307c5039629783e70466100402d806700ca00e400c803d00d201ac3a2872b057e45ac294809f0af60f7c2c2836704b21e9c20288e107ce1d1407245858aa20f9a2bdc23300ce01ac294809f07ce10043a2916b00ca00e401f83dd0966112c2a7851f87ce1d14470857b01cb05cc072893b1342147ca0e457b82e6016c0728920880b100402d8927125a246448d8923124a24742c086c9058a1012297c06900ce0ce41f3872900b6019c03486f505aa0dfc190831f20be4e147d5449b85aa0c9a242c03b0072391a202c6e916ed0f9e1f38173046627340c4806700ca065402d893312263b8414f8ed287cf05cc1f3895106ca0f521f3c17305be08cc4e6818900ce01940ca806913e20ce41958ede84df0044962425d82e623b2119c1730e8e01fc4d341738b0a10040b983e704de1b9424288a3113e229c3d487c90ec60ddc20289d3093608cc4b0852f041a0974485449b880a09bc02d806500d205cc15f858507ce00f4824890b056e126c4a4440584de016c032806902e60afc2c2840107ce101401e8b430af61a8c8248907056e126c4a2457b87ce09bc5a183770dca12144538763113e1f2445187a90b0a10040b98817128a14bc5ed890684df05cc1f38ad306ee30f42c2840113aa016c032806902e60afc1f3803d11461ea4137896320922434a16894b09370d841ea426f82e62b4c1f385851146229c3b1889f0f921ea41bb9391129614bc5ed890c84671b940b983e712c206b44a441c7807a00fc24d85a90c32510a0d6c2c509d905ce0b983e7080a06b40e386e504662534137888884670f9c1bb8173038e1b9431688a70ec6227c3e481ad044e016c770829f080a00ec01c8401046625141ea83610d460e4c205885d02ea3742119c3e706ee05cc0e386e50c5a228c3138209053e229c3b187a9044e016c7708393046600ec205c17b1cbd071e0d683e702e60ddc1048405038e18b4451889f114e1ea43e4876313de10044ea894b07aa0d844b1825da46221720e3c40513de1bac31884010e2a06b41f3837702e60824113865500b6004c00b89d513c2252c313858b0cb20f541b08963044a3b4492f41ad82e6089c02d8ee107ce0a7c1bb82090caa1014387803d056e071c37589ef0e2a100431889d513c2189c3b281ad0b1619642bd89631dfa3bfc20983490c2d071e1f38173056e101431688a30f5250b44f7840113a905ce1f3840502e6071c31883d504ba102ca3e9369053a085c4b189350dca0ddc19590c90c59102e0b9840507ce071c1ea88f5121a1b9431688a110463e343a5804911f909760b983e707aa097447a890d058a1b94276425d880a0f9c0b981c70c6251f401c803d04ba069c1ea840100b600fc2ec894512961b9431688a3114220643a5868b0d1e113449b897b082e105449f89390816) (ReplayFast.packedGroup 6 0x7b43ed8ba50b92123c0b187ac891f229461e91f710922d7c495892f16fa2cdc24747d18d4a0d023e6d1f720ce47745c147b78dda19545128a9f20e629f23d6cbfd20e62fca107c20b0c8e0aa410794628f57105c983912a880b068c20247a780fe2a4a3d1cabb01e62a223c9c4d90e0e042419482fe8f17062474f427186e609c20f9c1f3128117b638a86590c62185a1c7cfb5274909c62f6820d0e1a187432582a70e4a225444688990f6220c44228fbd0ec609cc138818512a61efc1c9838f0192115c0f2884a8ecb1c445a543ab883e0eaa3afc0ab015a00848f3471d9c1637bc2d78e128de3105ca2946e1810a05a234cc375205e227c3e4875d0e461a647d346d5a502071a367c6d525591aae39d87fa894f04cc09c8e3c8027004c25341b7802606da34dc0130d351a9e0098af48d47004c4f243bd80260ef21d7c013075d087e009821e8d1b004c5f1465780264bc2168c01305a1192600993088c4f004c8e144c38026130a312c013222917fe009904a8be3004c7bf45e980263f52214c0130851178e00990508bb3004c7f5402d802600b203cc01300f117060998c9c8b6737dc79784351e4d06f638b81bc897312e482188248b6304c408f45a986ee1f822d2c56116290e9637c83a4808f00d402343cd8c360f322d1c5f1179916563238b9a8b0b1c44633457b8da61f4a268c6cf09a1133632e84cc890b184c24245358d76015a299c71b16d50d16365834487b71b2c1ed444383be16ca1f1c6c907c5097e06e825e87d70fac221452f86fa20b2294c1df278d041e16c81068a4f00448d145238022463a17ec01105f90c0e008830285ff004417f451f80221b82187c011061d14260088b22837f008c0df44ed83ce2c7a268c70d0f55133620e895c895b18cc2d144858c0e364a240c6c925a111be36593ee88bb4d4c7f6444f8c92120220ac6cd0f15102631092d6880b1b24826440193b61f421f3c6e528650f8e3729434800304cc00043d5806e4e621e8c2f7172d0f0e1d193b4876b3eac3f343958cba125c31984210e3215342cc8449075a096c950808708ea42841ff87db014a4ca21b4c75d0f920b148de85f1067d0c961c1866923a90c061b1932885c31bb41da427b864e0c7c080944684cf0d8479942658c7a3fba0b3c01302ce182c2138bd684bb004c35390a282ff097447882670ab20144025842708ea19749fe826500ba006c46888cb1166237c37686731146227c418875d02fe22f4227827b11d60b843628699277213b445d83631f950b86028804b084e11d432e88df0ce6228c9fe88b3106205fc45e826508920eb4450881118c2232213dcb2b119105fe243817e84cf09742a6826711c6233445e805f00c6232429480490d9634dca54910084eb1cf474e92b084cf0974028804b083a11d433193fd15c6153447888df04ce228c85488da84cf0174028804f00c220c446688b311b6232425d90a9113e415429685ef057e0a9c4a98f2b0b5e3c22132c6010c0a11d212ec8f104ba234400f8063118a235413288bd078611e446483b71ecd09962ad842104ba017400d801f00c60f149e742638d521abc283425d84ba16242ad81250ab9097647188c50dca29944508823116e09742848f8c84bb156c028804d0aba13049ed425586c24ca209dc13d02761c1a119c05f1915073e239846f0c2d071e00883008327064c0248abb0a162a820c9ca89150a143c5484145828a4e141844187a16e11cc5c4418188c602f405c84b3095a023432f936a8163036c8a980b9083a09ea005c7790fe202c400583d082e700c4067876881cb065c0d985cd039d01ae01880c30eb501a63748649079e173c2d8880308b5019e18e91d70641019636386d31765015e0a6805680b709ac1348f0c807f38ac71382671c6100f6243912120ee20cc433403b810a396a01cc133024100be3e790b520ba226429980198bde1c9200bc6d1224e51ca00ac54b07bd004e02d88b1002a004c45c4015802e005401c803f23420dcc4698017059a09d4194801904ba43ec44c876307221d24017403991ba00e400b801900221e8c01d8013007e23dc4b0896323424e3c4af85a5112900e615383730032083400b80110f4600e487d87210d321b4455c87cd106226844cd864b038d00ee11380158026005c00a83688073005c44688991f7a1d8c19f838f05860ca413a401382e623b400b8011007600f47db835f003201a40c3806b00b63b843868065002602dc072854b00ce00e445888ad11c2237446082090d8e4e3c325889d112a4f540bd84571a622112033c01700ca019c008803b007a3edc0c5806b00b60d7c7708ed281cb01a400a875480d301ac3a4806880d7005c008803b007a3edc1af805b11620a7c4564039807600e46e4817b1c2901a600b806500ce004401d803d1f6e062c02d835f1dc23b4c017c189119d005e00a88e7005e005c00a817300d230044b3406980d61724017852701ca01a448589070ba62432034c06b0b92149c02d802f00d224a449385d3125901a603585c90a4e22d403493ed11a501a6072806b0b92149c02d806500d200bc15f88b5002a00f44e98b1906de4f32035c02f002a05cc0358c01134101ae035802f116a00540b980bb18022692072c05b00ca01a401782bf002a133407240bb97a249f2035c05b005e005c0c088b5002a))) (q (q (ReplayFast.packedGroup 6 0x3d7c7ae85631dd125c637292a70e09176e32385da8fdb1fb43d1496f9b6607224b4ce891de2138c77b49679496294c1db8a4692cb0dd452b47ed83261fb24b1c3950ab9258632686dd8c561b72252cf591dce158c7ab449f894a127c03c4215842a00b24afc0f70945257638c908880d74354035495b8cfe1112342c67f0d09256631a906c92af35ac0bb8d0a9203240474448fb91f6388a4aacdef1cae05ec765495386ee43cc3164877880221dc76f44518c66185411188f108a212947e5449b85aa126c190418181ba0602485c1532139126e0a9923d1776176424d46858d0a185a43bc401121631ba068ce9f1de2388c77588771de903360688ed3019a37a2068c0d1019637da34bc37506ee284a0f0c7250d2e1c8a00cc3d306ea07842fb889f0a5a1d7400c4951a0ae41643914833859620ca4a6c89f03c11e963118a048047008c3d2447994d211e453e494b8c364b6a4a4c61d20f5251e30e9037257125161ee880090eb21d409080f11c7d250e5728ad8928321d40058784927f03f490a493d89823ec249dc3af064109ee360827a921b07d482348ef8e2223ba219c61f086501ae021806a83bf077c91f4289811a0a2206fc0df121923e637a88f8916b04d445a45ed8b1617b229ac6b50a6909e635282788953192c8d941e58db612a2076c03301d903960f280e4843f1c6410f492f9a8224bc6b5493982ee342249bc93502d919060438640871f388c7268e891bd20e3c43a49358e364722320c6411f950a261448ff48497092c73c492586ee0dd459f470b8e162492499d265245e035c9c9841d0fd124c6818901f045924be0ba8d56925b39bc77381751d6524ae77a8e7b02f63832494d2a50cf1249e30d862114092246011819f112124966258c44921b4d9c94b41c786da0dac12681c68533243477c40c38532030a491cebf1c36116475d491b884246a2320c6410482185a04fc09f1c8d22e60438fca8533034445c40c7818e246a141c283216d09b6123829880b73af473d81751de900fe02d803f04da3c8a490c35906d9247e1c68f1c923b0aa44fe491b8262001a054c0850151108e22580250846467a483cee71c0a05dc759440b88163b4a04fc907013e05dc6e8440b881637da48cc6030c1e112248bc3871d99244e1a5836c84db09b478442ff859a0bfa487c3891e712436709817b1d01242e1c58f3a92130e2c1c68df88d6f242435b4239849208e2484d1031c8a05dc6ec4907813e3902482c18914a10c465a38cfd161e0c42480cddb02f638f202dc05b007d092e0bd8e0a847708ec125861691fb4f3c053470b8ba6173c620424f8e2e2baa11ec23d049d1c2638486930e1523ee70b817b1b9919a616681c6852b19a414a48f986fe4822128c2a9054e2b7a11fc251047d23de3378b130ba62f4a428c851157523d601980370062375a467c8cf11e9221e337820308fe221a467c0d1119d23d646780d5019a379a3e2c033006a00c46e742818f8a0a0450248f391e62b142e78ac091cf239c0f481f11e0d23ce2e98c4691e3181c60448ed946e0cac557422b854e08aa473cf0503d63d1a10dc6070436084ca0248dd83d6079477d48d9832e30c217dc1fb04020bea467c8cf0196034c6fa48cf9bc6033c76740c3919e38740618de291a7234c46e88d891c3121c23f8a5e91bb033c0648dc691b3379c0618e2091a7032c06980c51b9523460fd8201038d233e06580c51b91231e30e86c7207104b609a812c8bcf179c4bc807891833de42b18f7a9173031c0668dc68b8301142e0412d827204b474348b5825e04f471d48b18b1e180c35f9405038d22b637a82cd063d221631988848fab00dc3ea48ab8e2e1c642ac489d8e861d3a43bc45901024a741f5486f90de3c540f38f0490df07a40f68f008b4b12ec2d248678136282a428cad3090e11fc60e484b8dee141a233cddf08cd001e13480069093043c50c47ff85522b8221bc61f10621ffc21b8ae90ce91b6636c91f8907b00442c586f924e520e60fd8243058120b6307860908e90b8616286d305c1209e0089196880f0b2c44684068d2b17dc34a48259dd239c40ba8eb4902f058452b4803a8ca29723eec7dd14a1200620e866308e91fd6026804f06391f9e41985668fc3181c3008c228fbf0a2c23186168d2f17bc34b852c8fa717243728bc28f9f1b645d647cd898206f23dbc20d06f20d0a19fc2c5067d1a6e215869a8f5b1b2c58347838d921fac41185970e0a068c19482fc8cf7187c243867a8867191c10582a906ea4e34107925f10be10ca297c665043a0df40ed91ff0a5e4c5c045829a8c5318a49659120816b02d4158881a8efb0dd48178fa122811dc610a93d881f714fc07d81168e6b021c9e247038062033484846eb808a003c1f79134807304cc28e90db00710e4e06987070e0604ec8654167843a47fc1be809902cd08c611883928c871b943758acc8ad31df40878770891f1a4c34e8800880f1c9439185eb0d26209a0f0c3930e6a1cdc82e91e880130b3417e400783c21e0c3bb80af000e00242034393914a1cd44528737114a419c61e83931596194c3db4393914a1f3c64190670ac20e4c3e68a55031247fc0c78c4e8727229439a869d0e6e17d4296907710661f3c64186550c861bb483891f70fbe15843978189177a15a41c88393027e0fe423b80d5053a) (ReplayFast.packedGroup 6 0x179437b9065068e03fc32b4347a0ca0f740ec84c2847f04d41b58729034e014c2ac86ab047d0c264aa8087074108fe029836b034e18fc39f818f000e1adc04389550e761d0c09a87290aae212c212806d247a4e8c470413586d61ca40d38053000e063c11f87530a9e1cec39f85510ff61adc255884b00b6028c91e8135171508fe1b58729034e014c0038745047e1fec35a853f084e275a11fc36b0e8a161c39481a700a6001c0c786b7048219fc4ae89cd02fe157421685370d4d080e0108118826b080c4284007800e1d4c3a18134800f001c1b3816d0a7651a40c7823f0c621cb4448944f27a61b5c0389224847f22743a781358e7636cc0038367031e072437093d301fa040c79240079b6605b429d8739031e001c0e481350ea61d542a785510e7e069c15e823b13b61d4c3a1818f251a2eec3d18189122d04d60b6818f000e072437080fd0a7614e4a348739026a069c994880f0e8a2bfc354823f0fda1f9c1c28f4d0f7a0d1c54a423f8e8a0e1435486e1020603f40ac8320826b18d40b6818f000e072437080fd010a14eca3487390e9e153c2a8873b0e7e0af409a89db2782323c46b868910da1ef478e84311eb60f7c0f7823f04b600341ea8da0847f08fc4bb400786d6069c31f80070e521d4c033c73b0e7e093a003c36b034e05b429d853928d21ce43a28729000e1b840428241003a25644e540078e7205b429d836b034e277c57f8745070a1ca431f8539004651a40c783390816019c4f088cf02f61534353913f012209642f6899110ee0c2400349e18d0a0864353817b832605ea033c33902b2494415e91ab0d4e2dfc03349df8d0208e24edc4a50f45275e37d855c93ab046401488e093a702fc5c280bc89571c6425589551311274676089ad935a3bda4e7d31b03b92736851895d27b9272e353855c8fcf4cec3f349778b4e25da4ccc0e3214626622dec98d0b7a29da4e3c58b0e32109c90b49c181ee1b82389c8f315a62a3c51f8aad0e2629f24dcc9b914b126fe32d865d0ab5219e4338a6a937b1bec19149bb9fe60f824dcc161155d212e12988ab12aa246c73143dd87ba212a145c28b039d26de56b8a25147e06b452b49b58c4a0d720cec19d03b926ce31e943084070cac10149b1842e461a0f1c1e3026221f235dc6af0d761ad435e87fa935b05dc707499383e207ac781498f82a62f724b6c05f098519fe31887150cfd10fe08d811900da4eda1d0c43f0741247e773891f1e7119fe33f873581c61cd2484c67f1311175e2eb9260916b24246f840678df6019a41fc71b107d04b645a812c92ab09041298616894f263c1fd8f7a800f05ec253890111f6001c4aa4891839236cc483488b9d6a21d677481771c0d00ce01980451d1100ce7268ef71d1200cca05877f10e9221e2b188819cfa05d4760482f8c7e18f4a2747f587f20fb47b947019cf205d475c46c1810a4e6c7e5412d825a1b040998e3687ef1c0476242458fea09147bb83f71ec91fd61fc83f307f63db2122c3f507fa3da20d0c245121a0682063c0c71e3504d609a8e4902723b9209ac13d026a39b2063cf371d1e38b40638f0a8fcf0ffc283419d833a2242079cabb01e62d6a3e8c5cf0ba62de228ec3f90a39080e1018561110e2e7a089d23d0ffa052c08985848f9f0ce401647b188fa43d2142c6e506560b141ba828525090ce6030805f06721fd23c8c37708be3e1c907433d8dde0cf23bbc2cb0fcd1c4e02487ce821b082c389810c8e833dc42718e9282f739f477b817b1c1d1cde6d9811909923ec2338c2a1128d17de036811a8bb73b4c75581771bed17667348edf02f637fa2e8c9931d35161619383211776176225cc6b70696441a173c17505cd117e1bb909684d3194c1e784b904d2117a2b4c665052d13a63fb849089cb1bb42ed447da0ba2294532445b905e42d43c888290f7615a2179c65302c210641794457a59a19e404a8413162d101e15993fb10361f6c2df43d38dda12f420342f38bee0bcc39b402f82c20f4c1ba802f111640343ca444f879e2d52108ca65204a481a057c3cf0c9e1bbc2c184bd08321d044158829100a214c40c845f08b6113c44084e509d219c423e85d10ed616144778777042202ba139c37510621ec410682a7030a25b422b82728f8f1b343e347958fa21e520d8c4bd036244224d4c2d506ad06c682e81b090d32efc434903a8f131b4c3c449a786260c9a463c42d08560264016474182c21d023dbc5cf118d17ee1bc85fb0f6d02260568fcb1312111c31980890891092e1258ef0934b1b1c97f92068573087415c49a39dea3af40bb8e0c9017202c6b44569858a15a48a049a186c6203a39bc37526821cda4cecae31a6d266e1c68d9a8d3734dc34d49998a7e24ee38c86050c16108473148e18fea24ea360c8b5025a392a0a3ca8f13fa2a34519814715150eae3fa832112761b041d5447991c211e24c9c99307160e2475249939d520e347564991a8be0c1227bc29109ee013c10f498f87fa0fe47bc425f84be00949e1498d8c0e183434849179dc6245c76a498b8ba614224c4c0e3131250224c3c9871c6926268c38444930f38cc2b18e22930b04f40978e94930318f41d944ab8842109c25548d781c649ba460c8c11df11c76018871d11ad25ee5ba932092ef147c93a49758cbe087a3d2c62b0f4925c6366897092e7)) (q (ReplayFast.packedGroup 6 0x4e720f5c22b16a1077628184fb0a45071e2ed9119070e222a0e1c12502d9067632e8554822722ac0e1402b8c2a184c015853e82071834309860712bd03ee0bb8dee81a3184c0fa8277033e20f40ee40ab831e001c1b2874f0e76227405582f128dd02ae00383650e9e1d5432d863500220d7c39d824f01f6091c5d5871704821cd402d89550206227495080ab05d6051436188250226246c22384e11fbe0e2c068411387524a8406a80871cc610bc9cd845508da1fd41c5875912d23bc471189411d11040e5a285370d3503ee00383650e9e004439d87550cb618d41af824f0d6e0bc444e946e81570b340e3402b8d6a4e72006c7191fcd001e003800d0056162c30185890d7e184430480ab06b60d5407d93f927a61b5c038806f0bca4d7a07dc02b0c221afc00380ab06aa069c44e40ab8056184435f800d000e02ac0d380f906ba1d0c055802b001a069c07c90a304b60eb430487530ab6221413680ad281227245d240f984b60eb4a2786d7123102ae1b7874f0e861d54015800d000e1afc1ab843b04b60eb4359860f0b16163c04288f9016248f486193ff11f900ae055802b001a03e4003802b1a6a02ae0558103000e0d8c006871b0e521cac39f873b0e86021c7e5806d247a1c6c16a872711f102ae0038103005600341b1871b0e521cac3a9890902fe02ac07d84cd27e60d342f88fdf0ab102ae38d80ab1f32044c11189bf0982070a089cf9906f626fa081c02b000e22744d440fb8ab624f42ae40eb8e7649d203ec19d064500ae00680fb105e063c003802b00fa1d4c39686b126ba1cfc1ce8243022501f638d8363289e18f43a987290e7e1cec075402b81f60034003871b0c621d14081802b01c24fe43478681056a0ae422381ea805703ec03e86310e5a1ac40c7800d000e00ac1ce86d702271b044ed402b820603ec03e87450c62063c00680070e360d4c33f81c30f4600ac36084a48057063c3188007001a1d140f5932907fe1cb405190490056098c186891e820701f40c7800d24de038491e891e80fb03ec3a2800d000e03ec1b1871b06a2513c9f98631038601f42ad40fb8eaa044c0068085000e22743a7865b02064f4c036923d01f623e2081c6351fe24644081809284871c6c36b88d7042e1112089c755001a0dbc12180a304a62e64003834f06a2021438d93f3055e044c3a7865b0e761a4441f90351096024c20f90ff283e130c0de80fd0a3e141c3ed85dd07c10abe003834b24a21d3c39d849a84870034937806d247a001c1a5834f010a1d3c07d873b064107ae84a84490a76156a015c08523564ddc01580272676024c47e411392b6235a07dc0fd0b690036003800d01f61afc308860906ba063c18887fd23fe0dfc08987530e9e069c85193110ab20f1c08d8b2f1749044e22985d681f707ac0c780fb001a001c16a87530e761adc089856a847f28fc15b8a2483d703ec9ae41598dca2c0a07dc00d000e03ec3a28743135103ee0068159001a001c0c7874f0c621adc39481eb0e3615642ae81c3084e03ea0f5c6bb2441070e2ac90870ab903ee2f8805f01f500360c781c3001902c64d38320801b063c4b780070e36003405887530e761cac394873f01d749d4049883e816300343aa4093812614ec0b5400d801a1d140068631000e0d440c7871b016243fca0f89bf0ab6156441f8455039e10a4230846d09c203a407e80f711a6092c47d892b07da002c3c2890126ca0e3a058c007001a18c429d883f0cba157403ec72909b90036003834f06a2063c38d836f044e18d43a7865b107e4fd429d90ff283e05ac2ff80e901fa03dc25c800d0aae444c27081bd086203ac64780b104861a2c49588d311f61f1414c83fb120223e4485812d024221f43c081eb0ee601f46f640eba83e18d4113866f031e102c12c830f27f60a649ff81ef11f6030c13582af12021d6407587b2801b0dbc31a80070e361d3c32d93f5107e14ec0b580f701fa0d440c7815708aa16642a981cf08da00340c4838f057a25a20e1cdb3026b4cfc6b4412b923611d2083c06d014f47ac47c400d954e299c55e87891471001e00680a706ce001c07cc18f087e24b2053c00d06ce08fa006c007031e041c00680a71aa6357c0c487dc814f04d43fe812b0e2a18fc18480a70ea61d0c39f873b010e044c4ea40a7861204ac31f8715026a00343a289bf0ab2156c043811b023201d4036802901f2029c9f9841d253e125c24292251fbd04ae09a81070e9e227439d8113018f063c7a6890f1dcd00360838007031e04d43fe811b0232487c9a2807500e604ac01384c9018e162412d934f001a2f9436f81c5006e26646a58da11b5e35246d38d910386138c4c983f6818f04d408c80f90042009c08d806d00e64d1490f87fd0e32041c00383091276029c9508fad0eaa22743a7865b15fe153c11d8193139e031a184c107047f001c0acc18f120d04d60838007031e24b2083c05306d6069c394823f0ada08fc09a836b0e5218fc0d38053000e063c35b8247049a09041a387430e761cfc3a2855312aa021c39a83090b5605640c7805b0f4611e420f83a1177650bc0838339118200b416b871287431e8c4b98bab070e2e2a0acc053031e001c35b808702b24e6c27984ef0756398a1a3c63f034e1d4c2ad89bf133a19fc9f98959010e4fec731842500e201bc9cd845d0b56) (q (ReplayFast.packedGroup 6 0xeb448c8d691b8204f406887490cde158435986090d7a180c9408c7f0a0e040408186911ad2020c12d80371b56157c48a8bb508aa239c7fe41038b12162c9b78d690106096c01b8dab0abe2454646845510de3ff2080c25b2146150c12e8bff1382348c6848459086a306a07cc0d10c12180c07c869104b60eb448c80f301c204d207cc25b075a24644e480f3901649bc09a40d18b1616242ef8dc501a203ae5e7874c81c7162c2c485df04b637046e28d3f09a603462c4858b17be16242c58be6818f080492240c384b616244b58997076e26aa059c25b075a183c63b88fc805700ac6b440ab9aaa34240bc8d3e810b018c02e84b480f3001c009808500d6004438b8078810b02ac009806b000e004403cd281028a0bfa035c03f0e2e01e403580130e761d0c06382f5125901ae0038013010a1c5c008873b0e8649d4291853900d502160428717002203ac0b440ab8e2a1d3a045c01d00be045201fc013000e004401f40798026241c0038011002600fc0e480671fca093a035c16d24da4002033c013000e00443a1803f96de1d3a011c5af135d004e0c78013004600fc21d9281101500fe94081348027001c01f82f10046004c3aa81a7026a03e4405403f800e008c00986b326ba3bca009c0130e8a001c01f82f10046019c09a8b991015019e003803f05e20bbc01186b30c221afc2c5858f113a019c05890c116e6096c1d686110c06096448c80d680cf008c44e86b30c12184435f858b0b1e019c1ae93ff052e02c2033c023007e227400382f106da1acc35f858b0b1e202c9ff90c3016100fe00980230d66001c3a2889d1de500ce03180610dbd004e011825b075a183c3018007002600cc178868f089209b409a403380462034009402b92723552009c02304b60eb4304860f0b12180c2c580070e9e069c01582f1026a004c5d28449272a01c4056401381f2428c359860f0d7a180c2c5858d2812038c24b89bb1f96155400d85072356054c009402b800e008c3a783610c1200ac5d286b30d7a1afc2c48ef306460e1414685bf03f220b436f855d0822141a015c023000e1d3c0d3836126921acc0038ef30292096c1d686b30d7a1afc2c48371070a434419181d503963fec01983c70aba156425690a306f6055c01582808067096c00383ad11621624206814d00f2038c1408939005724140c485890b162aec8fb88a3113e214c3e4885d164207045024023831e008a013c925169e0dcc5f640238156008c38a89dc804702ac0038023004e012c9c9802b00661cec3a1806700220db449082cf0c4900ce01580ab004e4e4c01180070e9e0d8439586b705e20bb417b80070ea64e4c35b803325024b92019d281007d00ae003802b0e76008c055802727261adc17682f10e8600cc033c74500d500ce9c9836d124245243038187038d00ae05580272726008c00380110e9e1d4c39586b7009615642ae8113084e02340158975246d009e01180ab000e00440138033059e0d840ee8eef1fbe22743a782db06b21cec11186250486018c030805d00be069435b4033800e0b34055836d00ce1d143a18023000e009c39d873f0e5600447778fdf037a13ec3d1806b1312175404392351f9601b49ce805b00660bbc045406b80221adc178939d0bc2071a033c0070156009c1b6872b0ea6019c484802300d602ca019c05b171607b401940b3802205fc2ad89bf0166021c7ef83d905a101ae260806a8167156c4df84cd1f31019e055836d0e56009c01180070d6e0bc417682f72502001c3a992e5007f00441c281250df626f43f7855b2006013c14386a2804f008c0558007004e0d8444e874f0e760af4291836106b2088c30382cf0e9e452416d87550cb60044033890912f63e644d8869108a201c402e806d07864e741de87db28be168402d8bab0202445c01f808b01e5019e00886b705e2019c9ce408b910e00cc0f38ec8806704b44438969006501ae7d8837a804f02ac1b6872b0046001c008806b0e7e1cec3a18745004e0bc49ce806d0bc222e40e3402781560db403587430e761cfc3958023000e004435b89891f32021c2ea8fcb1236017403684490c2e4e8c0458557073e11d416883e50d86132c0138ced0449022e2c384f705a208940cf832680d702ac1b6872b0046001c3a985590aba109c32e83950a7e3e6426486b705e2045402f8975070a019e59781c68047001c011806b0096022c05983610e9e019c2a7941f098502ce01181c3000d01ae003806b06c2070c011406b804602ac1b689130eaa1d3c03383510cb6153c08284eb012620fc34287a30d0e261c4b99235205209ac50c8a1d1452289c0c488348047001c01192a1057a094c0338361179205ea033c0ab000e00441b6874f0e7624d2011c0070022098c1b0872b00ce1d4c081800704c60d84395801100ce1d4c0558023289e258c0b64023800e098c1b0872b015623ec15e80070022019c3a9819d02da008ca34855d022614ec1ca84550cba0244251822505a603f493a8261025a030c4698a772752092c34588d101a20a64122821b032602cc70788dd00d5092e53b85bd27662632061c45511f6010c347868908ca1264061840b0532092c1e081ef07e223d43ad90d50165040e0818112833b041429c819d0ca1098e055836d000e1d3c39d852304a714e48fa424f8dea3bca121c50712da) (ReplayFast.packedGroup 6 0x237c02e801b00c22f840d2cfcb115e0b0415485da803f017c02e801f00c2018c69b81a5244a2682026c051009a1d047ba407981161ada035c233009e012c87483e500d601e402f805d00c2018c9d088b30c862764464423387ca01ac03c805f00ba018403193a111b622ec471864d046622cc1c083a7115d08ce0da88c880d71d24026823300d501e6475805d00be062c3a580788807191c49443ff906615921fdcfbb0e610e0610982b30cbe443204cc38101310fbe2a988c483771bd41bf83ee813302643f081ba87ef06cc934852887e3116492943ef85aa435a095c051009604ac2ab43eba71a217c06043e580a2013c32c924087bb194c36e43d995222a3c50c8b4315150ef630f8bc325b214121d2c6470c420aa4105938d041e217c22b41498cde2db43a9413986ea0cec1ea83910a82161c06b83a520620524451889f114e1ea43e4876317b6282c93c8a0302710e9606b872f0e2a50941c28a25136e49e441e8a09077a02aa0a4c54101ae0cec2c383750e5e1c5481888a3113e229c3d487c90ec62f6c1d29279284a20f41c289f3045602ac0a48c5c874b0dd42a080d72062229c3b188a30f52227c3e48bdb0c8e1cbc19d83d902ae17ec3be8a11074a27d21ecc587084214fc7d685770e6e13241b386b71406093412080a1070a0b5c3e7439186ea2abc55686e52062228444f88a70f761f243b18365140249e44768a3707220b1436682e722810f560b082f314fe29f4372864725d61df41058a3124f227ea1e3c1ed03e219da1e1c1890f450f061048392877b072c43f43b9831e01e21b2c37506c9088e111906e8247305409143b787f24a521dac3f9027e1da21d5c2ed03850a8610482a109510ea62b98ebc874305849aa42bf8d1e0afa00ac54900290e7e2e785cb181d04ee09d833107210e5e1f684350fc60faa1cac4b703f10e4e31082a9069b1ea4418834c871f187c282410d883218ac086888d23050dee32287b686cb083c154908d10b90d4625d8776869f1bb481e84bd08050d36204834b8346079210cc219185a2e042e98b8284332df43e88b7a842b086410a4347a6520ffa005c0c908b2002a15ad1f50569072631a81c88673096c23190c2865f12dc59643158c9619c2188c2a70ffd0a5e753941f1e2507ee864932680df01bc0fd8c0a851f0a3c14b402382c2296a006c02300190a2e011828a80d7008c0354079804601e2184c023107d0bd6011895485df008c89e408980460222175c02317f10b8e011897a8477008c11d42db80461a12169c02312b90b4601184a28573008c32042b5804624da157c02327450a660118e628473008c11c423d804608f214bc0230fbd0a1e01187cc828b008c0a241cf8046073a140c0230a6509ee0118c108303008c0c041bd804606f213cc023076909de0118534824b008c09240578046015a088c023022109be011906284db008c3fd409d80460272135c02327e906ee01181ba84c7008c94f419b8046066a12ec0231689096e0118afe84b3008c41d4253804640d2125c02327e509160118522810f008c0434243804649d2112c0232739088e01184fc81ff008c07f421b80463eaa100c023254107e6011826e83cf008c91041dd804640120eac0231fbd07260118ff0838f008c30b41c380461b0a0dbcad9035b06b423e8a80835b2a4c87a8a80834f14bc514419f805e29220cec011059e26d20c3c87b072505ee01192fc82f3197c54c41538232046c014807507810526106820913ed050e2978a7a8273289c0d68a40826b2b6c54a850d154904b6555852f1439044e0b08794820b191c61d92b882070dd452741019802324207cc6450f1903d66008a4a81e72a8488d8a7e81db300454840e394d611ec53f40df9496143452640d78dca1bb455040d18da22e8a067c02309b902ee05d8a328187085c22840b388ee129a055c6b504f5020e819908b0d26105c34e832f0a59015634f827880870b3c0db403382661baa015c3ef0b81008e015802304b60eb40218dc5015600cc2ba89188067096c01180331a12020c02a80231a9e096c1d685891b56245417b936116c63112041cdc10046096c69f84d30106015621a857f1b7900ce01180df0066038a021c25b075a02ac02a8919008502ae2be80228087162c2c485df0cde158412d8dc107ea00cc68480551b7a10d406784931012162c2c485df0066096c6e083f5004600dc02192971a9e03d46a6876b1b56245417b8d9903d235ca021cdc104b634fc05584d30272010a02ac57f0045010e2c585890bbe1d2c2b08c27184a30a461586c90c461c8444a885300860f2c4e287490291010e6e0802304b636e41cb83b909c2050c63f403381ae348c0218dc10046037c69f813904b6134c2fc8d552432089c1fa866f0ac2060c01b8dab04da09346c580551ae61d240f38149219a03b43da86e505c6254a011c0230057004c6d54023805602cc2b78c6500660144027804d0b1637146bd8db918fe008a059c02b0ae2096c1d6891900a201346328c7f018500ae2b9857100561d2c0d3825b075a24642c585890bbe36f46e280e3016610d43af8d088167162c2c4870b188630b4624402b8ae200aa041c5890b16334a015c57301060344038807504b60eb448c80f3062a02cc01540d18d661afc35c858b0b1a1ab46599116810703e46dc8dbd04b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ca4136407d83721dc416b81d326a10036006807c81cf017c87a8a3081b319bc1c88a4e816b0dd452c407d8142093400f87ef05ae19b203bc3050b89009e0138b7100ee2db438a826306c626cc31f841d01460ae433180a1014a0934599866f0e5201f41df93512056452c039818b020901f64d983630142029431f8715083a028c15c866304c60e1433785df0d2e3d8c10c82a706ee3c8a03bc495136649e43378543277202d435886a90142028c20e871504c6085c1ad82651d4e05ac91280fd00ee2eeca03807c816b4ee435886a9265218fc2a1927902da15dc49693450ffa02ba013d27901ce18fc0138363042e0b541ad8e5103fa02d494c9377134102d601383631e66085c07383290c7e150c4e38a6f142a1e8c321818912a5009e07383290c7e1c540138201016a28bc26d8a46816b19ac14c82b11f8a02d2013c0e7268a18fc01382130cd6066c0b680d90d6d02d633580b481b3053c7ee831701b23f1440d4027870a009c7889106820b0e1443b40ff8426066a073c0e724f228ba073c2df01ce0d8c10b82dd14c2043c730832b14d5039e5378a6b148e2da453040c386160022058d20103424064486909d263e0c8c3468128815f0c8c1908305070a084c13e82568133017c04c80631529027e1b193b88133017c530801101321d1c54a409980264ee202fc66f0e5e017c3a9408b94661054545405f94c2017402f808b13fa49e4519408b8c7a0e94525405f952229849a1866f0e2a0cac366932707ce229c2e78763178e0a9c15489fd14962864546826302710176337863d104e017402f8a9114660cac0fd837107b214bc0ad8146810b0dc41bb9191228a2b8202fc05d054e0aa40428b0b00be2d7a042c63d104e01e637282a9053a27f45458a3320920cac202405d8602247499483010c7a209c4fe807900ba220c5488a19146614bc19586cd129e2a3202ec63d104e4ca4323830113fa01e431086db0f5220c41c980c1205a079410385c908ee068c991915d045e02544d99289084601745af837d262d017606085c90c422bc402e40798c8e0f041bb88a3264e2a42035c125150d01a632383ea80c71d1c003406189ce1c1c08e8329049d017e1b18f3280bb286493d8a8c801b003410a4043801a010a028c00d075d013e006821e809b0034324404b801a189a020c00d0bd100b600685e2803f0034016401d801a1c5c3a1873b048a18cc324801d25761d14008865b003e40040208358803f003412282cf0022088410e80c30746132c0ee80ff066e0cd4058849f003e01c407387db07890106184824328d5007600682450cb61c5c00e819c803f26c4949401d898a006e135816a801b01a400d87a300d6237c465800d02fe4eec026873f090e11fc45e88c50aa204aa00dc571008201a4035805f00ba018403188df119643fc2a293a1003623ac339889f0eba476c464401b808243fc00e8093003605a402f805d031600342a188c500d6237c02f801d003e260445e847b12563d5c1b08116808301a4035805f00ba0184031804b11be22a446593a112f215142a580408097013c46288c90a86233403588df0c8e01a4465804b0de222f2025c069119601ac46f800d00a2012c40088e311b6173c2ca404f80d2232c03588df0e5e014402784550abe238c39e88a31142214c411884111b6232403c81a91f62172435a85c480f301a4465806b11be003445e847b009901a6035805f00ba0184031806911be01e49d08085118a150446688c921ea4174452873d11c502162a3806880f31524034c00d00d6017c02e8051003a006c025806100c601a44bc854f0bce01e40b888df11c6236c46688bb0b9e058449183ee80f306ec034c06b0ea5003602f805d0ae60654006806b0ae6021431e806900ba018c259841d0e2a007400d84690a9a05ac045892d05721ada034c57300d6021402e806309661074006863d00f20a0445988df00be018403493a10b521e8a03cc8cb00d6237c02f806100ba018c03493a10ce6227c82a800d010a18f4259841d031a1c5400e801b02d222ec1d088cd1f5a11a415c807880d3026403488cc81330034035805d00c61d1c2a884b280d3006c00e852b02d6232c02f805d00d206340098115125901a64bc88db00d6237c23b854b118a106403488e28083236c46288cd015e06ec45d400d8ae601ac46f806b00ba018c25980410132003423b805f009e012c03088eb274222ec30e86470962251c35088b2813301ac2a8855311be23ac45d88cd1196187496583a0808301ac042805d00c612cc23b80410132199c46f88eb116609bc18a88ae808301ac3a8400d80d6237c2b9805f00c2017403184b3008243fc2a893a1003a006c0b48353010a0dc42348c3d001a227c31e86390eba23ac87d88d48083017c02e818b0116006c35b93c100ba24b47e88e53014a027c0c2836d048201ac02780410096041414a88df117623ac13888b2820b0dc4035805f00ba018403188df11d604149d04185830a01ac46f805d0036018493c81a4830b027c035805f00ba007400d8063022e24b446f83670d6e34dc052843d17560a9c45987e90ae612ca04fc47700d6017c02e801d00c208cc08b88b7030a027c3ab82c0813f1d5c04f418580d6237c475927d0c3a2254418818523fe22ca04fc06b11be017400d8fcb115e0aa404f423380d6) (ReplayFast.packedGroup 6 0x2dc05180370c0a181c09082830bb6000c4d18743001e09dc02b853f09e2157a007c95703da0a0c0669281015e01144d683f90e56008401980b1006a0ed43d080f913a602f405f801105da01c4012807b001e04aa03dc1d5270100ce302860105ee08f41b7402183da04c402287850e060442001c11d016e0a0c2ed81ed019a028c94080af026203c406e912501720984146802501b200844d680030256097c9f484e10b5a0742001c033001e000c3cf4021823a028c4ab9281015e02dc06e80b900f6008414180cd0bb604c40788045120e053408b82f7023e04a405841218a8e11c408e911901464a04057846b1346152c2a184550256048427185711359048608e80a3250202bc09880f1016e0dc41f68aa5152e04843c287f1274e0f5c1cc839b22ce419a095cef102ee382a094c1e9006a1e043c2877321220fa416d84af086208dc088c38d1bd103e6130828d11b2036201bc0b70e8604744ab80b7006e0a3c9f04037823a446407c80b70506176c0f680cd0146255c9408907134615c401b811106460a344e980bd0022049e036822482231ac4176826c806f1ad44d683f9015e0c6c37c86fb01b2157c29f8f7d022200dc01a80310e3a02c46938e08822304c407881e3013e25a207cc11d12ae241c05b87430516073c1a4838481cb05349d840c7902e2ab205bc0a32502031c05b80a3023a21d407c89ad0222446407283891bd104460fb924481f302dc06380a301f20bc44c740f9816e031c08e895710ea03e42ed8387223103e60fa827f169a092408840e5814602dc063811d2232039405780f10b621dfc0988045076e268c06e80f903ea09fc15f40f9823a21da072c1e903da02c41e885da818f028c6018906816f028c60180a3016e241c178911905ee02c40f480d905be4a0405780f101f216c495983890f0e10043d0879903be06cc07285ad0b224dbc77c40b781461ff405b814b063902de05187fd022e02dc91e831c816f028c010811d120e1ff405c80b70cd60c7406391ff10ca0a4a08ecc03014503ee4fb8161140103e60518e0702ee300c77440d981f63b2a058cec902ee37b2057cddb02ee3a22052c0231561028e8a686b680170fb4005409f81e2011406993bc812f17243d7408b8dca1b3419582c5050a0b9c3be40858d9a0dd419583e6808741d402140798c36262a037c58120f221542bd86fd0edd005e8ff8157002d018e25d86d880bf12ec04b4041839a1e840b9403b807600f63a583b880772a3c01d836310d601042c8803b001a00f431f83630eae017610b8e51253201bc0e24041807600f41b182272652203c5d78c87190a1ac4195808500f207ea01ed279007727ac0318a95007a00ec020866f0c6e1b6c02582bb06221d4c02e82971726176c6a791f080970b548ff837d0a5e507c0a8807320c24df418e9169063d0106642808b140900f601d8a8704aa2814643805f082e2f046388c850dca0aa4310859f06e24c9c49888a30b922f7c41891e3156e315a01dc03b152a00f43a38a88807b15843378753150e27f42b0803d0132004c20b82a9256a055c298882b106219ec2e98a90807b0aa401e864b0412026430d85810e22105c9a68a1e807b0aa45af85d3082a2cd40088361059e026420b803d0cf62d5c43086f3037a012c82a832e80772a1c01d804080fb28642978a8c80ef1074140403b8c8e2a445db85d3114620c49618a610c7a00ea020c6470c362a1c54886e50d92174c48e8cf525b608b4431886110be1fac4118f850b2e240c33983f5027e146c4108799008207a4323861b0b221604388805f0656105c42b8199011606ba020c361059e1e0a01dc4310c361604323870f0dca2edc36485d3191209d4451889f17d2143c28c8517075a4394429883120aa0f1c2cb8675156a08b423b848b0fca03e401d8413083611343ea9393130626544a2899e807721142968229097e23fc3ea40278d8e4bd48c1400d886205245b89279001a1bec2a0802706c6085c3ab809f06024a6416e8ea70ae21abc92b803b024e1f9c3de805e804f10c40138b71001a15040a4866f00822abc1ea8a58808310c4337873d01b2227c82a805f07aa43d4524400d8292035c0948b710c7e00342b983b2801b2dc409480a50cde10c4013807d001a0524323863f0082059403b86f914aa15cc1cf87311832228c45083ad21ca214c411887300be318c0d486cf17f501de38a812908422dc403e866f0862009c0208029001a059416c80fd00ee1ca41214077a4f218fc9dc86a90ae602bc5dd922480830284051800d24f218fc0b48363042e056c16a8f33013e094c33685730d5230640588347209249c403b400d884218fc7d88fad00821324263800d0939029603e8b710252108493c84310292009c337863f0676161c24e8375014a055c7d88fad0082132400640a58c8e10c481788a1113e208c3e49141148202942e988f714061efc59d40a580be06a451a407d96e204a421092790862052432380270cde18fc38a86db06024ca42c385731302306408e80a1049a029410082f5077e0144815800d00fa17242dd84c90a7e09e40ab86e30df21cc4336889f05221f241b8812b1482450452c412b8c8e1cc4450882302562f0c02f81a9171d04ae3238731113e1f24450882306820b1451a81a9013104a621880270abd04761209292822b)) (q (ReplayFast.packedGroup 6 0x949088093228a443c11c836e804b47ac0398f9e803f15dc01891ff004a1cfc1bf8031043a0a6c8148571003e1d2438b80710bc202440aa80fd014e014a048c02506fe1cfc01890290e9201c42f0871701ee0244053c0930471024600f8f3880e3007c2a480a68063007c048837f0e9202a405d80711fd200c415d85d9048e3ce205dc01f1dbd02a639d801f01220dfc3a487470e2e0d5c3588b8b05de01c69008876804b007c1bf872f0ac203342b885730a96152464c884d227e02fc05e90b7004a01c49c0807f0ba202a405d40cda3fe152400f854b020e44c205dce9b1d0a3b647768edd09c6270a054c1771169007e04887490e8e48f416a8afb003e02f48989148803f02443a382d506fe0d5c04887490176427c1bf873f205215142a485730e8e2bec16a86f5247a2eec7c481f701523e7c0ec801e815302a49e9844a815302a4066401f8dea1c5c8b7916b12fa166c2ce826b02f6090c1d1801e819b1d2439780cd00fe2982066c1eb0b6502ee2a285490e921d1c0488afb05aa1bd491e837f042e0d743e0858501760a74900852f0e921d1c397807f150e03340808bb118ea06c462c40bb8a922eec3a4874715f60b541bf821706ba151475383df0dea3e2491e91310a7a1cbc19283130b5a25f42e4807f01b601f405d87a681b71d2441b40cd8e5e01fc3a48747151a1e9c1bd80ec81970b3c36a4091819a0dfc008873b0a92151406d873b048a12dc0088717048615142b981570122088400f83a311e2032a06dc2b5200103661bf94410a92004439d8545056903361bf91b525761d241679149057607ac5d582f11e29032e3a487470e5e1e9c076807f14c21b1c3d58a86817300441d540b78b920e7c4f340b1a4f224b43af8906811b1b942b084bb059201242d286cb05960d441ff8389011902be0c49181111e481a052c5d31295018e052874b014a02bc59983ad13660254047872f0a5602c4031816d00ee00341b3843f0aee24b203bca5716d22a3a031c08f014a02bc4d9809516660eb4058863d0dca01dc05b8a250c5a22844088063151d02de052863d015e01dc04789b3012a2ccc1d680b106561cbc006822b057607ec1bb843f1092397a058c63d0dca1cbc51f8647001a27d410782a9145a33d403b8a3b14224ca431683c1114502be04780a50e9610c40578a31147e299444f905501cd02be047852b07aa02bc532889f20aa43d4525852b007502be31e872f14fa292400689fb082a0adc53c8a170db6012a052c08f014a06b4052808f0dca1cbc017920712a2056436388931462292450b882306562f0c2e480af14fa197c5c682b3167902be4a78142814b023c397841d0a8e029401783d302b2293450d827b0e99029604786e50e5e290c551832b0d2a296c3a6841d0cba18cc04e81c914522224506408f800e023c56c809f87a62a844a8854714fd023e520852b152212ec04789b914b202d4207408f811e001c397809f0e960034569409f811e2a4425d8007148214ac505809f012a26cc53f8653221220ac414883110221b641d68bc508961ee4569409f94822a44087809f1cde10fc702409f8e5e028c21f809f1366157a051ca0b14822a440878dd90e962b4c1548e5f05764fe48ff409f8d761ca40f3408f94822a440878715000e14ac535874b15a6139455086fb011e026c50588670552524408a8438813718fc3ab836306020172047c52b1372296422d8846811b08c40c34089a55e458a03dc0fb0552031a02cd0a70709015e0858a5c80a70c647d1404d809a0912023cac5065628ea022d077223d010634382e2806f1ce416840338d922b52018c18310ed00ae32f84068043461c044400f9aae45344ab8dad125e35ac38d871500a6431c01040038002080438b87190062000c2bb8558800700049c9800f048e08046c68003005636d2018c00124ca003c2a3801280570e2c6b5400f800236b410040038002003c0014029825e027a010c2f113363632007c3712726089c100922f12661c6c38b871904c20a3440180a51afa36b461c836b1aea0b7c2218b6107ed000e0008d57040100060518c030006028c74f8907001e0bc47578021000200a41c685da805309fc85b40018042000c0518907001e0bc475782f71d4207a474f8d57250200047608057071a3aac06d81f504fe1be49bf40218006028c483800f05e23abc17b8ea105be378474f8d5725023a0c09780451d460084760805700521154015846b1d7900ae01583ed07e63ae475b84f501c900ae0f480cb0062016402387f70312026c2464029832e3a0c0f48e9f019604bc022802b1d7a00a41f683f31d723adc27a916e8057355c2068579030100867418ea303d2378474f80cb025e0114018800100563af406e912504c214a43cd87c30eb60ccc1f4851301724494012808f011a0082015c19703d20fe4014c04109da098485b8eaa8003378474f80cb1d06115400084711d71003e0518203001d00860228d57030215840158eb927860f8427088150b721db40e383f508823ada007c0a30232000c0078eb7277e028c0148d57004211cc08d815300ea4a4c22e40218066028a007c003277e3af474f800f1d82158c0518de101964a047418021006717dc05c402188aa11c475c84e3072d003e48385710025000e051811d120e245408e89070026047488c8957120e) (ReplayFast.packedGroup 6 0x281c2e781a913fd00de41e8665284a132401b8427009d014e07d91cf00a617242e7927b1635017e1ba9327113e1f2482a812501f60d0c2fe805f1401012e0258375264e227c3e49055114620c40009279008e0264089838f150e150c580404b800249e402385c90b9e49ec5844001809601a4025872b0dca007c3238077001a024c19586cd01160dc41ba83770d2e291c109861f01220ef496d8a49053a21e40cd893302da0002048c5c90b9e0242045c6cd0656191c99381fb07ce228415385c90b9e1eec04580908127007c03b800d00961cac05193270126228c44f8a2d147628bc41890550f922d0c1e68113142228c407f8a3681470dd4516409380ee007c006804b0e561ca499388a31142227c408882320aa1f245168a2f0be6044c51b80931462153451982c71469024e30f883104e60e3c50885c90b9e49ec51e407780960d9a039ca050ba627d404289f680971ca4023874b13422824025837713ea27cc19586cd0a5e281c2e78be880971ca43958a090dca4c9c450882300e628144fa832b178607ec2e482a72056012c4f94073a64e229c3b188a11046228c42990e50dca1b2430d85d3257a4a8c3eb813b1786165c14e82ad07f213b41288163160a2bba031c6c90d9a2f52023c2270dca1d2c00f804700c601cc15d8a2511121e441948183020901ce03180470e96295c03b804700c61d2c4b280730dca2a3c53e8653205e228444f88190f9221740638157024a42fc54f844f159501de02380630e9625940498a8f014601dc42e40a38f9642d441188a720ce2b2c93d90730b9206a454f409380c6011c3a58a5680ef150c063407380c6011c034c74b00ee28fa031c0470e96018c034852f159501a65128069056e28fa034c2d5044e1b9412a882706c2167c30086190c7a01a403688a30a121ea42e48073189219f45c040738df2170c0ff80c280db1b943168a2480d3089c5bd8cdd10fe1be40e581ff0b8e170c10282fc80c70b5402382270dca1d2c3268063057608fc12a882706c2167c30c863d06e240bc45187a90b5a177c0348c2d043219f462140699e3e142414f8b7a80c7011c113874b04ce018c2e48c2d15863ccc395872904ce1d2c815804ba64647fc10e837d1e66012c067816500d220e48b0406980da48f42db40638c9a28fc1958970808f089c3a582a90c42011c994806301260dc41bb807326520d8416a86db0c8e1b9438a80a31422288c19586cd0df24b6c10d85c920564c8c03482aa81474ca41b086db0c6e1b9410e852f009628f4067819b06562a7453d911b0806228423d882309be0262049c6e506c218841548647264e24c40fd88a30b9e0cac1e08075947a14bc5084063808e4ca431082a90c8e1b9403a93271262228c2e485cf00c60f04105809193ce284a03ac6210552191c372837506ee284c03a809114aa49ec51685c90f8d024637285cf15e2218c4118bc3145901d61bb837514260dc402386db0c420aa438a807114aa01ce578885f1f0a1cf2038c2cd107a06440ed8069844602aa023c2a90c8e1b9402382cd00e201cc5a186c90ba64af405280c100d20dc41948863142612048118823288a068c52a86690382072c196407380e2188415486470dca01cc60693271262228c44f88a70b9e20c43e48763205a11dc1b287a90c422fac05b8a5514261be41508ba9012a4a22039c43314a501c63a580470552089c13382bb06c23c72023c071008e10545a185d314220304297885f25da28f2023c6210552191c37280731476011c29786cd11e64b6a038c2a900e2011c529837503f501ce51d82b7144101c620a85d300d228b2031c621069901664f5800680a71cf445188a11062208c0608b1080631d3400f8754804b00c456c802514d618f4337801f15b6003450582a9074a29640298ce71e39014e0188ad9004a29ac31e801f001a2b6c50583a514b2209c0318aaf293a0eb42a080d714820aa4310864700a603cc451840321ca1ea441884771f362604562809516ca0792029c63d104e26cc04a843f014500960188ad90cde007c56d8431004a282c43382a910d210cca488a7f14b21cac1b0808f17262abc6fb842705020aea012c03115b2007c56d805324f2023c0128aae80a710c40188ad9003e2b6c32388a3113e20c43e4805324f218fc0388a41011e296405a9391067e2abc8a08a27040e17f40ab819b000629fc071838f156e10dc479829d0cca01642b4405390621ea430f843100622b6400f8adb0c8e282c433805305522b14117834b292101c693c8363042e290416e8a91021e39ba029c8310f52014c218801f15b6191c5058867055241141178bd90b26168a029c01f15b61fe47c2864700a62a8407986f10a862aba029c01f15b61fe47c290770a8e29fc7d78541155d00c6337801f14c500962a1854101e5007e397807f002a1d243a3801f0aee1d0c2a2816d004a3ad47598e9f06d60e2c1c48eab1d5e210c19a92450d6d00960b08a86803f1cbc00a87490e8e03d200ac5450e8e0dfc00f83290a9223e416a87490e2e0094330857700620d5c07e91eb1d4e49b40498075002a0d540e3916b0c760dba018c71711f24a0416a86f500224aec29382af00da00c41ae91870d6d00c637a82b4804b1d1c1bf801f065215240d588f905aa1bd438b873f004a032c0f980d92291009616a835701fa))) (q (q (ReplayFast.packedGroup 6 0x28743728b6924f61a0c0c882f9180a28dc2e48689155200ac16185eb00e61e0a017c3d3005e0014526400f950e00bc525400d93fa02844ff800d141e003c01980a30c5227e2019c00d141e003c36880a113fe12f43d28a050e422254449888d21ca204440c882320ee43d450586e90a1a0d141ed815d09be134401983b1026e03bc02a40a38c72282c05089ff0dd21434903889310462bf47c6801113e902860068a0f001e154c4fd8a0b240e43744fe400d801a28041e989ff12a227ec505920702b222347c289f320e642a4503400d801a02844f9400d8e5e00343d18a0b0dca1b1c01880a313ee161c1ba82f9058a27d409280a52936281a052c37514161b943268c0513f9028e0b3852f013a281c30c8c7c8143282c37289d913f900362b0800d141e02842a689fb0422282a050ca0f0142281c854889f0eba476c4fe40a1941e27fc37c86591416010c0af89fc801f2804050800f0ac2063c03990b88143003c05082df007a15840c790b88143003c2b083c313ea0044167828713fe46344fe409b816a305a04cc7230e4a1a4c8bf40938caa024c34c888d0d261c8a04bc2cd0e2e00444568145064d00ce87d91510065024e10683790caa1cca048d0550eba0782021c6e5112622848bf938e80470b3c02140018002008a047c001036d022e0008ae6811300044a140878002244a042c00106ad020e0008b8681030004855407b800223a203bc00111c900c6000803080e700041b6406d80022a8a034c0011501018e0008a2880bb000456c405b80022ac202cc0011525015e0008adc809f000452d404780022b3a020c001148500ee0008a6c80730004506402580022b1a009c00106d5003e00f87a280170c340a082fe800b15042a4800b001e00140b68b6d002625448ed888d1f0a3144010d0a90259003e0008a95150e2544549400b80021504002816d0e72055c2a38a75004a2a02002c001000a15cc2bb85710a92151c2a085610006388c77a8ef71d3e0fe40058e890a023bc422c8a7500762a02005c0050aee15cc77a85711dee0fe40018e2301923a7c2a084e10ac204cc01c89c2800b000400185730aee15c42a485470a8213842b08021000a1404940800b0e021fd4440800f1c32391422c84d5099e29d45408a83091e3e52007c00102ea385c22c8a75150246743ba400589c215c42bb85730042003c00185410082001476089d11eb205d40238e7d09fe13e448a80b91e8610fc12382348083003c7418e9102ee05d46ed8e3d122a3a341c68e8b01c2091c62d80410bc100164c280d30ac20014027803998d2000403f83f90ac2201c40e80570a39001600083f901a615840788005138600e43c287f300fe015e075866f09221ec41088ab08043003c00183a91eea38cc4d1805b1eae04f40629281122a3a4c7a080050f0a1de49bc8261071a0084797404f9d823a0c1fc813d0245011e71a8e9507e23dca005c00309c21404940870100b60fb402381751cfa002c70b404787da3b0470c800b827a146c005881e807b00041b7400f8e72003a010cc4d01c2091c34080208077032422c80810eea2a0c3bd808309d100962a485470a4a009482089492152417444b91b110b243ec01e803b14622994047403b80220b3c0ea803a807b151c53c8a65158900ee2448a070fb22822012ca83083214c482e88972362216487d8a45141e122456440138002150455885471502152456e8a9321ea417445290a9159e0bcc62881a714b500363a88001801a013c0008058801b0174027816d001a004c023803b007a015c2f0802500221c5439d82248077009401e805708ce0bec5c8400d807a003401d80131be64eb401280110e2a1cec39f812700c500ee02b803d009e00ec03d878a80c7015c38a80ad1f9618f4043405f8dce1eb202ec001031d015e93c802480a7142c2b34051824a001a027c04f00270004009404f804a0044000804f0a7207e45b7404f8002063c0128011277202c2025c6150c1610b421581d700a2231c26481c2808f00f4006403b80021e8a01bc69700ad00d6832809723c500960008006801b1d4c000c001001301fc00f8a94800300043a5802515a5000601b832b0e960004006880f0d624ca4004927900c618fc3728069008e1d5c10b839d05ba3ccc02e929900760dc403692571142229c050893f0f76208c3b1816b0e0a1c1c18384df01d20ff45e38a25021e0a941518e3905d200d443e4047801a000401b874b001249e40348f3300da22844118a8f0656137c2a08a9e806f1d2c0069279001228fa006c74b008e2824004c0012652011c006803706ea4c9c45190e5140a174c36489270b2e068c1f18329067600240394037801a0dd4000932924f218fc01b821323ca012c0428a3a809717242e7927b17a62da46404037803e0004006837506760e147a6400d800200dc40786b10c7e49e4994801f001a012c7998217073a0dc404d91e5264e150c4518831009e2cec5d38bcb1739013e99388a70ec62f1c1538a2080971b1452986e51686186c2e98a130426479405189670656022201bc0012652011c5028b4313e63ccc4fb4001808e1cac0009279104e27dc000874b24f2011c504801f00021d2c395882724f200dc15d838506ea08ac791403786ea4c9c44f90551142208c000872b104e49e402387150096017c0298587006e) (ReplayFast.packedGroup 6 0x49402d8059004602343d1402380020104001812500b6015c2a3808e8003000403188a70ec6015c1bb800300ba2e84002808080030004027871b1142208c02e805706fa00940208023016a1f4c05d40258002013c8ff81570e36227c82a80030df6004409282450486016ca0f84b7005a39cc01d40238002013c79982df0079002e000804f114620c402b800b0a5e022401180688017015c031837700c6228c418800b0006015c012803901161884014867900aa11fc3d18541006500960318001009e229c3b1805700ba0a9c5a1802509122f1c020402980064e1c01a80888003000419d800f00ad006e109801a8003015c0008003024a010402e86e500161df200dc7190152029405980b1013a02d40499265037e012c18780b88003000c000805b00360142000c33b0001006e001854100b5002e00180570caa194c326806300aa41cc023400380b2015c001864d008e1954031927b0b92002c0ab91ff009e01b402e81a910f63e1405e400380da015c02e800300aa446c450801b008e02dc02c401b80ae01b400180552236228440c807500b9000e005806d00ae01743728077000600ec02c850d0036150c3d1903d07f63ea445084831032208c29084df035207c4014401b800600ec02b806d0de2016a001c06b0006150c01f400380da017402c850d083a002c0ab805700b60d3c1e580950146000c23a400b8016013c05f889f0f92015c00d83752281006e05f88a1104601b402e8041003601b405f88a11046002c03c8047009e227c3e4805d00ae17242e68025236e00e41ba885c80f3013c02b805d0dca01640d485c924f62fc4031402385aa2284411805700ba1b940448bc3008212241af80788017002c02b80470c9a01b402e802300620ee2011c0c100ad006e0d48058801702fc061852f00c6015c38d883d00221be416a88a70ec60174372801b007221fc22f8889053e072c0c1832901560c8c0059281055e021c5978baa8037004437c871b17c2090c011809f013a006a061c0570a5e018c32a80bf1142208c036805d00823e3c3d1803101831bfc02d40bf80ae017437280bd009e42a439880470caa14bc03140bd80ae317c02e407980f20092019c08f00b500c60198030805b00b401840bb82f200c205cc3bb0061007600e8030816f145401840b5867200c2059d0c1006102c61698030811319bc04440ad879200c2054c25b0061029e1258030814b197c01840a38cba00c2050c65b0061027e32c8030813b18d4018409b8c5e00c204cc2b30061025624b803081271a440184007803e001a011c35f004501c60088070805f00bc02e4085879e0152016c02d04f5020e42c900d10b5015e0358056801b003401c407f8cde00c2017c07f15b62a4401791db111a3e142a180f280ff006456d4033803e00cc0418a948067150c2a080550cde024c03680850c3217bc315862300fe00ca049c0550cde446c451889f10a61d7404a809900fe024c031409980aa18643178085004a018c488852f008d025604a80552236228440c80590a1a145419e8046812b098402a911b113e1d743378093810a2d0487d85ef006700343728093113e1d748ed88a70ec6228c4028033150a2a2c50c848906ee28cc1348bc68127446c3168a1a810b0154363801f0e4222347c28a6516d901fe0b3809c80fb007c0108ab280eb0f3c5aa805880d7007c1dc4069818200e202aca7100aa29fc02487a300d200dc44b87610786159a02ac06900aa29f430e806b003e2a0c409807506ee285c297864314e21b448bd407580aa007c541806914fa006403a406b80d6007c541406b949201a41ba806b14ea01f451882e1003229ca03ec05514fa01a4092807594e61bb40688a7080d7067c034405594e229fc03480550942297c03a8a730dd2226c035862f14f101d6034874900322a0a02aca7100fe0154538806914fe1b1c00c86e514e62bcc53a87190d021a1c0358a5f04ba10841038b95053a025411d800d0c561d9c8c1406b8a1a01a444d8b3914f2224c4118afd1f1a00445184055803e2a0c538806914fe006453985610ae21b940348af314ea01542e4898d0a1a19bc46188bf00d6297c59c8f311eea224c0f780b301aa208c870833109bd01ae03482eb13b2285a02ac50d134a01a200cc0210a82008400c8037111a225c7c2878f024a0f0c02a815702fa42a4628807d021e01d202ac2d5024a47fc2a6808506e241c46288a16806f476c9038a9080331e8c01b889f0eba024c8ed8a4b003201aa01bc7a30136015401b8099111a3ef461f8a4f12a2292201bc7a320e600da04dc09f06ea026c2a68a4881371cbc532809a813f41c404f854d149204945188b6914fd027e2a68a7081271d748ed8a4b14660dd41b4405580aa2a1c0818aab20d2476a02ac0910032227c57640378e5e00dc02a8a4f0126287202ac091129900ce06b803315962a3c4ec852f144900ce06b8211006602bc3d1802100aa22347c2862d0a8629ec2978a1680ab2d048ed800d04b229c2019c0d7150a276450d852f1539008601786c70dca003c3918159111a3e14015802107a61c7c542402b805600143d1402f955e00ac04f87a280571cbc2b0803e801f003c397803f00b6013c1ba816f000a01b2007c72f006200fc0b6800f0da2476c449888d00063e14017810320ce293c0da8aaf1556)) (q (ReplayFast.packedGroup 5 0x10a003c007000600040358a5d003200443d18003000e29640358a5d149a004e525800300022bcc527804310322d5405b8a550a860212008c0010006001c52c806b14ba00ac0578a4c801f0064526400b949643d42a98054800f0ee4003800100420022003c007002a00c40174007859e00440c783c3007e0a1c15e81931ded001600f8a5c80070ee4001833b001e0022001c001000e1e8c1e18003001a002c1b980170026049401b88970ec2001450d80531431004e003818f0f460cec00990b8802f001c01f400b800e0f0c0c78b0d007d001e000801f005e150c00480550ca61b9434c40058dea0e0c04c801a8007001401f8001000a1e8c105862b000e000c5488b41112a224c44c881910461d8c00b800b1431005e0fc84b700022a443638717070601c454686e7002e064c0308a84802f154c2a7805511de2a1a001c001000a1e8c8ed88990ec6002c113833b00e6001c38b8227002e01fc0018a27070601c200bc0011b5200148ed88931046204436880070e1a012400e8017072a21c200bc001000a001c8ed88931022208c3718016803b1a94161869f0f25005e02486d10022089c0fc82cd096e135c26c83ad02120bfc18183290f5a1c2434f85c90f2e02b41b88ffb012d002e1b98f82800b0004002805507ba0022002c0090676150c0074003800600040068acd1482001452c896115b6007c000800d159a000c520800514b2258456d800b0bea193c02a85530aa22a840418aae80172b340018a410f460004006800514b2258456d80a10e2e082c2c1862b0e1a019c39d800b155e024442c884f112a21144778765012e104c02a8a6b0396154c04a80a715420a243778b4908e9002e000896115b6153c2a88aa100aa1bbc1e7800b24762a42005c89310323efc5484005800a00fc0028001003a1bd4535824523de019c02684b7111a01145574005803e00ba001c00300d600bc01f4003800200347d2889310460cac0018005153a137c5464005800a000406d801915a100161958001001a3e9444988230f762044369870d0f462a343d6804908de1a7434f8709075a01bc17285c91582068c04d85a680070cac000800d1f4a22347de86e7004e000c005800500121e7406f400b80023e9444988230dce0cac01386d300be00fc0c98a4b0aa6153c02a810d150d000e000800d0dce0cac0138003032600040068fa50dce0cac013888d1f0a007c854813480071b9c000800d1f4a22347c2862b000601541dc80db006201f45f7897f0832082454a80171455000e000800d1f4a224c411832b111a3e142a3805f0aa642a454a4001817e000c02e807b00ee015c00580010082) (q (ReplayFast.packedGroup 2 0x2e001800f14ba002c2a78a4e801700040018a59001e2974903888d20ee002a002c0050f46000c5258007000628b452c832b000201948ed8511112620443dd88231f1a11bc384869f075a17241729331034627b4529400580060014007c0030002003c0008007000628b452c801100261e8a008cf8f1046) (ReplayFast.packedGroup 1 0x1dc80090006000403583b9005e00c40104003800e000c0008a2d14b20cac0078a5d001629343748005001a009c00f850f0f45)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32340 : (runProg 6 (evenMask 217) (s32340,get4 s32340 0) p32340).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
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
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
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
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h14 h15 h30 h32 h46 h64 h78 h79 h91 h96 h106 h110 h111 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32340 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1013 68),(R (R Z4913 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1851 68),Z5560,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2737 117),Z6837,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3861,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1162,(R (R Z5010 u15 15) u79 79),Z1162,Z1162⟩,⟨Z2040,(R Z5774 u106 106),Z2040,Z2040⟩,⟨(R u128 Z2894 128),(R (R Z7168 u46 46) u110 110),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4158,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1338,(R Z5138 u106 106),Z1338,Z1338⟩,⟨(R u111 Z2233 111),Z5978,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3072,(R (R Z7508 u46 46) u110 110),Z3072,Z3072⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z4514 u106 106),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1594,Z5303,Z1594,Z1594⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6462,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3730,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),(R (R Z4931 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1905 117),(R Z5663 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2757 53),Z6940,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z264,Z3883,Z264,Z264⟩,⟨Z1186,(R (R (R Z5026 u15 15) u79 79) u124 124),Z1186,Z1186⟩,⟨Z2070,Z5797,Z2070,Z2070⟩,⟨(R u57 Z2926 57),(R (R Z7316 u46 46) u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4214 u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u91 Z1390 91),Z5173,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6082,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7655,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z859,(R Z4574 u106 106),Z859,Z859⟩,⟨(R u65 Z1692 65),Z5362,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2602,(R Z6542 u30 30),Z2602,Z2602⟩,Z3505⟩⟩,⟨⟨⟨Z88,Z3775,Z88,Z88⟩,⟨Z1110,(R (R (R Z4949 u15 15) u79 79) u124 124),Z1110,Z1110⟩,⟨Z1962,Z5693,Z1962,Z1962⟩,⟨(R u117 Z2789 117),Z7056,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z334,(R (R Z4078 u15 15) u79 79),Z334,Z334⟩,⟨(R Z1234 u96 96),(R (R Z5042 u15 15) u79 79),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2121 121),Z5822,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2944 121),(R (R Z7388 u46 46) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4284,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1470 u30 30),(R Z5225 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u111 Z2428 111),(R (R Z6156 u46 46) u110 110),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨(R u128 Z3246 128),(R (R Z7719 u46 46) u110 110),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z911,Z4642,Z911,Z911⟩,⟨(R Z1760 u106 106),Z5391,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2660,(R (R Z6674 u46 46) u110 110),Z2660,Z2660⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3827,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1129,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1129,Z1129⟩,⟨(R u111 Z2005 111),Z5724,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2843 117),(R Z7118 u30 30),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4110 u15 15) u79 79) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1290,(R Z5063 u106 106),Z1290,Z1290⟩,⟨Z2189,Z5855,Z2189,Z2189⟩,⟨(R (R Z2998 u106 106) u124 124),Z7442,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u14 Z609 14),Z4406,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1533,(R Z5275 u106 106),Z1533,Z1533⟩,⟨Z2454,Z6318,Z2454,Z2454⟩,⟨Z3337,Z7789,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z976 4),(R Z4698 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1814,(R Z5415 u124 124),Z1814,Z1814⟩,⟨(R Z2714 u124 124),(R (R Z6775 u46 46) u110 110),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3691,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1027 53),(R (R Z4917 u15 15) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1859 68),Z5568,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2742 117),(R (R Z6859 u46 46) u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3866,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1167,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1167,Z1167⟩,⟨Z2046,(R Z5779 u106 106),Z2046,Z2046⟩,⟨(R u128 Z2902 128),(R (R Z7198 u46 46) u110 110),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z440,Z4170,Z440,Z440⟩,⟨(R u91 Z1370 91),(R Z5152 u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2242,(R (R Z6014 u46 46) u110 110),Z2242,Z2242⟩,⟨(R Z3077 u64 64),(R (R Z7574 u46 46) u110 110),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u32 (R u14 Z774 14) 32),Z4530,(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,⟨(R u32 Z1612 32),Z5308,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6477 u46 46) u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,(R (R Z4935 u15 15) u79 79),Z1077,Z1077⟩,⟨(R u117 Z1913 117),(R (R Z5669 u106 106) u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2761 53),Z6977,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z277,(R (R Z3898 u15 15) u79 79),Z277,Z277⟩,⟨(R u32 Z1197 32),(R (R Z5030 u15 15) u79 79),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2076,Z5802,Z2076,Z2076⟩,⟨(R u121 Z2930 121),Z7334,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4238,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1394,Z5179,Z1394,Z1394⟩,⟨(R (R Z2294 u106 106) u124 124),Z6106,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u128 Z3197 128),Z7668,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z877,Z4598,Z877,Z877⟩,⟨(R u65 Z1703 65),Z5369,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2610,(R (R (R Z6553 u30 30) u46 46) u110 110),Z2610,Z2610⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3782,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1117,(R (R Z4968 u15 15) u79 79),Z1117,Z1117⟩,⟨(R Z1971 u110 110),Z5698,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2809 53),(R Z7072 u30 30),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1253 57),(R (R Z5046 u15 15) u79 79),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2128 121),(R Z5836 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2948 57),(R (R Z7407 u46 46) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4298,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1475,Z5250,Z1475,Z1475⟩,⟨(R u111 Z2433 111),(R Z6194 u30 30),(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R u128 Z3298 128),(R Z7735 u30 30),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨Z916,Z4655,Z916,Z916⟩,⟨(R Z1764 u106 106),Z5397,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2666,Z6719,Z2666,Z2666⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3831,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1135,(R (R Z4998 u15 15) u79 79),Z1135,Z1135⟩,⟨(R u111 Z2011 111),Z5742,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2847 117),(R (R Z7124 u46 46) u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z387,(R (R Z4115 u15 15) u79 79),Z387,Z387⟩,⟨(R Z1314 u30 30),Z5072,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2215 u47 47),(R Z5861 u124 124),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3002 57),(R (R Z7457 u46 46) u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4478,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1548 u96 96),Z5284,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6334 u46 46) u110 110),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3352,Z7806,Z3352,Z3352⟩⟩,⟨⟨(R u4 Z984 4),Z4714,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1818,Z5525,Z1818,Z1818⟩,⟨(R Z2718 u124 124),(R (R Z6789 u46 46) u110 110),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1043 53),(R (R Z4921 u15 15) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1864 68),Z5576,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2748 117),Z6876,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3875,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1176,(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),Z1176,Z1176⟩,⟨Z2055,(R Z5784 u106 106),Z2055,Z2055⟩,⟨Z2908,(R (R (R Z7253 u30 30) u46 46) u110 110),Z2908,Z2908⟩⟩,⟨⟨Z464,Z4185,Z464,Z464⟩,⟨(R u91 Z1375 91),Z5157,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2254,Z6042,Z2254,Z2254⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7634,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4546,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5332,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2560,(R Z6494 u30 30),Z2560,Z2560⟩,Z3458⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3756,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1098 u30 30),(R (R Z4941 u15 15) u79 79),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1924,Z5679,Z1924,Z1924⟩,⟨(R u117 Z2781 117),(R (R Z7005 u46 46) u110 110),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4054 u15 15) u79 79),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1211,(R (R Z5034 u15 15) u79 79),Z1211,Z1211⟩,⟨Z2080,Z5807,Z2080,Z2080⟩,⟨(R u121 Z2934 121),(R Z7357 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4246,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1413 32),Z5189,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6121,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7678 u46 46) u110 110),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z887,Z4606,Z887,Z887⟩,⟨Z1720,(R Z5378 u106 106),Z1720,Z1720⟩,⟨Z2634,Z6577,Z2634,Z2634⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3787,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1121,(R (R Z4972 u15 15) u79 79),Z1121,Z1121⟩,⟨(R Z1975 u110 110),(R Z5706 u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2819 53),Z7086,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4096 u15 15) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1270 121),(R (R Z5050 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2145,Z5842,Z2145,Z2145⟩,⟨(R u57 Z2952 57),Z7429,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4310,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1481,Z5260,Z1481,Z1481⟩,⟨(R u111 Z2441 111),Z6246,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨(R u128 (R Z3314 u96 96) 128),(R (R (R Z7744 u30 30) u46 46) u110 110),(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩,⟨⟨(R Z942 u27 27),Z4676,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1787,Z5402,Z1787,Z1787⟩,⟨Z2673,Z6736,Z2673,Z2673⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3837,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1151,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1151,Z1151⟩,⟨(R u111 Z2021 111),(R Z5755 u106 106),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2871,(R (R Z7141 u46 46) u110 110),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4120 u15 15) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1326,Z5087,Z1326,Z1326⟩,⟨(R u111 Z2221 111),(R Z5867 u124 124),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z3036 121),(R (R Z7470 u46 46) u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4494,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1553,Z5292,Z1553,Z1553⟩,⟨(R u128 (R u111 Z2486 111) 128),Z6382,(R u128 (R u111 Z2486 111) 128),(R u128 (R u111 Z2486 111) 128)⟩,⟨Z3359,(R (R Z7819 u46 46) u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z990 4),(R Z4726 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1828 4),Z5535,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2725 53),Z6818,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1059 117),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1885 53),(R Z5653 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2753,(R (R Z6928 u46 46) u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u14 Z243 14),Z3879,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1180,(R (R Z5022 u15 15) u79 79),Z1180,Z1180⟩,⟨Z2062,Z5789,Z2062,Z2062⟩,⟨(R u57 Z2918 57),Z7295,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4190,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1384 91),Z5165,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2261,Z6058,Z2261,Z2261⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7643 u30 30),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4562 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),Z5355,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2585,(R (R Z6518 u46 46) u110 110),Z2585,Z2585⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3761,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1104,(R (R Z4945 u15 15) u79 79),Z1104,Z1104⟩,⟨(R Z1948 u46 46),Z5688,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2785 117),(R Z7043 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4066 u15 15) u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R Z1229 u96 96),(R (R Z5038 u15 15) u79 79),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2086 57),Z5813,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2939 121),(R (R Z7379 u46 46) u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4270,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5201,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u111 Z2334 111),Z6145,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R Z3237 u47 47),(R (R (R Z7693 u30 30) u46 46) u110 110),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z897,Z4628,Z897,Z897⟩,⟨Z1734,Z5383,Z1734,Z1734⟩,⟨Z2645,(R (R Z6638 u46 46) u110 110),Z2645,Z2645⟩,Z3564⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3806,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1125,(R (R (R Z4976 u15 15) u79 79) u124 124),Z1125,Z1125⟩,⟨Z1984,(R Z5713 u106 106),Z1984,Z1984⟩,⟨(R u117 Z2833 117),Z7107,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4102 u15 15) u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5054 u15 15) u79 79) u124 124),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2159 u46 46),(R Z5851 u124 124),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2956 57),Z7437,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u14 Z605 14),(R Z4382 u106 106),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1497,(R Z5269 u106 106),Z1497,Z1497⟩,⟨(R u111 (R Z2450 u79 79) 111),Z6294,(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩,⟨Z3319,(R (R (R Z7759 u30 30) u46 46) u110 110),Z3319,Z3319⟩⟩,⟨⟨(R u91 Z958 91),Z4690,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1802,Z5410,Z1802,Z1802⟩,⟨Z2693,(R (R Z6744 u46 46) u110 110),Z2693,Z2693⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3854,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1157,(R (R Z5006 u15 15) u79 79),Z1157,Z1157⟩,⟨Z2032,(R Z5761 u106 106),Z2032,Z2032⟩,⟨(R Z2883 u64 64),(R (R Z7154 u46 46) u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4142,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1332,Z5114,Z1332,Z1332⟩,⟨(R u111 Z2226 111),Z5958,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7484 u46 46) u110 110),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u14 Z657 14),Z4509,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1568,Z5298,Z1568,Z1568⟩,⟨(R u128 Z2497 128),Z6425,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3386,(R (R Z7838 u46 46) u110 110),Z3386,Z3386⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z4909 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1836 4),Z5552,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2731 53),Z6830,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3683,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u68 Z1015 68),(R (R Z4914 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1853 68),Z5561,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2738 117),(R Z6843 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3862,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1163,(R (R Z5011 u15 15) u79 79),Z1163,Z1163⟩,⟨Z2041,(R Z5775 u106 106),Z2041,Z2041⟩,⟨(R u128 Z2896 128),(R (R Z7184 u46 46) u110 110),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4160,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1339,Z5141,Z1339,Z1339⟩,⟨(R u111 Z2234 111),(R Z5990 u30 30),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R Z3073 u64 64),(R Z7512 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z758,(R Z4515 u106 106),Z758,Z758⟩,⟨(R u91 Z1597 91),(R Z5304 u124 124),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6466,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3732,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1069 117),(R (R Z4932 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1907 117),(R Z5664 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2758 53),(R (R Z6942 u46 46) u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z270,Z3884,Z270,Z270⟩,⟨(R u32 Z1187 32),(R (R Z5027 u15 15) u79 79),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2071,Z5798,Z2071,Z2071⟩,⟨(R u57 Z2927 57),(R (R Z7328 u46 46) u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4218,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1391 91),Z5174,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2290 u106 106),(R (R Z6086 u46 46) u110 110),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7656 u46 46) u110 110),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z864,(R (R Z4578 u106 106) u124 124),Z864,Z864⟩,⟨(R u65 Z1694 65),Z5365,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2607,(R Z6546 u30 30),Z2607,Z2607⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3776,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1113,(R (R Z4950 u15 15) u79 79),Z1113,Z1113⟩,⟨Z1963,Z5694,Z1963,Z1963⟩,⟨Z2806,(R Z7058 u30 30),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4079 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1235,(R (R Z5043 u15 15) u79 79),Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z5827,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2945 121),Z7390,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4286,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1471 u30 30),Z5227,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u111 Z2429 111),Z6162,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨(R u128 (R u111 Z3247 111) 128),(R (R Z7723 u46 46) u110 110),(R u128 (R u111 Z3247 111) 128),(R u128 (R u111 Z3247 111) 128)⟩⟩,⟨⟨Z913,Z4650,Z913,Z913⟩,⟨Z1761,Z5392,Z1761,Z1761⟩,⟨Z2661,Z6682,Z2661,Z2661⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3828,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1130,(R (R Z4993 u15 15) u79 79),Z1130,Z1130⟩,⟨Z2007,Z5725,Z2007,Z2007⟩,⟨(R u117 Z2844 117),Z7119,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4112 u15 15) u79 79) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1302,Z5065,Z1302,Z1302⟩,⟨Z2198,Z5856,Z2198,Z2198⟩,⟨Z2999,(R Z7444 u30 30),Z2999,Z2999⟩⟩,⟨⟨Z619,(R Z4410 u124 124),Z619,Z619⟩,⟨Z1535,Z5277,Z1535,Z1535⟩,⟨Z2472,Z6322,Z2472,Z2472⟩,⟨Z3339,(R (R Z7792 u46 46) u110 110),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z978 4),Z4702,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1815,(R Z5416 u124 124),Z1815,Z1815⟩,⟨Z2715,Z6781,Z2715,Z2715⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3692,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1032 53),(R (R (R Z4918 u15 15) u79 79) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1860 68),Z5570,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2744 117),(R (R Z6865 u46 46) u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3868,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1169,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1169,Z1169⟩,⟨Z2050,(R (R Z5780 u106 106) u124 124),Z2050,Z2050⟩,⟨(R u128 Z2903 128),(R (R Z7234 u46 46) u110 110),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u14 Z447 14),Z4174,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R u91 Z1372 91),(R (R Z5154 u106 106) u124 124),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2243,(R (R Z6016 u46 46) u110 110),Z2243,Z2243⟩,⟨(R Z3078 u64 64),(R Z7592 u30 30),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4534,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1614 32),Z5309,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6478 u46 46) u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3738,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R (R Z4936 u15 15) u79 79),Z1082,Z1082⟩,⟨(R u117 Z1914 117),(R Z5670 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2762 53),(R (R Z6978 u46 46) u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3947,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u32 Z1200 32),(R (R Z5031 u15 15) u79 79),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2077,Z5803,Z2077,Z2077⟩,⟨(R u121 Z2931 121),(R (R Z7339 u46 46) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z546,(R Z4241 u124 124),Z546,Z546⟩,⟨(R u32 Z1407 32),Z5182,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2295,Z6110,Z2295,Z2295⟩,⟨(R u128 Z3199 128),(R (R Z7669 u46 46) u110 110),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z879,Z4600,Z879,Z879⟩,⟨Z1706,Z5371,Z1706,Z1706⟩,⟨Z2611,(R (R (R Z6554 u30 30) u46 46) u110 110),Z2611,Z2611⟩,Z3533⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3783,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1118,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1118,Z1118⟩,⟨(R Z1972 u110 110),(R Z5699 u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2810 53),Z7077,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4088 u15 15) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1254 57),(R (R Z5047 u15 15) u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2131 u106 106),Z5838,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2949 57),(R (R Z7419 u46 46) u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4302 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1476,Z5251,Z1476,Z1476⟩,⟨(R u111 Z2435 111),Z6206,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R u128 Z3304 128),(R Z7736 u30 30),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨Z917,(R Z4662 u124 124),Z917,Z917⟩,⟨Z1765,Z5398,Z1765,Z1765⟩,⟨Z2667,Z6725,Z2667,Z2667⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3832,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1137,(R (R (R Z4999 u15 15) u79 79) u124 124),Z1137,Z1137⟩,⟨(R u111 Z2012 111),Z5745,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2848 117),Z7126,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4116 u15 15) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1315,Z5080,Z1315,Z1315⟩,⟨(R u111 Z2216 111),Z5864,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z3010 57),(R (R Z7464 u46 46) u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4480,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5285,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6336 u46 46) u110 110),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3353,(R (R Z7808 u46 46) u110 110),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z986 4),Z4718,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1822 4),Z5526,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2721 53),Z6795,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1053 117),(R (R Z4923 u15 15) u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1871,(R Z5578 u124 124),Z1871,Z1871⟩,⟨(R u117 Z2750 117),(R (R Z6879 u46 46) u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3876,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1177,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1177,Z1177⟩,⟨Z2056,(R Z5785 u106 106),Z2056,Z2056⟩,⟨(R u57 Z2914 57),(R (R Z7279 u46 46) u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4186,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1376 91),Z5158,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2256,Z6046,Z2256,Z2256⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7638,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4551,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5333,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2576,Z6502,Z2576,Z2576⟩,Z3477⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3758,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1100 u30 30),(R (R (R Z4942 u15 15) u79 79) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1928,Z5680,Z1928,Z1928⟩,⟨(R u117 Z2782 117),(R (R Z7023 u46 46) u110 110),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4056 u15 15) u79 79),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1212,(R (R Z5035 u15 15) u79 79),Z1212,Z1212⟩,⟨Z2081,(R Z5808 u124 124),Z2081,Z2081⟩,⟨(R u121 Z2936 121),(R (R (R Z7358 u30 30) u46 46) u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4250,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1418 u27 27),(R Z5191 u124 124),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2320 u46 46),Z6122,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3233 u64 64),Z7680,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z888,Z4614,Z888,Z888⟩,⟨Z1723,(R (R Z5379 u106 106) u124 124),Z1723,Z1723⟩,⟨Z2635,(R (R Z6586 u46 46) u110 110),Z2635,Z2635⟩,Z3547⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3789,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1122,(R (R Z4973 u15 15) u79 79),Z1122,Z1122⟩,⟨(R Z1976 u110 110),(R Z5708 u106 106),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2820 53),Z7087,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4098 u15 15) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z5051 u15 15) u79 79) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,Z5843,Z2151,Z2151⟩,⟨(R u57 Z2953 57),(R (R Z7430 u46 46) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4311,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1487,Z5266,Z1487,Z1487⟩,⟨(R u111 Z2444 111),(R Z6254 u30 30),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R u128 (R (R Z3315 u96 96) u124 124) 128),(R (R (R Z7750 u30 30) u46 46) u110 110),(R u128 (R (R Z3315 u96 96) u124 124) 128),(R u128 (R (R Z3315 u96 96) u124 124) 128)⟩⟩,⟨⟨(R u91 Z945 91),Z4678,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1788,Z5403,Z1788,Z1788⟩,⟨Z2677,Z6737,Z2677,Z2677⟩,Z3610⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3839,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1153,(R (R Z5003 u15 15) u79 79),Z1153,Z1153⟩,⟨(R u111 Z2023 111),(R Z5756 u106 106),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z2878,Z7143,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z402 1),Z4122,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1327,(R Z5105 u106 106),Z1327,Z1327⟩,⟨(R u111 Z2222 111),(R Z5869 u124 124),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z3037 121),Z7474,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4498,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1555 32),Z5294,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u128 (R u111 Z2488 111) 128),(R (R Z6386 u46 46) u110 110),(R u128 (R u111 Z2488 111) 128),(R u128 (R u111 Z2488 111) 128)⟩,⟨Z3373,(R (R Z7823 u46 46) u110 110),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4904 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1831 4),(R Z5539 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2726 53),(R Z6819 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3721,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1062 117),(R (R Z4928 u15 15) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1888 53),Z5654,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2754 53),Z6930,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u14 Z248 14),Z3880,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1181,(R (R Z5023 u15 15) u79 79),Z1181,Z1181⟩,⟨Z2064,Z5791,Z2064,Z2064⟩,⟨(R u57 Z2920 57),Z7296,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4198,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1385 91),Z5167,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2264,Z6074,Z2264,Z2264⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7647 u30 30),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z833,(R Z4566 u106 106),Z833,Z833⟩,⟨(R u1 Z1674 1),Z5356,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2598,(R (R Z6520 u46 46) u110 110),Z2598,Z2598⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3762,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1105,(R (R Z4946 u15 15) u79 79),Z1105,Z1105⟩,⟨(R Z1949 u46 46),Z5689,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2786 117),Z7048,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z330,(R (R Z4068 u15 15) u79 79),Z330,Z330⟩,⟨(R Z1230 u96 96),(R (R (R Z5039 u15 15) u79 79) u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u57 Z2089 57),Z5817,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2940 121),Z7381,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4274 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1447,Z5202,Z1447,Z1447⟩,⟨(R u111 Z2336 111),Z6146,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u128 (R u111 Z3243 111) 128),(R (R Z7701 u46 46) u110 110),(R u128 (R u111 Z3243 111) 128),(R u128 (R u111 Z3243 111) 128)⟩⟩,⟨⟨Z899,Z4630,Z899,Z899⟩,⟨Z1741,Z5386,Z1741,Z1741⟩,⟨Z2646,Z6654,Z2646,Z2646⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3809,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1126,(R (R Z4977 u15 15) u79 79),Z1126,Z1126⟩,⟨(R Z1998 u47 47),(R Z5715 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2834 117),(R Z7108 u30 30),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4104 u15 15) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1279 121),(R (R (R Z5055 u15 15) u79 79) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2160,Z5852,Z2160,Z2160⟩,⟨(R u121 Z2977 121),Z7438,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u14 Z606 14),Z4394,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1498,(R Z5270 u106 106),Z1498,Z1498⟩,⟨(R u111 (R Z2451 u79 79) 111),Z6298,(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,⟨Z3325,(R (R (R Z7764 u30 30) u46 46) u110 110),Z3325,Z3325⟩⟩,⟨⟨(R u91 Z961 91),Z4691,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1805,Z5411,Z1805,Z1805⟩,⟨Z2695,(R (R Z6760 u46 46) u110 110),Z2695,Z2695⟩,Z3616⟩⟩,⟨⟨⟨Z175,Z3858,Z175,Z175⟩,⟨Z1158,(R (R Z5007 u15 15) u79 79),Z1158,Z1158⟩,⟨Z2033,(R Z5764 u106 106),Z2033,Z2033⟩,⟨(R Z2885 u64 64),(R (R Z7159 u46 46) u110 110),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4146,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1335,(R Z5128 u106 106),Z1335,Z1335⟩,⟨(R u111 Z2228 111),Z5966,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7496,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u14 Z663 14),Z4510,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R (R Z1579 u15 15) u27 27),Z5299,(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨Z2498,(R (R Z6434 u46 46) u110 110),Z2498,Z2498⟩,⟨Z3390,(R (R Z7844 u46 46) u110 110),Z3390,Z3390⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z4910 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1837 4),Z5553,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2732 53),Z6831,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3684,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1016 68),(R (R Z4915 u15 15) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1854 68),Z5566,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2740 117),(R (R (R Z6844 u30 30) u46 46) u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3863,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1165,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1165,Z1165⟩,⟨Z2042,(R (R Z5776 u106 106) u124 124),Z2042,Z2042⟩,⟨(R u128 Z2899 128),Z7191,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4162,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1340,Z5147,Z1340,Z1340⟩,⟨Z2235,Z6002,Z2235,Z2235⟩,⟨(R Z3074 u64 64),(R (R Z7518 u46 46) u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u32 (R u14 Z770 14) 32),Z4518,(R u32 (R u14 Z770 14) 32),(R u32 (R u14 Z770 14) 32)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5305,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6470,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1070,(R (R Z4933 u15 15) u79 79),Z1070,Z1070⟩,⟨(R u117 Z1909 117),(R Z5666 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2759 53),Z6965,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3885,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u32 Z1190 32),(R (R Z5028 u15 15) u79 79),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2072,Z5800,Z2072,Z2072⟩,⟨(R u57 Z2928 57),Z7332,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u91 Z529 91),Z4222,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1392 91),Z5176,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6094,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7658,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z871,(R Z4582 u106 106),Z871,Z871⟩,⟨(R u65 Z1698 65),Z5366,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,(R Z6549 u30 30),Z2608,Z2608⟩,Z3528⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3778,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1114,(R (R Z4951 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1966,(R Z5695 u124 124),Z1966,Z1966⟩,⟨(R u53 Z2807 53),(R (R Z7064 u46 46) u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4080 u15 15) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z5044 u15 15) u79 79) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z5830,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2946,(R (R Z7393 u46 46) u110 110),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z580 68),Z4290,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1472 u30 30),Z5228,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u111 Z2430 111),Z6174,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨(R u128 Z3292 128),Z7725,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨Z914,Z4652,Z914,Z914⟩,⟨(R Z1762 u106 106),Z5393,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2663,(R (R Z6694 u46 46) u110 110),Z2663,Z2663⟩,Z3587⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3829,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1132,(R (R Z4994 u15 15) u79 79),Z1132,Z1132⟩,⟨(R u111 Z2008 111),Z5730,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2845 117),Z7120,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4113 u15 15) u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1310 u30 30),Z5066,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2210 u47 47),Z5858,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3000 57),(R Z7448 u30 30),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z644,Z4414,Z644,Z644⟩,⟨Z1544,Z5278,Z1544,Z1544⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6326,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3341,Z7803,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z980 4),Z4706,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1816,(R Z5522 u106 106),Z1816,Z1816⟩,⟨(R Z2716 u124 124),(R Z6783 u30 30),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3625⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1038 53),(R (R Z4919 u15 15) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1862 68),Z5571,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2745 117),(R (R Z6870 u46 46) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3873,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1172,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1172,Z1172⟩,⟨Z2052,(R Z5782 u106 106),Z2052,Z2052⟩,⟨Z2904,(R (R Z7244 u46 46) u110 110),Z2904,Z2904⟩⟩,⟨⟨(R u14 Z453 14),(R Z4178 u124 124),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u91 Z1373 91),(R Z5155 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2245,Z6022,Z2245,Z2245⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7601 u46 46) u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4538,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u32 Z1623 32),(R Z5311 u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6480 u46 46) u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,(R (R Z4938 u15 15) u79 79),Z1088,Z1088⟩,⟨(R u117 Z1917 117),Z5673,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2763 53),(R Z6996 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4050 u15 15) u79 79),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u32 Z1202 32),(R (R Z5032 u15 15) u79 79),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2078,(R Z5804 u124 124),Z2078,Z2078⟩,⟨(R u121 Z2932 121),Z7344,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4242 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1410,Z5186,Z1410,Z1410⟩,⟨(R (R Z2316 u46 46) u47 47),Z6114,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R Z3209 u110 110),Z7673,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z882,Z4602,Z882,Z882⟩,⟨Z1712,Z5372,Z1712,Z1712⟩,⟨Z2613,(R (R (R Z6556 u30 30) u46 46) u110 110),Z2613,Z2613⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3784,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1119,(R (R Z4970 u15 15) u79 79),Z1119,Z1119⟩,⟨Z1973,Z5700,Z1973,Z1973⟩,⟨(R u53 Z2817 53),(R (R Z7078 u46 46) u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4092 u15 15) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z5048 u15 15) u79 79) u124 124),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2138,Z5839,Z2138,Z2138⟩,⟨(R u57 Z2950 57),(R Z7424 u30 30),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4306,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1478,Z5256,Z1478,Z1478⟩,⟨(R u111 Z2438 111),(R (R Z6218 u46 46) u110 110),(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨(R u128 (R (R Z3312 u96 96) u124 124) 128),(R (R (R Z7737 u30 30) u46 46) u110 110),(R u128 (R (R Z3312 u96 96) u124 124) 128),(R u128 (R (R Z3312 u96 96) u124 124) 128)⟩⟩,⟨⟨(R Z938 u27 27),Z4670,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1777,Z5399,Z1777,Z1777⟩,⟨Z2668,(R (R Z6727 u46 46) u110 110),Z2668,Z2668⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3833,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1146,(R (R Z5000 u15 15) u79 79),Z1146,Z1146⟩,⟨(R u111 Z2014 111),Z5746,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2857,(R Z7132 u30 30),Z2857,Z2857⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4118 u15 15) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1320,Z5081,Z1320,Z1320⟩,⟨Z2219,Z5865,Z2219,Z2219⟩,⟨(R u57 Z3011 57),Z7468,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4486,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5290,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6342,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3355,Z7810,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z987 4),Z4720,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1825 4),Z5531,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2722 53),(R (R Z6802 u46 46) u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1056 117),(R (R Z4925 u15 15) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1874 53),(R Z5581 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2751 117),Z6889,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z228,Z3877,Z228,Z228⟩,⟨Z1178,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1178,Z1178⟩,⟨Z2058,(R (R Z5787 u106 106) u124 124),Z2058,Z2058⟩,⟨(R u57 Z2916 57),(R (R Z7283 u46 46) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4187,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1377 91),Z5163,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2258,Z6050,Z2258,Z2258⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7639 u46 46) u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4555 u106 106),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5339,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2581,Z6509,Z2581,Z2581⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3759,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1101 u30 30),(R (R Z4943 u15 15) u79 79),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1937,Z5686,Z1937,Z1937⟩,⟨(R u117 Z2783 117),(R (R Z7027 u46 46) u110 110),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z317,(R (R Z4058 u15 15) u79 79),Z317,Z317⟩,⟨Z1221,(R (R Z5036 u15 15) u79 79),Z1221,Z1221⟩,⟨Z2082,Z5809,Z2082,Z2082⟩,⟨(R u121 Z2937 121),(R (R Z7366 u46 46) u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4258,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1422 91),(R Z5198 u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2321 u47 47),Z6126,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7683 u46 46) u110 110),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z890,Z4624,Z890,Z890⟩,⟨Z1726,(R Z5381 u106 106),Z1726,Z1726⟩,⟨Z2636,(R (R Z6588 u46 46) u110 110),Z2636,Z2636⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3801,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1123,(R (R Z4974 u15 15) u79 79),Z1123,Z1123⟩,⟨Z1977,(R Z5709 u106 106),Z1977,Z1977⟩,⟨(R u53 Z2821 53),(R (R Z7091 u46 46) u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4100 u15 15) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5052 u15 15) u79 79),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2152,Z5845,Z2152,Z2152⟩,⟨(R u57 Z2954 57),(R Z7434 u30 30),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z595,Z4374,Z595,Z595⟩,⟨Z1495,Z5267,Z1495,Z1495⟩,⟨(R u111 Z2448 111),(R (R Z6278 u46 46) u110 110),(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨(R u128 (R (R Z3316 u96 96) u124 124) 128),(R Z7754 u30 30),(R u128 (R (R Z3316 u96 96) u124 124) 128),(R u128 (R (R Z3316 u96 96) u124 124) 128)⟩⟩,⟨⟨(R u91 Z948 91),(R Z4682 u124 124),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1789,Z5404,Z1789,Z1789⟩,⟨Z2680,(R Z6738 u30 30),Z2680,Z2680⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3840,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1155,(R (R Z5004 u15 15) u79 79),Z1155,Z1155⟩,⟨Z2026,(R Z5757 u106 106),Z2026,Z2026⟩,⟨(R Z2880 u64 64),(R (R Z7148 u46 46) u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4126,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1330,Z5107,Z1330,Z1330⟩,⟨Z2223,(R Z5870 u124 124),Z2223,Z2223⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7475 u46 46) u110 110),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4502 u124 124),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u32 Z1557 32),Z5296,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 Z2489 111),(R (R Z6388 u46 46) u110 110),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3382,(R (R Z7833 u46 46) u110 110),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z4905 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1833 4),(R Z5547 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2728 53),Z6823,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3725,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1064 117),(R (R Z4929 u15 15) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1900 117),(R Z5660 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2755 53),Z6934,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z251,Z3881,Z251,Z251⟩,⟨Z1182,(R (R Z5024 u15 15) u79 79),Z1182,Z1182⟩,⟨Z2067,Z5795,Z2067,Z2067⟩,⟨(R u57 Z2921 57),(R Z7297 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z493,Z4206,Z493,Z493⟩,⟨(R u91 Z1388 91),Z5171,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2267,Z6077,Z2267,Z2267⟩,⟨Z3158,(R (R (R Z7648 u30 30) u46 46) u110 110),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z840 65),(R Z4570 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1680,Z5357,Z1680,Z1680⟩,⟨Z2600,Z6526,Z2600,Z2600⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3763,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1107,(R (R Z4947 u15 15) u79 79),Z1107,Z1107⟩,⟨Z1954,Z5691,Z1954,Z1954⟩,⟨(R u117 Z2787 117),(R (R Z7049 u46 46) u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4076 u15 15) u79 79),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1232 u96 96),(R (R Z5040 u15 15) u79 79),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u57 Z2095 57),Z5818,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2942 121),(R (R Z7384 u46 46) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4278,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1459,Z5207,Z1459,Z1459⟩,⟨Z2339,Z6150,Z2339,Z2339⟩,⟨(R u128 Z3244 128),(R (R Z7708 u46 46) u110 110),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z905,Z4634,Z905,Z905⟩,⟨Z1744,Z5389,Z1744,Z1744⟩,⟨Z2647,(R (R Z6658 u46 46) u110 110),Z2647,Z2647⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3823,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1127,(R (R Z4978 u15 15) u79 79),Z1127,Z1127⟩,⟨Z2000,Z5718,Z2000,Z2000⟩,⟨(R u117 Z2835 117),Z7109,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4106 u15 15) u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1280 121),(R (R Z5056 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2161 u46 46),Z5853,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2979 121),Z7439,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u14 Z607 14),Z4395,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1499,(R Z5273 u106 106),Z1499,Z1499⟩,⟨(R u111 (R Z2452 u79 79) 111),Z6302,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨Z3331,(R (R Z7783 u46 46) u110 110),Z3331,Z3331⟩⟩,⟨⟨Z966,Z4692,Z966,Z966⟩,⟨Z1808,Z5413,Z1808,Z1808⟩,⟨Z2704,Z6767,Z2704,Z2704⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3859,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1160,(R (R Z5008 u15 15) u79 79),Z1160,Z1160⟩,⟨Z2036,(R Z5766 u106 106),Z2036,Z2036⟩,⟨(R u128 Z2890 128),(R (R Z7163 u46 46) u110 110),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4150 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1336,Z5131,Z1336,Z1336⟩,⟨Z2230,Z5970,Z2230,Z2230⟩,⟨Z3061,(R Z7502 u30 30),Z3061,Z3061⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z4511,(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨(R u91 Z1590 91),(R Z5300 u124 124),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u128 Z2499 128),(R (R Z6436 u46 46) u110 110),(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3413⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1838 4),(R Z5556 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2735 53),Z6833,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3689,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R (R Z4916 u15 15) u79 79),Z1023,Z1023⟩,⟨(R u68 Z1857 68),Z5567,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2741 117),(R (R Z6852 u46 46) u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3864,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1166,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1166,Z1166⟩,⟨Z2044,(R Z5778 u106 106),Z2044,Z2044⟩,⟨(R u128 Z2900 128),Z7197,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z436,Z4166,Z436,Z436⟩,⟨(R u91 Z1368 91),(R Z5149 u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2239,Z6006,Z2239,Z2239⟩,⟨(R Z3075 u64 64),(R (R Z7562 u46 46) u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u32 (R u14 Z772 14) 32),Z4526,(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,⟨(R u32 Z1611 32),Z5306,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6474,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R (R (R Z4934 u15 15) u79 79) u124 124),Z1076,Z1076⟩,⟨(R u117 Z1911 117),(R Z5667 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2760 53),(R (R Z6967 u46 46) u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3886,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u32 Z1191 32),(R (R Z5029 u15 15) u79 79),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2073,Z5801,Z2073,Z2073⟩,⟨(R u57 Z2929 57),(R Z7333 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4230,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1393 91),Z5177,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6102,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7663 u46 46) u110 110),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z873,(R Z4586 u106 106),Z873,Z873⟩,⟨(R u65 Z1700 65),Z5367,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2609,(R Z6550 u30 30),Z2609,Z2609⟩,Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3780,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1116,(R (R Z4967 u15 15) u79 79),Z1116,Z1116⟩,⟨Z1969,Z5697,Z1969,Z1969⟩,⟨(R u53 Z2808 53),Z7070,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1244 57),(R (R Z5045 u15 15) u79 79),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2126 121),Z5831,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),Z7400,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4294,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1473,(R Z5248 u106 106),Z1473,Z1473⟩,⟨(R u111 Z2432 111),Z6186,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R u128 Z3293 128),(R (R Z7728 u46 46) u110 110),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z915,Z4653,Z915,Z915⟩,⟨(R Z1763 u106 106),Z5396,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2665,Z6716,Z2665,Z2665⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3830,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1134,(R (R Z4995 u15 15) u79 79),Z1134,Z1134⟩,⟨Z2010,Z5736,Z2010,Z2010⟩,⟨(R u117 Z2846 117),Z7123,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4114 u15 15) u79 79),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1311 u30 30),Z5071,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2212 u47 47),Z5859,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3001 57),(R (R (R Z7449 u30 30) u46 46) u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z645,(R Z4474 u106 106),Z645,Z645⟩,⟨(R (R Z1547 u78 78) u96 96),Z5283,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6330,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3351,(R (R Z7804 u46 46) u110 110),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z982 4),Z4707,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1817,Z5524,Z1817,Z1817⟩,⟨(R Z2717 u124 124),Z6787,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1041 53),(R (R Z4920 u15 15) u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1863 68),(R Z5574 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2747 117),(R (R Z6874 u46 46) u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3874,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1175,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1175,Z1175⟩,⟨Z2053,(R (R Z5783 u106 106) u124 124),Z2053,Z2053⟩,⟨(R u128 Z2905 128),(R Z7252 u30 30),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u14 Z459 14),Z4182,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u91 Z1374 91),(R Z5156 u106 106),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2248,Z6034,Z2248,Z2248⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7633 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4540,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5331,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6486,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3456⟩⟩,⟨⟨⟨Z35,Z3741,Z35,Z35⟩,⟨(R Z1097 u30 30),(R (R Z4940 u15 15) u79 79),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1919,Z5675,Z1919,Z1919⟩,⟨(R u117 Z2780 117),(R (R (R Z6997 u30 30) u46 46) u110 110),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4052 u15 15) u79 79),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1205,(R (R (R Z5033 u15 15) u79 79) u124 124),Z1205,Z1205⟩,⟨Z2079,Z5806,Z2079,Z2079⟩,⟨(R u121 Z2933 121),(R (R Z7349 u46 46) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4243 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1412 32),Z5188,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6118,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3211,(R (R Z7674 u46 46) u110 110),Z3211,Z3211⟩⟩,⟨⟨Z885,Z4604,Z885,Z885⟩,⟨Z1717,(R Z5376 u106 106),Z1717,Z1717⟩,⟨Z2623,(R Z6562 u30 30),Z2623,Z2623⟩,Z3536⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3786,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1120,(R (R Z4971 u15 15) u79 79),Z1120,Z1120⟩,⟨(R Z1974 u110 110),Z5701,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2818 53),Z7084,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4094 u15 15) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1268 121),(R (R Z5049 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2140,Z5841,Z2140,Z2140⟩,⟨(R u57 Z2951 57),Z7428,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4309,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1479,Z5257,Z1479,Z1479⟩,⟨(R u111 Z2439 111),Z6234,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨(R u128 (R (R Z3313 u96 96) u124 124) 128),(R Z7743 u30 30),(R u128 (R (R Z3313 u96 96) u124 124) 128),(R u128 (R (R Z3313 u96 96) u124 124) 128)⟩⟩,⟨⟨(R Z941 u27 27),Z4674,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1782,Z5401,Z1782,Z1782⟩,⟨Z2671,Z6734,Z2671,Z2671⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3835,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1150,(R (R Z5001 u15 15) u79 79),Z1150,Z1150⟩,⟨(R u111 Z2018 111),(R Z5750 u124 124),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z2859,(R (R (R Z7133 u30 30) u46 46) u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4119 u15 15) u79 79),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1325,Z5083,Z1325,Z1325⟩,⟨(R u111 Z2220 111),(R Z5866 u124 124),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z3013 57),Z7469,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4490,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5291,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u111 Z2485 111),Z6377,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3357,(R (R Z7813 u46 46) u110 110),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z989 4),(R Z4722 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1827 4),Z5534,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2724 53),(R (R Z6814 u46 46) u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1058 117),(R (R Z4926 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1879 53),(R Z5585 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2752 117),(R (R Z6897 u46 46) u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u14 Z242 14),Z3878,(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1179,(R (R Z5021 u15 15) u79 79),Z1179,Z1179⟩,⟨Z2059,(R Z5788 u106 106),Z2059,Z2059⟩,⟨(R u57 Z2917 57),(R (R Z7288 u46 46) u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4188,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1381 91),Z5164,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2259,Z6054,Z2259,Z2259⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7641,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4556 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z5352,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,Z6514,Z2582,Z2582⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3760,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1102 u30 30),(R (R Z4944 u15 15) u79 79),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1945 u46 46),Z5687,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2784 117),Z7038,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4060 u15 15) u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1224,(R (R Z5037 u15 15) u79 79),Z1224,Z1224⟩,⟨Z2083,Z5810,Z2083,Z2083⟩,⟨(R u121 Z2938 121),(R (R Z7373 u46 46) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4266,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1423 91),Z5200,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u111 Z2332 111),Z6142,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7692 u30 30),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z895,Z4626,Z895,Z895⟩,⟨Z1729,Z5382,Z1729,Z1729⟩,⟨Z2639,(R (R Z6614 u46 46) u110 110),Z2639,Z2639⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3803,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1124,(R (R Z4975 u15 15) u79 79),Z1124,Z1124⟩,⟨Z1981,(R Z5711 u106 106),Z1981,Z1981⟩,⟨(R u53 Z2822 53),(R (R Z7103 u46 46) u110 110),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4101 u15 15) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5053 u15 15) u79 79),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2157 u46 46),Z5846,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2955 57),Z7436,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z599,Z4378,Z599,Z599⟩,⟨Z1496,(R Z5268 u106 106),Z1496,Z1496⟩,⟨(R u111 (R Z2449 u79 79) 111),(R (R Z6280 u46 46) u110 110),(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,⟨Z3317,(R (R (R Z7755 u30 30) u46 46) u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u91 Z954 91),Z4686,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1790,Z5407,Z1790,Z1790⟩,⟨Z2681,Z6740,Z2681,Z2681⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3841,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1156,(R (R Z5005 u15 15) u79 79),Z1156,Z1156⟩,⟨Z2030,(R (R Z5758 u106 106) u124 124),Z2030,Z2030⟩,⟨(R Z2881 u64 64),Z7150,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4134,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1331,Z5108,Z1331,Z1331⟩,⟨Z2224,Z5954,Z2224,Z2224⟩,⟨(R u121 Z3039 121),(R (R Z7479 u46 46) u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u14 Z654 14),Z4506,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u32 Z1562 32),Z5297,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u128 (R u111 Z2490 111) 128),Z6394,(R u128 (R u111 Z2490 111) 128),(R u128 (R u111 Z2490 111) 128)⟩,⟨Z3385,Z7835,Z3385,Z3385⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4907 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1834 4),Z5551,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2729 53),(R (R Z6825 u46 46) u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3729,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1065 117),(R (R Z4930 u15 15) u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1903 117),Z5662,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2756 53),Z6935,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z258,Z3882,Z258,Z258⟩,⟨(R u32 Z1184 32),(R (R Z5025 u15 15) u79 79),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2068,Z5796,Z2068,Z2068⟩,⟨(R u57 Z2922 57),(R (R Z7303 u46 46) u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4210,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1389 91),Z5172,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2268,Z6078,Z2268,Z2268⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7650 u30 30),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4571 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z5359,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2601,(R Z6538 u30 30),Z2601,Z2601⟩,Z3503⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3764,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1108,(R (R Z4948 u15 15) u79 79),Z1108,Z1108⟩,⟨Z1957,Z5692,Z1957,Z1957⟩,⟨(R u117 Z2788 117),Z7053,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4077 u15 15) u79 79),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1233 u96 96),(R (R Z5041 u15 15) u79 79),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u57 Z2100 57),Z5819,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2943 121),Z7386,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4282,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1469 u30 30),Z5223,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2346 u110 110),(R (R Z6154 u46 46) u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u128 (R u111 Z3245 111) 128),Z7718,(R u128 (R u111 Z3245 111) 128),(R u128 (R u111 Z3245 111) 128)⟩⟩,⟨⟨Z908,(R Z4638 u124 124),Z908,Z908⟩,⟨Z1750,Z5390,Z1750,Z1750⟩,⟨Z2649,Z6666,Z2649,Z2649⟩,Z3569⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3826,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1128,(R (R Z4991 u15 15) u79 79),Z1128,Z1128⟩,⟨(R Z2003 u47 47),(R Z5722 u124 124),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2836 117),(R (R Z7114 u46 46) u110 110),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4108 u15 15) u79 79),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1288,Z5057,Z1288,Z1288⟩,⟨(R Z2162 u46 46),(R Z5854 u124 124),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2981 121),(R (R Z7440 u46 46) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u14 Z608 14),Z4398,(R u14 Z608 14),(R u14 Z608 14)⟩,⟨Z1531,(R (R Z5274 u106 106) u124 124),Z1531,Z1531⟩,⟨(R u111 (R Z2453 u79 79) 111),(R Z6310 u30 30),(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,⟨Z3333,(R (R Z7787 u46 46) u110 110),Z3333,Z3333⟩⟩,⟨⟨(R u4 Z973 4),Z4694,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1813,Z5414,Z1813,Z1813⟩,⟨(R Z2713 u124 124),(R Z6769 u30 30),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3860,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1161,(R (R (R Z5009 u15 15) u79 79) u124 124),Z1161,Z1161⟩,⟨Z2038,(R Z5773 u106 106),Z2038,Z2038⟩,⟨(R u128 Z2893 128),Z7165,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4151 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1337,Z5137,Z1337,Z1337⟩,⟨(R u111 Z2232 111),Z5974,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3062,Z7503,Z3062,Z3062⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),Z4512,(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R u91 Z1592 91),Z5302,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u128 Z2500 128),(R Z6454 u30 30),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3422⟩,⟨⟨(R u68 Z1012 68),(R (R Z4912 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1848 68),Z5559,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2736 53),(R (R Z6835 u46 46) u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32340 ok32340)
