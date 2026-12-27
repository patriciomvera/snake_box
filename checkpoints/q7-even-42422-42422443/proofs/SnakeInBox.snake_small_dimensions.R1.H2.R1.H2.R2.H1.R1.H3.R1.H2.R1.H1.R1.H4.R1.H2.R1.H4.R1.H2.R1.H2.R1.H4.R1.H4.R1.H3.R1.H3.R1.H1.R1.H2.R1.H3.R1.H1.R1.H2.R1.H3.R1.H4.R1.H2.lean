import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s22092 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1144052852743716988) (lf 286725) (lf 286725)) (node (lf 3959873587) (lf 8486511192379956658252) (lf 3959873587) (lf 3959873587)) (node (lf 103972048137830297449857048) (lf 122055723057172) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3408159)) (node (node (lf 5167751181) (lf 963865983540707374) (lf 5167751181) (lf 5167751181)) (node (lf 69823216705583) (lf 9372081016405773746266) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101272273) (lf 122055857520662) (lf 15101272273) (lf 15101272273)) (lf 3375457)) (node (node (lf 5972893719) (lf 1144013269854961716) (lf 5972893719) (lf 5972893719)) (node (lf 981896882577490058) (lf 990876589812301836) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1957999) (lf 127550328651808) (lf 1957999) (lf 1957999)) (lf 1135001673023848492)) (node (node (lf 56628540203047) (lf 126451891093558) (lf 56628540203047) (lf 56628540203047)) (node (lf 1744981) (lf 7969687072256372719630) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 122060556337232) (lf 17114783975) (lf 17114783975)) (lf 1008918475643289676))) (node (node (node (lf 1597587) (lf 1008900880973873196) (lf 1597587) (lf 1597587)) (node (lf 99517816152213) (lf 1144031961552699470) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610379350171) (lf 936830091722735636) (lf 122610379350171) (lf 122610379350171)) (lf 3522869)) (node (node (lf 79174434898054) (lf 9298077843139431333934) (lf 79174434898054) (lf 79174434898054)) (node (lf 97926090784102505085681668) (lf 118753900298296) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798886) (lf 972862187813208090) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3441009)) (node (node (lf 6107389979) (lf 8486511179185817124916) (lf 6107389979) (lf 6107389979)) (node (lf 130306960662733) (lf 7305649320498383061004) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315726417) (lf 127558113624096) (lf 7315726417) (lf 7315726417)) (lf 1135002772535476270)) (node (node (lf 11342766245) (lf 1008908577555464250) (lf 11342766245) (lf 11342766245)) (node (lf 134705007239381) (lf 120955808907278) (lf 134705007239381) (lf 134705007239381)) (lf 2056379) (lf 138547391594574))) (node (node (node (lf 1237127) (lf 8043735273822407524396) (lf 1237127) (lf 1237127)) (node (lf 31339772813337) (lf 9298122900026426048596) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709890928845) (lf 693636809745448982) (lf 123709890928845) (lf 123709890928845)) (lf 3547567)) (node (node (lf 14026940557) (lf 963865985822670894) (lf 14026940557) (lf 14026940557)) (node (lf 8486466154191170060422) (lf 999877191997177868) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108541313192) (lf 7674737332057157451802) (lf 128108541313192) (lf 128108541313192)) (lf 3539321)) (node (node (lf 2214813719) (lf 1144016568389681206) (lf 2214813719) (lf 2214813719)) (node (lf 1712209) (lf 122055186432012) (lf 1712209) (lf 1712209)) (node (lf 111830139851395718072385586) (lf 4161208368) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1135006071070359604)) (node (node (lf 6862972516324592599178) (lf 981886981401952314) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48934106488855) (lf 1044957168870948878) (lf 48934106488855) (lf 48934106488855)) (lf 17114783983) (lf 1008923973335646294))) (node (node (node (lf 1646745) (lf 1144008871808794668) (lf 1646745) (lf 1646745)) (node (lf 1126002723126591642) (lf 9298140915524447191126) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843297) (lf 122055857274902) (lf 1843297) (lf 1843297)) (lf 3391829)) (node (node (lf 810731505810817156) (lf 1135006070465806388) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 15638012103) (lf 6051207673089068548108) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 107756703318048) (lf 1958059) (lf 1958059)) (lf 3539327)) (node (node (lf 3422871587) (lf 116556286296118) (lf 3422871587) (lf 3422871587)) (node (lf 5839167571) (lf 7674512145478718750734) (lf 5839167571) (lf 5839167571)) (node (lf 7852433461) (lf 972891874627551294) (lf 7852433461) (lf 7852433461)) (lf 139646903238710)) (node (node (lf 91277957943850287122169894) (lf 112158239735884) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609976533143) (lf 7231817312605183361044) (lf 122609976533143) (lf 122609976533143)) (lf 3260681) (lf 1135030260326170720)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6862972516317008347180) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148170899) (lf 1135019264605880396) (lf 12148170899) (lf 12148170899)) (node (lf 1008925627905638600) (lf 81367618945044) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3440941)) (node (node (lf 112711552868493) (lf 1135002771930923054) (lf 112711552868493) (lf 112711552868493)) (node (lf 8523341879) (lf 1144037459111116896) (lf 8523341879) (lf 8523341879)) (node (lf 15906709701) (lf 999913476552523798) (lf 15906709701) (lf 15906709701)) (lf 3490145)) (node (node (lf 3825475609) (lf 954862085102796852) (lf 3825475609) (lf 3825475609)) (node (lf 12249124497688531386436) (lf 76969035431948) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909359) (lf 1044942872669356064) (lf 909359) (lf 909359)) (lf 95666437537838)) (node (node (lf 783718705347707014) (lf 139646433427510) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12544182333624451366932) (lf 78068547059726) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 66527500640313) (lf 112159112495180))) (node (node (node (lf 172037) (lf 8486340038001930223660) (lf 172037) (lf 172037)) (node (lf 31339772796967) (lf 123153356161102) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610245001371) (lf 990899680093700116) (lf 122610245001371) (lf 122610245001371)) (lf 3277113)) (node (node (lf 1140973581) (lf 1035923578652573742) (lf 1140973581) (lf 1140973581)) (node (lf 117111747322053) (lf 14764761150) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805324288167) (lf 747682204699901978) (lf 135805324288167) (lf 135805324288167)) (lf 3359091)) (node (node (lf 119857170497674) (lf 9371981916323250487348) (lf 119857170497674) (lf 119857170497674)) (node (lf 130305886822541) (lf 882782497342357516) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657385143260479536) (lf 120957285367844) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 98964972617780)) (node (node (lf 3154485291) (lf 1144016568389845050) (lf 3154485291) (lf 3154485291)) (node (lf 134704738771093) (lf 936826793187852302) (lf 134704738771093) (lf 134704738771093)) (lf 208915598884980) (lf 1008922871206674437))) (node (node (node (lf 1187975) (lf 8265105209906579554348) (lf 1187975) (lf 1187975)) (node (lf 11511025036863824265240) (lf 981901275053113428) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1135030266232520916) (lf 7969687076654419230742) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3375437)) (node (node (lf 10134659219) (lf 981880384332185646) (lf 10134659219) (lf 10134659219)) (node (lf 5436416071) (lf 666609713886167052) (lf 5436416071) (lf 5436416071)) (node (lf 892971) (lf 990910675612794906) (lf 892971) (lf 892971)) (lf 3391869)) (node (node (lf 4228128791) (lf 981896874993221686) (lf 4228128791) (lf 4228128791)) (node (lf 6510223439) (lf 8560172032700990390284) (lf 6510223439) (lf 6510223439)) (node (lf 2023635) (lf 14898675760) (lf 2023635) (lf 2023635)) (lf 112159112134710)) (node (node (lf 11068532859376786292748) (lf 1008908579166224442) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12618104419007622332438) (lf 675621312126959636) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17114833121) (lf 1135024762768031830))) (node (node (node (lf 1006739467) (lf 810743595673223214) (lf 1006739467) (lf 1006739467)) (node (lf 12550840493) (lf 9298167937122211463254) (lf 12550840493) (lf 12550840493)) (node (lf 193520556703776) (lf 7674593214670058078230) (lf 193520556703776) (lf 193520556703776)) (lf 3408215)) (node (node (lf 1237015) (lf 9371783757939645825076) (lf 1237015) (lf 1237015)) (node (lf 14564335817) (lf 990874390789013516) (lf 14564335817) (lf 14564335817)) (node (lf 1941613) (lf 14898561056) (lf 1941613) (lf 1941613)) (lf 837764097616855084)) (node (node (lf 11476983971) (lf 1035945568885194806) (lf 11476983971) (lf 11476983971)) (node (lf 6107619411) (lf 675618011578810382) (lf 6107619411) (lf 6107619411)) (node (lf 2007221) (lf 122060286918718) (lf 2007221) (lf 2007221)) (lf 1008908580172857402)) (node (node (lf 96218677297294) (lf 8043735291414593568844) (lf 96218677297294) (lf 96218677297294)) (node (lf 9076798002144061571222) (lf 990876590349172756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162383) (lf 126451891093509)))) (node (node (node (node (lf 1138823) (lf 8264952087519248678956) (lf 1138823) (lf 1138823)) (node (lf 1482805) (lf 981901273039798350) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 972858889278455828) (lf 1794139) (lf 1794139)) (lf 3211569)) (node (node (lf 918828891648401540) (lf 7896044228741662457902) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 5033746499) (lf 936825694951440396) (lf 5033746499) (lf 5033746499)) (node (lf 15637979301) (lf 738675003700281370) (lf 15637979301) (lf 15637979301)) (lf 3457383)) (node (node (lf 14563877015) (lf 8486466143189543338036) (lf 14563877015) (lf 14563877015)) (node (lf 12249124497688531337228) (lf 891789696731185164) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523735119) (lf 1044943972181000224) (lf 8523735119) (lf 8523735119)) (lf 954858787440328750)) (node (node (lf 3288670247) (lf 7896125300132025040954) (lf 3288670247) (lf 3288670247)) (node (lf 12544308436063486509076) (lf 972855590743441422) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 113643491687329514818043960) (lf 117656670355534))) (node (node (node (lf 1220741) (lf 7896125292435443646508) (lf 1220741) (lf 1220741)) (node (lf 65425170178103) (lf 1135033558256894030) (lf 65425170178103) (lf 65425170178103)) (node (lf 9224362949183415074970) (lf 990910675210141716) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3440955)) (node (node (lf 2214731789) (lf 7896161322331974303790) (lf 2214731789) (lf 2214731789)) (node (lf 47834058006599) (lf 122060287008856) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108016365787996358) (lf 120956614279194) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3506547)) (node (node (lf 2214813717) (lf 918836583665713206) (lf 2214813717) (lf 2214813717)) (node (lf 8707800064226900869260) (lf 1044912086343614476) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958547) (lf 91263223595046) (lf 958547) (lf 958547)) (lf 963869285229969460)) (node (node (lf 90067113590792198824411146) (lf 954865383637680186) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9003002018649834406084) (lf 1044913185855356942) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2072813) (lf 1035944469373550597))) (node (node (node (lf 1187973) (lf 8265123224305089069100) (lf 1187973) (lf 1187973)) (node (lf 11585104751532957909034) (lf 1008922872817385556) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123710025195735) (lf 747680004065984534) (lf 123710025195735) (lf 123710025195735)) (lf 3490125)) (node (node (lf 10403111059) (lf 9298167915131978907694) (lf 10403111059) (lf 10403111059)) (node (lf 5973286981) (lf 7305577262904345001996) (lf 5973286981) (lf 5973286981)) (node (lf 811083) (lf 90163711868960) (lf 811083) (lf 811083)) (lf 3506557)) (node (node (lf 4228079631) (lf 1144026463994478646) (lf 4228079631) (lf 4228079631)) (node (lf 101553310987325458780586000) (lf 8560226075896518934540) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1728691) (lf 14764458040) (lf 1728691) (lf 1728691)) (lf 116557292929078)) (node (node (lf 11611185293) (lf 9298194943326812946490) (lf 11611185293) (lf 11611185293)) (node (lf 122610110881991) (lf 990874391325884436) (lf 122610110881991) (lf 122610110881991)) (lf 17047716064) (lf 119855693889626))) (node (node (node (lf 13624254603) (lf 8264952088618760306734) (lf 13624254603) (lf 13624254603)) (node (lf 2072757) (lf 1144031961552978006) (lf 2072757) (lf 2072757)) (node (lf 123710025212113) (lf 122055857405974) (lf 123710025212113) (lf 123710025212113)) (lf 3277145)) (node (node (lf 83573018345606) (lf 8265060178308352278580) (lf 83573018345606) (lf 83573018345606)) (node (lf 5302231115) (lf 6125012663782550487052) (lf 5302231115) (lf 5302231115)) (node (lf 8389501005) (lf 118753161838624) (lf 8389501005) (lf 8389501005)) (lf 963864887183458348)) (node (node (lf 1351717) (lf 1008926169741606966) (lf 1351717) (lf 1351717)) (node (lf 14698586323) (lf 675618013592076302) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 8560226106682844512324) (lf 8121147479) (lf 8121147479)) (lf 1135009369605242938)) (node (node (lf 130853629116558) (lf 9371900864724097204300) (lf 130853629116558) (lf 130853629116558)) (node (lf 1777753) (lf 81367081943060) (lf 1777753) (lf 1777753)) (lf 3195157) (lf 1144040757645852679)))) (node (node (node (node (lf 1204363) (lf 918828887084285996) (lf 1204363) (lf 1204363)) (node (lf 11363716797751741530132) (lf 1144030862041055310) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12765696388194831515674) (lf 972858889278521364) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227955)) (node (node (lf 5301985295) (lf 9297996778346138517550) (lf 5301985295) (lf 5301985295)) (node (lf 13624729795) (lf 84669039624218) (lf 13624729795) (lf 13624729795)) (node (lf 134155989450916) (lf 84666556350490) (lf 134155989450916) (lf 134155989450916)) (lf 3539307)) (node (node (lf 483355) (lf 8265123228703135580212) (lf 483355) (lf 483355)) (node (lf 112713566560397) (lf 122055186186252) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 120960775290912) (lf 16040911023) (lf 16040911023)) (lf 1008901982968873006)) (node (node (lf 3825541157) (lf 918836586618650682) (lf 3825541157) (lf 3825541157)) (node (lf 121510330785989) (lf 7674584203072756809742) (lf 121510330785989) (lf 121510330785989)) (lf 1007675) (lf 126450682937349))) (node (node (node (lf 188423) (lf 9371864818334892130348) (lf 188423) (lf 188423)) (node (lf 93696104730989123407855638) (lf 1144052852273938510) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103322218715) (lf 1044957169273602068) (lf 139103322218715) (lf 139103322218715)) (lf 3162431)) (node (node (lf 5436088337) (lf 9298113871936450363438) (lf 5436088337) (lf 5436088337)) (node (lf 127008023060679) (lf 639588116121894924) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 122056125956122) (lf 1908841) (lf 1908841)) (lf 3424633)) (node (node (lf 1279039888104259596) (lf 981886979388424246) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 44535523106831) (lf 120955674755084) (lf 44535523106831) (lf 44535523106831)) (node (lf 974899) (lf 1044926379994841126) (lf 974899) (lf 974899)) (lf 1035926877187244037)) (node (node (lf 12550791339) (lf 9298122885732774887482) (lf 12550791339) (lf 12550791339)) (node (lf 9003002017000365523092) (lf 999913476015652878) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14093884496544902529086) (lf 1144030862511161428))) (node (node (node (lf 1253521) (lf 1008900882584829996) (lf 1253521) (lf 1253521)) (node (lf 94905178124557991190806554) (lf 1135023662652391508) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123160269373654) (lf 891795194289324054) (lf 123160269373654) (lf 123160269373654)) (lf 3457359)) (node (node (lf 14161240211) (lf 9372080992216517935150) (lf 14161240211) (lf 14161240211)) (node (lf 7047159881) (lf 999880490532110348) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 91263223513120) (lf 1958125) (lf 1958125)) (lf 3408255)) (node (node (lf 1288063580436119566) (lf 138546787237942) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 123159329734800) (lf 5682263785514463297550) (lf 123159329734800) (lf 123159329734800)) (node (lf 8121131093) (lf 127558247841848) (lf 8121131093) (lf 8121131093)) (lf 126450682740741)) (node (node (lf 1433647) (lf 9372080998813587701818) (lf 1433647) (lf 1433647)) (node (lf 135804250415255) (lf 6125012668180596998164) (lf 135804250415255) (lf 135804250415255)) (lf 3383707) (lf 123153356161029))) (node (node (node (lf 11476885643) (lf 837765192095285294) (lf 11476885643) (lf 11476885643)) (node (lf 34638576148527) (lf 9371954915616207143002) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321425) (lf 122055857471510) (lf 15101321425) (lf 15101321425)) (lf 3473755)) (node (node (lf 1253401) (lf 981883680853704756) (lf 1253401) (lf 1253401)) (node (lf 14698520779) (lf 7231817308207136849932) (lf 14698520779) (lf 14698520779)) (node (lf 1941709) (lf 114354578505760) (lf 1941709) (lf 1941709)) (lf 1035922479140667399)) (node (node (lf 6641602578041397330052) (lf 1035951066443415606) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14430134467) (lf 999881590177972238) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 122060556255302) (lf 8523800631) (lf 8523800631)) (lf 112159246368844)) (node (node (lf 11215841098488869093392) (lf 9371909871923351961676) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769429) (lf 891794094777696276) (lf 66526963769429) (lf 66526963769429)) (lf 3440925) (lf 138547525812344))))) (node (node (node (node (node (lf 548871) (lf 1144052852877934716) (lf 548871) (lf 548871)) (node (lf 92484965266054652776169490) (lf 1008918474770874444) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 123709622509781) (lf 1044916484389994516) (lf 123709622509781) (lf 123709622509781)) (lf 3490079)) (node (node (lf 81000834017446539126980612) (lf 1008901980485500974) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8523341883) (lf 1035951067651424352) (lf 8523341883) (lf 8523341883)) (node (lf 1013431976714764496) (lf 1044917583901868054) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3408225)) (node (node (lf 2214797333) (lf 7896161325630509187124) (lf 2214797333) (lf 2214797333)) (node (lf 1679437) (lf 999883789067042828) (lf 1679437) (lf 1679437)) (node (lf 909415) (lf 891820483057057824) (lf 909415) (lf 909415)) (lf 1144008872278605868)) (node (node (lf 88858040197222780681601030) (lf 1135033558256894006) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933972369429) (lf 990876589946519566) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114783959) (lf 1044956073788506192) (lf 17114783959) (lf 17114783959)) (lf 1008918475777507404))) (node (node (node (lf 1597603) (lf 94566053494828) (lf 1597603) (lf 1597603)) (node (lf 12148056213) (lf 1135026961187029070) (lf 12148056213) (lf 12148056213)) (node (lf 121510733439131) (lf 120956211675156) (lf 121510733439131) (lf 121510733439131)) (lf 3408183)) (node (node (lf 95667176464518) (lf 963865983540903982) (lf 95667176464518) (lf 95667176464518)) (node (lf 117111747289283) (lf 14764761144) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563297027211302) (lf 120956614082586) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457393)) (node (node (lf 120409073868947) (lf 1008905280631341108) (lf 120409073868947) (lf 120409073868947)) (node (lf 130306155323533) (lf 7969732107153134878732) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315529777) (lf 127558247841824) (lf 7315529777) (lf 7315529777)) (lf 1144009971790233646)) (node (node (lf 15637749927) (lf 1035930175722340410) (lf 15637749927) (lf 15637749927)) (node (lf 121510599237781) (lf 122055320535054) (lf 121510599237781) (lf 121510599237781)) (lf 2072701) (lf 138547525812302))) (node (node (node (lf 1368199) (lf 8265096202707324796972) (lf 1368199) (lf 1368199)) (node (lf 66524279136309) (lf 9371909876321398472788) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103322218709) (lf 693636810148102166) (lf 139103322218709) (lf 139103322218709)) (lf 3227973)) (node (node (lf 114358941237388) (lf 9298122879135705120814) (lf 114358941237388) (lf 114358941237388)) (node (lf 1035945575462789254) (lf 666609712812425228) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 909421) (lf 990900780007997466) (lf 909421) (lf 909421)) (lf 3187075)) (node (node (lf 2214813711) (lf 112155421147190) (lf 2214813711) (lf 2214813711)) (node (lf 53331750412365) (lf 1044912086343729164) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023669) (lf 14764408880) (lf 2023669) (lf 2023669)) (lf 1135006071204577332)) (node (node (lf 1417261) (lf 9298140900131284402234) (lf 1417261) (lf 1417261)) (node (lf 12618104419557713788998) (lf 5682272796012252938260) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 17114783967) (lf 1035945568885194757))) (node (node (node (lf 1646761) (lf 9372080991117006307372) (lf 1646761) (lf 1646761)) (node (lf 1532085) (lf 9371927891819419615318) (lf 1532085) (lf 1532085)) (node (lf 53332287299617) (lf 1044917583901622294) (lf 53332287299617) (lf 53332287299617)) (lf 3424597)) (node (node (lf 954846693886673028) (lf 8264979113515059462196) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 14027399365) (lf 6124994649384040972300) (lf 14027399365) (lf 14027399365)) (node (lf 2056363) (lf 114354578391072) (lf 2056363) (lf 2056363)) (lf 783720902088310828)) (node (node (lf 11208532131) (lf 1135023662652096566) (lf 11208532131) (lf 11208532131)) (node (lf 6107603027) (lf 990873291411587086) (lf 6107603027) (lf 6107603027)) (node (lf 2072821) (lf 120960238354494) (lf 2072821) (lf 2072821)) (lf 102263507501114)) (node (node (lf 91277957943850287122169870) (lf 1135019264605536332) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804653068439) (lf 7305604288900155785236) (lf 135804653068439) (lf 135804653068439)) (lf 3293449) (lf 1135030260460388448)))) (node (node (node (node (lf 1138821) (lf 783720901215895596) (lf 1138821) (lf 1138821)) (node (lf 12550824099) (lf 1144026463994839116) (lf 12550824099) (lf 12550824099)) (node (lf 1008925627905638552) (lf 81368021598228) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3457325)) (node (node (lf 774698310208405636) (lf 7527109347266800336942) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8523341871) (lf 1135033558257041510) (lf 8523341871) (lf 8523341871)) (node (lf 15906709669) (lf 999917874599100438) (lf 15906709669) (lf 15906709669)) (lf 3514795)) (node (node (lf 5972959257) (lf 9298113875234985246772) (lf 5972959257) (lf 5972959257)) (node (lf 12248998395249496195084) (lf 76969572302860) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523735143) (lf 936857579513495584) (lf 8523735143) (lf 8523735143)) (lf 837765197128482862)) (node (node (lf 8486285992611741450374) (lf 1144052852273938486) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12544308436063486623764) (lf 78069083930638) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 13872496543863466164312) (lf 1135019265209892940))) (node (node (node (lf 303109) (lf 837764096744439852) (lf 303109) (lf 303109)) (node (lf 31339772796951) (lf 1135030259721961550) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029675210) (lf 990900779605344276) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3309881)) (node (node (lf 2214731791) (lf 95665565319214) (lf 2214731791) (lf 2214731791)) (node (lf 14295867589) (lf 972891875365814352) (lf 14295867589) (lf 14295867589)) (node (lf 128108608413863) (lf 84666556481562) (lf 128108608413863) (lf 128108608413863)) (lf 3391859)) (node (node (lf 119859250946194) (lf 1135006070466347060) (lf 119859250946194) (lf 119859250946194)) (node (lf 130306960629901) (lf 936825693676109836) (lf 130306960629901) (lf 130306960629901)) (node (lf 1657385143260282928) (lf 990899681167441956) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 98965106835508)) (node (node (lf 3020251171) (lf 8043735281518988918842) (lf 3020251171) (lf 3020251171)) (node (lf 121510330671253) (lf 972855590743687182) (lf 121510330671253) (lf 121510330671253)) (lf 208915598884972) (lf 1008922873689800788))) (node (node (node (lf 1253511) (lf 8486466138791496826924) (lf 1253511) (lf 1253511)) (node (lf 11511308765289750265880) (lf 9298140914424935563348) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1135030266232520908) (lf 990876590483390486) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3391821)) (node (node (lf 10403094675) (lf 9298140893534214635566) (lf 10403094675) (lf 10403094675)) (node (lf 5973286983) (lf 666609714423037964) (lf 5973286983) (lf 5973286983)) (node (lf 909411) (lf 122060555894810) (lf 909411) (lf 909411)) (lf 3416479)) (node (node (lf 4228128783) (lf 1008918473160097846) (lf 4228128783) (lf 4228128783)) (node (lf 5436448841) (lf 990900779068473356) (lf 5436448841) (lf 5436448841)) (node (lf 2023603) (lf 936856480001851440) (lf 2023603) (lf 2023603)) (lf 8926117942)) (node (node (lf 11068532857727317475340) (lf 9298167921729048674362) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 122610110882003) (lf 7305586274501646270484) (lf 122610110882003) (lf 122610110882003)) (lf 2089213) (lf 1135024762902249558))) (node (node (node (lf 9597722763) (lf 7822230230848925761582) (lf 9597722763) (lf 9597722763)) (node (lf 16980074677) (lf 1035945570093285462) (lf 16980074677) (lf 16980074677)) (node (lf 1585320401054597152) (lf 990883187553255446) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3424599)) (node (node (lf 5838921751) (lf 918833285265195060) (lf 5838921751) (lf 5838921751)) (node (lf 15638077641) (lf 999881590043754508) (lf 15638077641) (lf 15638077641)) (node (lf 1024109) (lf 127550328537120) (lf 1024109) (lf 1024109)) (lf 918828890909671468)) (node (node (lf 12013854883) (lf 117655797940278) (lf 12013854883) (lf 12013854883)) (node (lf 5839151171) (lf 6124994650483552600078) (lf 5839151171) (lf 5839151171)) (node (lf 2023543) (lf 14899970110) (lf 2023543) (lf 2023543)) (lf 102262634921989)) (node (node (lf 130853629149350) (lf 8486457149184428113996) (lf 130853629149350) (lf 130853629149350)) (node (lf 9076770979996205891734) (lf 999883789603913748) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211535) (lf 1135033558256893957)))) (node (node (node (node (lf 1204359) (lf 810742498980167724) (lf 1204359) (lf 1204359)) (node (lf 31339638579221) (lf 1008922871206674510) (lf 31339638579221) (lf 31339638579221)) (node (lf 1558312547387064394) (lf 120956211560468) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3244337)) (node (node (lf 1171471) (lf 8043618181331607306286) (lf 1171471) (lf 1171471)) (node (lf 5570617411) (lf 122055723606036) (lf 5570617411) (lf 5570617411)) (node (lf 134156258181316) (lf 747682203089240090) (lf 134156258181316) (lf 134156258181316)) (lf 3359083)) (node (node (lf 14563877013) (lf 963869284357554228) (lf 14563877013) (lf 14563877013)) (node (lf 114912724082885) (lf 936825693675978764) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735087) (lf 120960238354464) (lf 8523735087) (lf 8523735087)) (lf 963865986695086126)) (node (node (lf 3825541159) (lf 8043699252721969889338) (lf 3825541159) (lf 3825541159)) (node (lf 121510599237843) (lf 120955808776206) (lf 121510599237843) (lf 121510599237843)) (lf 1024123) (lf 117656804573262))) (node (node (node (lf 1351813) (lf 8265060173910305767468) (lf 1351813) (lf 1351813)) (node (lf 31339772698647) (lf 1144040757645852750) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956382669815962) (lf 999917874464882708) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3473723)) (node (node (lf 3288473613) (lf 8043735274921919152174) (lf 3288473613) (lf 3288473613)) (node (lf 56630687948871) (lf 5682236762817187397644) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108016365787996326) (lf 936833390257618970) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3252619)) (node (node (lf 2214813709) (lf 102259816349750) (lf 2214813709) (lf 2214813709)) (node (lf 8707854109071898132620) (lf 76969975152652) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958515) (lf 1044926379994775590) (lf 958515) (lf 958515)) (lf 981883683739484212)) (node (node (lf 11745468587) (lf 9371900854828492554298) (lf 11745468587) (lf 11745468587)) (node (lf 8117540287063797563540) (lf 990900779202691086) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2072797) (lf 116556286296069))) (node (node (node (lf 1253509) (lf 981879284820557868) (lf 1253509) (lf 1253509)) (node (lf 11585104751532957909018) (lf 9298167936022699835476) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862875) (lf 82466593570838) (lf 140202833862875) (lf 140202833862875)) (lf 3359055)) (node (node (lf 12013723795) (lf 9298194936729743179822) (lf 12013723795) (lf 12013723795)) (node (lf 7047028805) (lf 7674512144379207122956) (lf 7047028805) (lf 7047028805)) (node (lf 811051) (lf 90164114522144) (lf 811051) (lf 811051)) (lf 3539325)) (node (node (lf 4228046863) (lf 119852807864374) (lf 4228046863) (lf 4228046863)) (node (lf 123159329734856) (lf 990910674673270796) (lf 123159329734856) (lf 123159329734856)) (node (lf 1126035163149123762) (lf 120959567183928) (lf 1126035163149123762) (lf 1126035163149123762)) (lf 119855693643830)) (node (node (lf 15906218149) (lf 9371981919621785370682) (lf 15906218149) (lf 15906218149)) (node (lf 135804653084887) (lf 999881590580625428) (lf 135804653084887) (lf 135804653084887)) (lf 3162371) (lf 1135026961791287386))) (node (node (node (lf 10403045515) (lf 810743598491795502) (lf 10403045515) (lf 10403045515)) (node (lf 2072749) (lf 9372081014206750490710) (lf 2072749) (lf 2072749)) (node (lf 15101321437) (lf 82467533291542) (lf 15101321437) (lf 15101321437)) (lf 3359067)) (node (node (lf 963853893275631750) (lf 918833288083767348) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 6107537483) (lf 693631311650439180) (lf 6107537483) (lf 6107537483)) (node (lf 8389500973) (lf 14764408864) (lf 8389500973) (lf 8389500973)) (lf 1008900883457245228)) (node (node (lf 11611185315) (lf 119854821228598) (lf 11611185315) (lf 11611185315)) (node (lf 14295916739) (lf 7305586271203111387150) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 8560262135479863541828) (lf 8121147447) (lf 8121147447)) (lf 1135009369739460666)) (node (node (lf 1071952929991475342) (lf 8265105227498765598796) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53332287348821) (lf 81367618813972) (lf 53332287348821) (lf 53332287348821)) (lf 3162391) (lf 138546787581957)))) (node (node (node (node (lf 1335435) (lf 94563234922540) (lf 1335435) (lf 1335435)) (node (lf 11363716796102272647188) (lf 1008923970718318670) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12765696388194831515674) (lf 120956211626004) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3375413)) (node (node (lf 81605370723237347941498886) (lf 9371783754641110941742) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 14161600707) (lf 118753900298272) (lf 14161600707) (lf 14161600707)) (node (lf 134156257886372) (lf 882790193923620890) (lf 134156257886372) (lf 134156257886372)) (lf 3285391)) (node (node (lf 745499) (lf 981883682867068980) (lf 745499) (lf 745499)) (node (lf 121509793849485) (lf 1044912086343483404) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114718383) (lf 122060286918688) (lf 17114718383) (lf 17114718383)) (lf 1035923578652311557)) (node (node (lf 3825606697) (lf 9298077849736501100602) (lf 3825606697) (lf 3825606697)) (node (lf 121510330785941) (lf 990883187016384526) (lf 121510330785941) (lf 121510330785941)) (lf 2072827) (lf 8053702661))) (node (node (node (lf 319495) (lf 1008900880974069804) (lf 319495) (lf 319495)) (node (lf 93696104703966975552176150) (lf 8043744303011894837332) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 121510733455565) (lf 693636808134836246) (lf 121510733455565) (lf 121510733455565)) (lf 3244351)) (node (node (lf 5436219409) (lf 9371900848231422787630) (lf 5436219409) (lf 5436219409)) (node (lf 127008023044291) (lf 639588117061419020) (lf 127008023044291) (lf 127008023044291)) (node (lf 8121032807) (lf 1044919782925123610) (lf 8121032807) (lf 8121032807)) (lf 3449251)) (node (node (lf 156132798840852) (lf 1008908577555300406) (lf 156132798840852) (lf 156132798840852)) (node (lf 12322920481182758551622) (lf 122055186382860) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 811091) (lf 936839987327385638) (lf 811091) (lf 811091)) (lf 98964099989509)) (node (node (lf 11745452171) (lf 9371909862027747311674) (lf 11745452171) (lf 11745452171)) (node (lf 9003002018649834291348) (lf 990910674807488526) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1720444884832141374) (lf 1008923970718318597))) (node (node (node (lf 1384593) (lf 9298167914032467279916) (lf 1384593) (lf 1384593)) (node (lf 12550824107) (lf 1144030862041350228) (lf 12550824107) (lf 12550824107)) (node (lf 139653010940122) (lf 936831191234117654) (lf 139653010940122) (lf 139653010940122)) (lf 3490127)) (node (node (lf 1220629) (lf 837768490630168628) (lf 1220629) (lf 1220629)) (node (lf 13490512069) (lf 8559955859918876213260) (lf 13490512069) (lf 13490512069)) (node (lf 1941707) (lf 91263626166304) (lf 1941707) (lf 1941707)) (lf 3441023)) (node (node (lf 1288063580033433614) (lf 139646433083446) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 123159329702032) (lf 666610812324053006) (lf 123159329702032) (lf 123159329702032)) (node (lf 8121131061) (lf 936856480001851454) (lf 8121131061) (lf 8121131061)) (lf 8926462006)) (node (node (lf 34637904994343) (lf 954875276826361932) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609976631495) (lf 693635709696950292) (lf 122609976631495) (lf 122609976631495)) (lf 3178761) (lf 123154228772960))) (node (node (node (lf 13624369291) (lf 918829986595913774) (lf 13624369291) (lf 13624369291)) (node (lf 4228341815) (lf 9298194960918998990938) (lf 4228341815) (lf 4228341815)) (node (lf 123709890961617) (lf 936831191234363414) (lf 123709890961617) (lf 123709890961617)) (lf 3490139)) (node (node (lf 1677910037) (lf 1008905279020580916) (lf 1677910037) (lf 1677910037)) (node (lf 13758980235) (lf 7305604284502109274124) (lf 13758980235) (lf 13758980235)) (node (lf 1941677) (lf 118753161887776) (lf 1941677) (lf 1941677)) (lf 94566053412869)) (node (node (lf 1368103) (lf 123153356161078) (lf 1368103) (lf 1368103)) (node (lf 14430134419) (lf 8559964868217642598414) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 990910679236673616) (lf 7986798679) (lf 7986798679)) (lf 954875280114745420)) (node (node (lf 1466419) (lf 981896877006602316) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 936830091722489876) (lf 66526963769417) (lf 66526963769417)) (lf 3473693) (lf 139646433427461))))) (node (node (node (node (node (lf 548883) (lf 6641611587432091074604) (lf 548883) (lf 548883)) (node (lf 12550840499) (lf 9298167931624653324364) (lf 12550840499) (lf 12550840499)) (node (lf 119311441764553) (lf 7231862348601457147924) (lf 119311441764553) (lf 119311441764553)) (lf 3162407)) (node (node (lf 112709673787531) (lf 1035923578652377134) (lf 112709673787531) (lf 112709673787531)) (node (lf 4228309039) (lf 9298194964217533874272) (lf 4228309039) (lf 4228309039)) (node (lf 843875) (lf 999907978994302998) (lf 843875) (lf 843875)) (lf 3440993)) (node (node (lf 3825410069) (lf 8043735278220454035508) (lf 3825410069) (lf 3825410069)) (node (lf 42336231399437) (lf 8559982881516640485388) (lf 42336231399437) (lf 42336231399437)) (node (lf 1040495) (lf 936856480001851424) (lf 1040495) (lf 1040495)) (lf 1144008871808172039)) (node (node (lf 88859811120685952419553286) (lf 1144040757645852726) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933972254741) (lf 999883789201260558) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 122060556402776) (lf 16577781975) (lf 16577781975)) (lf 1035940071326973957))) (node (node (node (lf 7158066364012550996100) (lf 1135001672419295276) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1098977826827436180) (lf 1144034160575987790) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 121510733373595) (lf 122055723302932) (lf 121510733373595) (lf 121510733373595)) (lf 3424567)) (node (node (lf 95667109314694) (lf 981880382318821422) (lf 95667109314694) (lf 95667109314694)) (node (lf 13758931139) (lf 14764957752) (lf 13758931139) (lf 13758931139)) (node (lf 131407277777095) (lf 122056125710362) (lf 131407277777095) (lf 131407277777095)) (lf 3482023)) (node (node (lf 120409073868939) (lf 9298167918430513791028) (lf 120409073868939) (lf 120409073868939)) (node (lf 130306960629957) (lf 747674508118507532) (lf 130306960629957) (lf 130306960629957)) (node (lf 7047094321) (lf 120957285302308) (lf 7047094321) (lf 7047094321)) (lf 918833288956182580)) (node (node (lf 15637749925) (lf 102262635085882) (lf 15637749925) (lf 15637749925)) (node (lf 134704738771141) (lf 78069486780430) (lf 134704738771141) (lf 134704738771141)) (lf 1711436586065756268) (lf 139646903238734))) (node (node (node (lf 1630343) (lf 954857687056285740) (lf 1630343) (lf 1630343)) (node (lf 66524279136281) (lf 8265123246295321624660) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053717709) (lf 7305604289999667413014) (lf 139103053717709) (lf 139103053717709)) (lf 3342661)) (node (node (lf 1204243) (lf 9371909855430677545006) (lf 1204243) (lf 1204243)) (node (lf 1646665) (lf 6051198665889813790732) (lf 1646665) (lf 1646665)) (node (lf 893027) (lf 990906277566218266) (lf 893027) (lf 893027)) (lf 3219847)) (node (node (lf 4228128795) (lf 954875276826345526) (lf 4228128795) (lf 4228128795)) (node (lf 5436465229) (lf 7969876222341210996748) (lf 5436465229) (lf 5436465229)) (node (lf 2007251) (lf 127550328602672) (lf 2007251) (lf 2007251)) (lf 1144013270325116980)) (node (node (lf 26941055082509) (lf 9371927876426256826426) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104419557713788950) (lf 675621310113693716) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 17114718431) (lf 117655797940229))) (node (node (node (lf 7379454317793767374980) (lf 810743594062610478) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1532077) (lf 8486511197877514797142) (lf 1532077) (lf 1532077)) (node (lf 193520556769360) (lf 738672806421889046) (lf 193520556769360) (lf 193520556769360)) (lf 3473749)) (node (node (lf 954862087049461892) (lf 8486340042399976734772) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 14564270277) (lf 675616914080448524) (lf 14564270277) (lf 14564270277)) (node (lf 1663147) (lf 118753161773088) (lf 1663147) (lf 1663147)) (lf 810742499852582956)) (node (node (lf 11476967587) (lf 1144030862041055286) (lf 11476967587) (lf 11476967587)) (node (lf 5704933443) (lf 999880490666328078) (lf 5704933443) (lf 5704933443)) (node (lf 16980549845) (lf 122059749982270) (lf 16980549845) (lf 16980549845)) (lf 954865384510095418)) (node (node (lf 96218744414351) (lf 1144026463994495052) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061571270) (lf 7674539170375017906196) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326217) (lf 1144037459580928096)))) (node (node (node (node (lf 1204357) (lf 9297942734051098345516) (lf 1204357) (lf 1204357)) (node (lf 12550824083) (lf 9372081008709192351820) (lf 12550824083) (lf 12550824083)) (node (lf 1008925627905540248) (lf 882786895388868628) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3359023)) (node (node (lf 918813498284261508) (lf 837765193437495342) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11732696719070832541742) (lf 9372081023002843512934) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 16443580613) (lf 122060555862038) (lf 16443580613) (lf 16443580613)) (lf 3359079)) (node (node (lf 5973155865) (lf 9371900851529957670964) (lf 5973155865) (lf 5973155865)) (node (lf 12249124497688531386380) (lf 76969974956044) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449927759) (lf 120959567183904) (lf 7449927759) (lf 7449927759)) (lf 918829990421299246)) (node (node (lf 1035920284480454790) (lf 918836583800078394) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 102762974708232082422267924) (lf 78069486583822) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 13872496543863466164280) (lf 1144026464464650316))) (node (node (node (lf 565253) (lf 9371783753541599313964) (lf 565253) (lf 565253)) (node (lf 34638441930791) (lf 1144037459110920270) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956933029675162) (lf 990906277163565076) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3359035)) (node (node (lf 3288473615) (lf 1135002771931119662) (lf 3288473615) (lf 3288473615)) (node (lf 7822338331541218279556) (lf 120960238510160) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143297191) (lf 120956614213658) (lf 131407143297191) (lf 131407143297191)) (lf 3424627)) (node (node (lf 119859250946186) (lf 1144013269855305780) (lf 119859250946186) (lf 119859250946186)) (node (lf 8707854109071898132676) (lf 972854491231944716) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974965) (lf 7969930278730879074340) (lf 974965) (lf 974965)) (lf 954862085975212084)) (node (node (lf 3959791659) (lf 8265096210403906191418) (lf 3959791659) (lf 3959791659)) (node (lf 134705007206549) (lf 120955809021966) (lf 134705007206549) (lf 134705007206549)) (lf 1711436586065756268) (lf 1008922871206674439))) (node (node (node (lf 1384583) (lf 963864886311043116) (lf 1384583) (lf 1384583)) (node (lf 11511308765289616048152) (lf 9371927890719907987540) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1135028616763703500) (lf 999883789738131478) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 3440973)) (node (node (lf 12013707411) (lf 8486511175887282241582) (lf 12013707411) (lf 12013707411)) (node (lf 7047028807) (lf 666609714825691148) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 1044956070164627482) (lf 909387) (lf 909387)) (lf 3441021)) (node (node (lf 1812127759) (lf 112158239719478) (lf 1812127759) (lf 1812127759)) (node (lf 6510223437) (lf 990906276626694156) (lf 6510223437) (lf 6510223437)) (node (lf 2056403) (lf 972891874627551280) (lf 2056403) (lf 2056403)) (lf 9060335670)) (node (node (lf 11611234469) (lf 9371954898024021098554) (lf 11611234469) (lf 11611234469)) (node (lf 119311441748167) (lf 7674521155976508391444) (lf 119311441748167) (lf 119311441748167)) (lf 2089185) (lf 1035947767908483077))) (node (node (node (lf 10403029131) (lf 7896017207143898185774) (lf 10403029131) (lf 10403029131)) (node (lf 16980074669) (lf 9298194958719975735382) (lf 16980074669) (lf 16980074669)) (node (lf 1585320401054597152) (lf 999890386807996438) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3490135)) (node (node (lf 84023517546404981246148614) (lf 7822338320538517733428) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 15638143177) (lf 8559964867118130970636) (lf 15638143177) (lf 15638143177)) (node (lf 893005) (lf 4161208352) (lf 893005) (lf 893005)) (lf 94566926106668)) (node (node (lf 12013887651) (lf 1135024762163740726) (lf 12013887651) (lf 12013887651)) (node (lf 5839151123) (lf 675618012652552206) (lf 5839151123) (lf 5839151123)) (node (lf 8523817079) (lf 7674737355146901635140) (lf 8523817079) (lf 8523817079)) (lf 102263507845178)) (node (node (lf 1071952929991475342) (lf 954875279242330188) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076798002144061472918) (lf 8559982885914686996500) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244303) (lf 1135033558995271782)))) (node (node (node (node (lf 1335431) (lf 9371756731943835041836) (lf 1335431) (lf 1335431)) (node (lf 31339638464533) (lf 116556286296142) (lf 31339638464533) (lf 31339638464533)) (node (lf 1558312547387064346) (lf 122055723188244) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3260721)) (node (node (lf 5301739535) (lf 8264979110216524578862) (lf 5301739535) (lf 5301739535)) (node (lf 13356277955) (lf 972859989528608790) (lf 13356277955) (lf 13356277955)) (node (lf 134156258181284) (lf 84665616826394) (lf 134156258181284) (lf 134156258181284)) (lf 3391851)) (node (node (lf 118757524684948) (lf 9298122882434240004148) (lf 118757524684948) (lf 118757524684948)) (node (lf 121510062301387) (lf 972854491231813644) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449731119) (lf 122059749982240) (lf 7449731119) (lf 7449731119)) (lf 981880385204600878)) (node (node (lf 7046766631) (lf 8265060181606887161914) (lf 7046766631) (lf 7046766631)) (node (lf 119311307530437) (lf 122055320403982) (lf 119311307530437) (lf 119311307530437)) (lf 1040507) (lf 123154228576334))) (node (node (node (lf 1613957) (lf 918828890037256236) (lf 1613957) (lf 1613957)) (node (lf 34638307581975) (lf 138546787582030) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709890978005) (lf 122060555845652) (lf 123709890978005) (lf 123709890978005)) (lf 3506491)) (node (node (lf 5435957261) (lf 8265096203806836424750) (lf 5435957261) (lf 5435957261)) (node (lf 98530627489893313900199942) (lf 639588115048153100) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108013067185733798) (lf 972862187813453850) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3375481)) (node (node (lf 1812111373) (lf 954865381221548086) (lf 1812111373) (lf 1812111373)) (node (lf 8707854107422429315212) (lf 882782497342423052) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 936839987327336486) (lf 974947) (lf 974947)) (lf 1008905281503756340)) (node (node (lf 11611234467) (lf 8265105217603160948794) (lf 11611234467) (lf 11611234467)) (node (lf 9003002018649834406036) (lf 999907978457432078) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2089087) (lf 116557159006292))) (node (node (node (lf 1384581) (lf 9298140892434703007788) (lf 1384581) (lf 1384581)) (node (lf 11585104751532957843482) (lf 9371954912317672259668) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140202833862871) (lf 82467130441750) (lf 140202833862871) (lf 140202833862871)) (lf 3408207)) (node (node (lf 14161207443) (lf 1135002771931463726) (lf 14161207443) (lf 14161207443)) (node (lf 5973352521) (lf 7969660049559096819724) (lf 5973352521) (lf 5973352521)) (node (lf 614443) (lf 120957285204000) (lf 614443) (lf 614443)) (lf 3359103)) (node (node (lf 1288047087359016974) (lf 123151745400886) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 1008921229187940496) (lf 122060555780108) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007157) (lf 122059078811704) (lf 2007157) (lf 2007157)) (lf 123154228576310)) (node (node (lf 15906218125) (lf 1135009369001230394) (lf 15906218125) (lf 15906218125)) (node (lf 122610110881943) (lf 8559964871516177481748) (lf 122610110881943) (lf 122610110881943)) (lf 3416479) (lf 1144034161046044762))) (node (node (node (lf 11476787339) (lf 9297969756748374245422) (lf 11476787339) (lf 11476787339)) (node (lf 16980025517) (lf 1008926171352268890) (lf 16980025517) (lf 16980025517)) (node (lf 123710025179345) (lf 936831191234314262) (lf 123710025179345) (lf 123710025179345)) (lf 3391835)) (node (node (lf 117657945956486) (lf 9298077846437966217268) (lf 117657945956486) (lf 117657945956486)) (node (lf 6107553867) (lf 693631312187310092) (lf 6107553867) (lf 6107553867)) (node (lf 7315497005) (lf 14898626592) (lf 7315497005) (lf 7315497005)) (lf 1008900883591462956)) (node (node (lf 12148056227) (lf 1135026961187029046) (lf 12148056227) (lf 12148056227)) (node (lf 14295916691) (lf 7674521152677973508110) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 990910678565584966) (lf 8523800679) (lf 8523800679)) (lf 1144016568860000314)) (node (node (lf 3288719405) (lf 963882478497087564) (lf 3288719405) (lf 3288719405)) (node (lf 66526426882133) (lf 81368021467156) (lf 66526426882133) (lf 66526426882133)) (lf 3375389) (lf 138547391594616)))) (node (node (node (node (lf 1597579) (lf 963864884029079596) (lf 1597579) (lf 1597579)) (node (lf 12148170917) (lf 117655797940302) (lf 12148170917) (lf 12148170917)) (node (lf 122610379350227) (lf 122055723253780) (lf 122610379350227) (lf 122610379350227)) (lf 3391797)) (node (node (lf 96216999387275) (lf 918829986730311726) (lf 96216999387275) (lf 96216999387275)) (node (lf 945866985711370435) (lf 14764761120) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 57731273252903) (lf 891797393312579610) (lf 57731273252903) (lf 57731273252903)) (lf 3375473)) (node (node (lf 3959644171) (lf 9298140896832749518900) (lf 3959644171) (lf 3959644171)) (node (lf 121510062301381) (lf 738667308863750156) (lf 121510062301381) (lf 121510062301381)) (node (lf 139654017630382) (lf 1044953867785797664) (lf 139654017630382) (lf 139654017630382)) (lf 1035923580733145134)) (node (node (lf 7046832169) (lf 9371864826031473524794) (lf 7046832169) (lf 7046832169)) (node (lf 117112149942421) (lf 78069486714894) (lf 117112149942421) (lf 117112149942421)) (lf 2089211) (lf 8926462030))) (node (node (node (lf 581639) (lf 94566053691436) (lf 581639) (lf 581639)) (node (lf 93696104730988573316399126) (lf 8265105231896812109908) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 139103053766869) (lf 6125012669280108625942) (lf 139103053766869) (lf 139103053766869)) (lf 3277119)) (node (node (lf 9731956877) (lf 8265105211006091182126) (lf 9731956877) (lf 9731956877)) (node (lf 963880284776317062) (lf 7674485122781442850828) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257865) (lf 7674728324857902694426) (lf 15638257865) (lf 15638257865)) (lf 3473785)) (node (node (lf 156132798840844) (lf 102262634922038) (lf 156132798840844) (lf 156132798840844)) (node (lf 12322920481182758551566) (lf 936825693676224524) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 811059) (lf 120957419634726) (lf 811059) (lf 811059)) (lf 98964972961844)) (node (node (lf 12550758563) (lf 8265123232001670463546) (lf 12550758563) (lf 12550758563)) (node (lf 1761367) (lf 999917874062229518) (lf 1761367) (lf 1761367)) (lf 1720444884832075838) (lf 1008923973201428566))) (node (node (node (lf 1646737) (lf 9371954890327439704108) (lf 1646737) (lf 1646737)) (node (lf 12550824091) (lf 9372081013107238862932) (lf 12550824091) (lf 12550824091)) (node (lf 139653010940118) (lf 972859988789952534) (lf 139653010940118) (lf 139653010940118)) (lf 3342673)) (node (node (lf 5704687637) (lf 1008905279020384308) (lf 5704687637) (lf 5704687637)) (node (lf 14027399367) (lf 5682272791614206427148) (lf 14027399367) (lf 14027399367)) (node (lf 1941675) (lf 3758489632) (lf 1941675) (lf 1941675)) (lf 3473791)) (node (node (lf 270361) (lf 981901273039798326) (lf 270361) (lf 270361)) (node (lf 1008921229187940496) (lf 6124985643284297842702) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8389566549) (lf 936857579513495614) (lf 8389566549) (lf 8389566549)) (lf 138547391594550)) (node (node (lf 26941189316623) (lf 963882476215320652) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609976631447) (lf 693635710233821204) (lf 122609976631447) (lf 122609976631447)) (lf 3211529) (lf 123153356161031))) (node (node (node (lf 7453250302387237781643) (lf 95662746550318) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 69823216705591) (lf 1135026961187274842) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305049) (lf 972859988790198294) (lf 15101305049) (lf 15101305049)) (lf 3539291)) (node (node (lf 2214797335) (lf 98964100202548) (lf 2214797335) (lf 2214797335)) (node (lf 14698504387) (lf 7674539165976971395084) (lf 14698504387) (lf 14698504387)) (node (lf 16980484301) (lf 14764458016) (lf 16980484301) (lf 16980484301)) (lf 94566926450732)) (node (node (lf 56628540153895) (lf 1135030259721961526) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698569923) (lf 693632410088325134) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 999917878491414608) (lf 7986798647) (lf 7986798647)) (lf 963882479369502796)) (node (node (lf 3691421747) (lf 9298140910026889052236) (lf 3691421747) (lf 3691421747)) (node (lf 103971162662587912732344344) (lf 972858889278324756) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3490077) (lf 139646903238776))))) (node (node (node (node (node (lf 548899) (lf 783720896786710572) (lf 548899) (lf 548899)) (node (lf 12148170915) (lf 9371954907919625748556) (lf 12148170915) (lf 12148170915)) (node (lf 119311441764505) (lf 747678906165018644) (lf 119311441764505) (lf 119311441764505)) (lf 3195179)) (node (node (lf 112711552835723) (lf 95665565122606) (lf 112711552835723) (lf 112711552835723)) (node (lf 69823216672815) (lf 1135030259722158176) (lf 69823216672815) (lf 69823216672815)) (node (lf 16443613417) (lf 990906277297782806) (lf 16443613417) (lf 16443613417)) (lf 3473761)) (node (node (lf 5972893717) (lf 8265096207105371308084) (lf 5972893717) (lf 5972893717)) (node (lf 59928820162573) (lf 747674506507845644) (lf 59928820162573) (lf 59928820162573)) (node (lf 909391) (lf 120959432949792) (lf 909391) (lf 909391)) (lf 810743599364210734)) (node (node (lf 127005338427555) (lf 138546787582006) (lf 127005338427555) (lf 127005338427555)) (node (lf 12544308436063486623812) (lf 747675606019473422) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 139654554501334) (lf 127558248792168) (lf 139654554501334) (lf 139654554501334)) (lf 112158239719429))) (node (node (node (lf 106501) (lf 1144008871808253996) (lf 106501) (lf 106501)) (node (lf 34638441930803) (lf 1035951066443415630) (lf 34638441930803) (lf 34638441930803)) (node (lf 122610245066907) (lf 1044916484390240276) (lf 122610245066907) (lf 122610245066907)) (lf 3178809)) (node (node (lf 1187857) (lf 1008901980485697582) (lf 1187857) (lf 1187857)) (node (lf 14295802051) (lf 118753900298302) (lf 14295802051) (lf 14295802051)) (node (lf 131407277777063) (lf 1044919782924877850) (lf 131407277777063) (lf 131407277777063)) (lf 3506545)) (node (node (lf 102264984453258) (lf 9371954894725486215220) (lf 102264984453258) (lf 102264984453258)) (node (lf 121509793800333) (lf 76969975087116) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657385143260479568) (lf 1044925280483147812) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 918833289090400308)) (node (node (lf 1400875) (lf 1135009369000886330) (lf 1400875) (lf 1400875)) (node (lf 119311307415701) (lf 122055320600590) (lf 119311307415701) (lf 119311307415701)) (lf 1711436586065756268) (lf 139647037456462))) (node (node (node (lf 79791760605869320014184452) (lf 9371900847131911159852) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 66524279119897) (lf 8486484175180238897236) (lf 66524279119897) (lf 66524279119897)) (node (lf 1008927827197329612) (lf 7674539171474529533974) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3227975)) (node (node (lf 1543675923) (lf 8265123225404600696878) (lf 1543675923) (lf 1543675923)) (node (lf 4899528773) (lf 6124985642184786214924) (lf 4899528773) (lf 4899528773)) (node (lf 893003) (lf 999913476820959258) (lf 893003) (lf 893003)) (lf 3375485)) (node (node (lf 2214780943) (lf 963882476215304246) (lf 2214780943) (lf 2214780943)) (node (lf 5436465225) (lf 990899679556829196) (lf 5436465225) (lf 5436465225)) (node (lf 2007219) (lf 14764458032) (lf 2007219) (lf 2007219)) (lf 102263507337270)) (node (node (lf 11068532859376786292772) (lf 8486511182484352008250) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12618104419557713690646) (lf 675621311724306452) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 1148555360443678942) (lf 117656670634070))) (node (node (node (lf 1138699) (lf 6862999539014284247086) (lf 1138699) (lf 1138699)) (node (lf 2072763) (lf 1008923972329013334) (lf 2072763) (lf 2072763)) (node (lf 193520556769312) (lf 999889287296352278) (lf 193520556769312) (lf 193520556769312)) (lf 3359063)) (node (node (lf 954862087250813060) (lf 837768494790950964) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 15638012101) (lf 7305586270103599759372) (lf 15638012101) (lf 15638012101)) (node (lf 1126030764565676202) (lf 14764343328) (lf 1126030764565676202) (lf 1126030764565676202)) (lf 94566925910060)) (node (node (lf 12013838499) (lf 1008923970718318646) (lf 12013838499) (lf 12013838499)) (node (lf 5704933395) (lf 5682272792713718054926) (lf 5704933395) (lf 5704933395)) (node (lf 2007253) (lf 120960775290942) (lf 2007253) (lf 2007253)) (lf 1008908580038639674)) (node (node (lf 131403384938639) (lf 7896161338824648720460) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191327264458147414166) (lf 7969687075554907602964) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195149) (lf 1144037459715145824)))) (node (node (node (node (lf 1335429) (lf 7896017206044386557996) (lf 1335429) (lf 1335429)) (node (lf 837768498751226002) (lf 963886874261880910) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1008925627771322520) (lf 936830091722620948) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3457327)) (node (node (lf 918828891447050372) (lf 7822257252446690033710) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4765294659) (lf 1144052852273938552) (lf 4765294659) (lf 4765294659)) (node (lf 16443580581) (lf 1044957169407819798) (lf 16443580581) (lf 16443580581)) (lf 3424615)) (node (node (lf 10268893333) (lf 8265105214304626065460) (lf 10268893333) (lf 10268893333)) (node (lf 12249124496039062568972) (lf 882782497342226444) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449927727) (lf 122059078811680) (lf 7449927727) (lf 7449927727)) (lf 95666437734446)) (node (node (lf 1035923583082487942) (lf 7822338323837052616762) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12544308434414017740820) (lf 936826793187606542) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 13872496543863466033208) (lf 116557292929102))) (node (node (node (lf 1155205) (lf 918828887218683948) (lf 1155205) (lf 1155205)) (node (lf 34638441930775) (lf 126451891093582) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224371956933029609626) (lf 999913476418306068) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3391803)) (node (node (lf 5435957263) (lf 1144009971320078382) (lf 5435957263) (lf 5435957263)) (node (lf 1630279) (lf 120960775381080) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 84666556547098) (lf 135805189808295) (lf 135805189808295)) (lf 3473779)) (node (node (lf 981886983751221386) (lf 9372080995515052818484) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8117504253868195217548) (lf 120955674689548) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958563) (lf 990906278237306916) (lf 958563) (lf 958563)) (lf 954862086109429812)) (node (node (lf 3959808043) (lf 8486457139288823463994) (lf 3959808043) (lf 3959808043)) (node (lf 134704470204565) (lf 122055320649742) (lf 134704470204565) (lf 134704470204565)) (lf 2072821) (lf 1008922873824018516))) (node (node (node (lf 1646727) (lf 9371909854331165917228) (lf 1646727) (lf 1646727)) (node (lf 1531963) (lf 8486511196778003169364) (lf 1531963) (lf 1531963)) (node (lf 1135030266232471756) (lf 8559982887014198624278) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3457357)) (node (node (lf 14161191059) (lf 1008901982096457774) (lf 14161191059) (lf 14161191059)) (node (lf 5436416069) (lf 7231790286609372577804) (lf 5436416069) (lf 5436416069)) (node (lf 909355) (lf 90163174998048) (lf 909355) (lf 909355)) (lf 3473789)) (node (node (lf 4228079639) (lf 1135019264605519926) (lf 4228079639) (lf 4228079639)) (node (lf 5436448785) (lf 999913475881435148) (lf 5436448785) (lf 5436448785)) (node (lf 2056371) (lf 114354578505784) (lf 2056371) (lf 2056371)) (lf 116557158711350)) (node (node (lf 11611234445) (lf 1035930176930496570) (lf 11611234445) (lf 11611234445)) (node (lf 119311441748119) (lf 7969669061156398088212) (lf 119311441748119) (lf 119311441748119)) (lf 2072801) (lf 119854821228549))) (node (node (node (lf 11476770955) (lf 8043591159733843034158) (lf 11476770955) (lf 11476770955)) (node (lf 1482925) (lf 1135024762164019286) (lf 1482925) (lf 1482925)) (node (lf 123710025212121) (lf 82467533226006) (lf 123710025212121) (lf 123710025212121)) (lf 3227993)) (node (node (lf 118207768879251) (lf 7896125296833490157620) (lf 118207768879251) (lf 118207768879251)) (node (lf 1663051) (lf 693631310576697356) (lf 1663051) (lf 1663051)) (node (lf 892973) (lf 114354578456608) (lf 892973) (lf 892973)) (lf 954857687928700972)) (node (node (lf 801734203301724323) (lf 1144031961552699446) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 14430150867) (lf 675618013189423118) (lf 14430150867) (lf 14430150867)) (node (lf 8121147495) (lf 7969930296323065118788) (lf 8121147495) (lf 8121147495)) (lf 102263642062906)) (node (node (lf 130853629149326) (lf 9298113888429124780108) (lf 130853629149326) (lf 130853629149326)) (node (lf 9076798001593970114710) (lf 747678904554356756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326223) (lf 1144040757645852677)))) (node (node (node (node (lf 1597575) (lf 837764092583657516) (lf 1597575) (lf 1597575)) (node (lf 11363716797751741530148) (lf 1135023662652096590) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1558312547386998810) (lf 1044916484390125588) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3309873)) (node (node (lf 5301723147) (lf 837765196256067630) (lf 5301723147) (lf 5301723147)) (node (lf 13624713411) (lf 138003608682518) (lf 13624713411) (lf 13624713411)) (node (lf 129757942939812) (lf 84666153697306) (lf 129757942939812) (lf 129757942939812)) (lf 3457387)) (node (node (lf 1269787) (lf 9371909858729212428340) (lf 1269787) (lf 1269787)) (node (lf 114912724082829) (lf 120955674558476) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718439) (lf 1044949469739221024) (lf 17114718439) (lf 17114718439)) (lf 1008901980485435397)) (node (node (lf 3288670245) (lf 8486421110491804434490) (lf 3288670245) (lf 3288670245)) (node (lf 119311307530389) (lf 1044913185855111182) (lf 119311307530389) (lf 119311307530389)) (lf 1007707) (lf 123154362794062))) (node (node (node (lf 122887) (lf 9298077842039919706156) (lf 122887) (lf 122887)) (node (lf 93696104730989123407855654) (lf 139646433427534) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709890977997) (lf 1044956069761974292) (lf 123709890977997) (lf 123709890977997)) (lf 3522875)) (node (node (lf 3288604689) (lf 954858786567913518) (lf 3288604689) (lf 3288604689)) (node (lf 98531217821735768226848774) (lf 6124958620587021942796) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720617126) (lf 120956614328346) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3408249)) (node (node (lf 2214764557) (lf 963872580610506806) (lf 2214764557) (lf 2214764557)) (node (lf 8707854109071898083468) (lf 936825693676175372) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974931) (lf 120957419585574) (lf 974931) (lf 974931)) (lf 1008905281637974068)) (node (node (lf 11745452195) (lf 963872582892437562) (lf 11745452195) (lf 11745452195)) (node (lf 9002984002601856041108) (lf 990906276760911886) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1720444884832141422) (lf 1135023663256404052))) (node (node (node (lf 1646725) (lf 9371927868729675431980) (lf 1646725) (lf 1646725)) (node (lf 11585104749883086422042) (lf 9371981933915436531796) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202699612375) (lf 82467533094934) (lf 140202699612375) (lf 140202699612375)) (lf 3440975)) (node (node (lf 12013756563) (lf 1144009971320422446) (lf 12013756563) (lf 12013756563)) (node (lf 7047094345) (lf 990873291277369356) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 122056796831776) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3383707)) (node (node (lf 1288063580436119574) (lf 8053702710) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 114912656949392) (lf 1044956069225103372) (lf 114912656949392) (lf 114912656949392)) (node (lf 8389599349) (lf 122060286918712) (lf 8389599349) (lf 8389599349)) (lf 123154362794038)) (node (node (lf 1062944631225090188) (lf 1144016568390189114) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441649815) (lf 693635708623208468) (lf 119311441649815) (lf 119311441649815)) (lf 3514795) (lf 1035951066443415557))) (node (node (node (lf 13624270987) (lf 9371756733043346669614) (lf 13624270987) (lf 13624270987)) (node (lf 138550948823212) (lf 9298167939321234718810) (lf 138550948823212) (lf 138550948823212)) (node (lf 15101321433) (lf 120956345843734) (lf 15101321433) (lf 15101321433)) (lf 3440987)) (node (node (lf 117657878806662) (lf 9371864822732938641460) (lf 117657878806662) (lf 117657878806662)) (node (lf 13758980291) (lf 693631312589963276) (lf 13758980291) (lf 13758980291)) (node (lf 2072813) (lf 127550328602656) (lf 2072813) (lf 2072813)) (lf 1035922479140667397)) (node (node (lf 12148121765) (lf 1144034160575987766) (lf 12148121765) (lf 12148121765)) (node (lf 14698602707) (lf 990874390923231246) (lf 14698602707) (lf 14698602707)) (node (lf 8523800663) (lf 999917877820325958) (lf 8523800663) (lf 8523800663)) (lf 112159112151116)) (node (node (lf 3288702993) (lf 9298122895628379537484) (lf 3288702993) (lf 3288702993)) (node (lf 66526963769431) (lf 882786895388737556) (lf 66526963769431) (lf 66526963769431)) (lf 3391773) (lf 138546787581959)))) (node (node (node (node (lf 1335443) (lf 981879282806997036) (lf 1335443) (lf 1335443)) (node (lf 12148170901) (lf 1135024762163740750) (lf 12148170901) (lf 12148170901)) (node (lf 122610379350219) (lf 1044916484390191124) (lf 122610379350219) (lf 122610379350219)) (lf 3424565)) (node (node (lf 783705509597364358) (lf 8265060175009817395246) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1613893) (lf 114355853721648) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 936833390257373210) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408241)) (node (node (lf 6107389979) (lf 9371927873127721943092) (lf 6107389979) (lf 6107389979)) (node (lf 130306155323589) (lf 7231862344203410636812) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449747505) (lf 14899970080) (lf 7449747505) (lf 7449747505)) (lf 95666438078510)) (node (node (lf 7046897705) (lf 954865381221711930) (lf 7046897705) (lf 7046897705)) (node (lf 121510599237829) (lf 936826793187737614) (lf 121510599237829) (lf 121510599237829)) (lf 2056411) (lf 9060679758))) (node (node (node (lf 1171591) (lf 7896161321232462676012) (lf 1171591) (lf 1171591)) (node (lf 31339772813353) (lf 963886876543598676) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103053766861) (lf 693636809208578070) (lf 139103053766861) (lf 139103053766861)) (lf 3350935)) (node (node (lf 14026940559) (lf 8486466139891008454702) (lf 14026940559) (lf 14026940559)) (node (lf 1035937878814244998) (lf 990869992742436876) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257833) (lf 990899680496353306) (lf 15638257833) (lf 15638257833)) (lf 3506553)) (node (node (lf 156132396138508) (lf 1135009369000722486) (lf 156132396138508) (lf 156132396138508)) (node (lf 12322920481182758518798) (lf 120955674804236) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 679987) (lf 122060555993126) (lf 679987) (lf 679987)) (lf 98965107179572)) (node (node (lf 12550758539) (lf 8486484160886587736122) (lf 12550758539) (lf 12550758539)) (node (lf 48934106587207) (lf 122060555796494) (lf 48934106587207) (lf 48934106587207)) (lf 14093884496544902529086) (lf 1008923970718318599))) (node (node (node (lf 1384601) (lf 1135001672419835948) (lf 1384601) (lf 1384601)) (node (lf 12550758555) (lf 981902374564741206) (lf 12550758555) (lf 12550758555)) (node (lf 139652943790294) (lf 120956345647126) (lf 139652943790294) (lf 139652943790294)) (lf 3375445)) (node (node (lf 83418980840614172431630340) (lf 98964100005940) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 14564270279) (lf 675616912067182604) (lf 14564270279) (lf 14564270279)) (node (lf 1958091) (lf 4161142816) (lf 1958091) (lf 1958091)) (lf 3506559)) (node (node (lf 794657) (lf 1008922871206674486) (lf 794657) (lf 794657)) (node (lf 1728595) (lf 666610814337318926) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 122059078811710) (lf 8389566517) (lf 8389566517)) (lf 138547525812278)) (node (node (lf 34637904994319) (lf 1035940071326990412) (lf 34637904994319) (lf 34637904994319)) (node (lf 135804653068487) (lf 693635710636474388) (lf 135804653068487) (lf 135804653068487)) (lf 3227913) (lf 123154362990688))) (node (node (node (lf 1155085) (lf 954858784151748654) (lf 1155085) (lf 1155085)) (node (lf 4228341807) (lf 1144034160576233562) (lf 4228341807) (lf 4228341807)) (node (lf 15101305041) (lf 120956345892886) (lf 15101305041) (lf 15101305041)) (lf 3318163)) (node (node (lf 3825410071) (lf 1135006070466002996) (lf 3825410071) (lf 3825410071)) (node (lf 14698504331) (lf 7969687071156861091852) (lf 14698504331) (lf 14698504331)) (node (lf 15906480301) (lf 14898675744) (lf 15906480301) (lf 15906480301)) (lf 94566053412871)) (node (node (lf 56628540137507) (lf 1144037459110920246) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698569875) (lf 693632412101591054) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 8560262142076933308496) (lf 7986667575) (lf 7986667575)) (lf 981896877879017548)) (node (node (lf 3959857203) (lf 9371927886321861476428) (lf 3959857203) (lf 3959857203)) (node (lf 103972048137830297584074776) (lf 120956211429396) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3359007) (lf 139646433427463))))))
set_option maxRecDepth 524288 in
private def p22092 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x394a004c5d300113646210812a8c5b18b436b86b50b152b7e56f8bc5026a30ea1bcc37906f6009232dc02100320c022dfc5950a220cf42df8d910cb539ee14c82be9cf301dc05041ed807e010c0f64e778b2e16644e14e758b2e16545404e7385e20d0c19e4b3f967e308c09b8cfc9ce304c409b8b009cdf30d409b8b5499af335c600821519e939b65be8ab5026a2d6a72dcca318be05345c94ded8022004c0944d9d890a143c2be8d9c8d93396c3644d9d830212822d3c5930b4d3656082824a8c171a943054c9385ea3652613cc9517e204d45844bef835e3672583cc93160e04d45f745b986d210522d3c5a71bda16e232cc6a50cb12d0e6138b43026e3402735c17b03d539a62cc81af04f209426e2c60f0c651a3e6e285408c1b1b5c30646578d1e1aec32b45df8d66177c02345f38d8617ca355c6cb0d561502356c3c10f2517c636285f08c4b1aec31246718d761ab42a0461d8d961872337c6b30cdd17a636185e88bcf1a4431945e18d8a179a20dc65f07151006200812d808e1784338412b825a006409543bb84aa399420d43b3876615141dd4e67841a082c17b4e658c6e190433e4e638b3209f42dd4dbb88d219ce6dd8672847b15fc11e466b8d7619aa6c4c3711b111956283834509ae195419d4dcb8b32047c6e54e618c8218da348c6a50d2137fe2cc827d1bfd1b562cc820104f609422dcc6d50c5a16542dc853904a1358e0a58d629cbf37043634e5d8b32048420b4e5b8d961a0a2eac6c90baa1a0c710c15f08d138062d0851b09ce10a417f82fd1c420982329c6c70dae194a46fc4851c0117662ec86d511bd39662ba850b0b6d38861058e20847b03ac11e4e578566127a70ec6891c3939562a3820b07620a8c0124db989ea02046dc4e3791e6057c71b4e5385f20dc421d84309ca317840234d8d8b4213940de81bf1b191a560d284c08cab1a5436586548c5719fc3154e4f86d20f126fac5051be916a62d485b69c9b14142db46978d2e135a712c5a10aa2082c1068e250865392e2d0842d0aa20982724c55d1211391e2ea86c89c8b0d1429545a98b2e1b5436c85d90baa1b1c33a85a9098e16aa721c1b909cd39062d081b90a36171c2a582609c7f17344964e3d85560cb26fac5970d12387433985b70bb214b46fa4e3b8dae19ca70ec597082e10542668e1c9c73172c4964e3788d20d0c47e45bd8b2a16f26e6c5110b7916ee2bc85ba8d13164c36a86d90bb2175436386751b99175e2eb86889bcf011c6f3824c9c6b026447e4e3381a203da46fc8df1b9314146e44e318b6a1742717c5650769102e2e5892a88131024030840a86e70dcc1ba802487db37b430643e787da15241f34e2d8a2616542bc82870b71128e24284a29c57068c0d084948d27176434984d68b5b16b426b86c70dae1a4a33dc5d70cf536ce27885a58b2a38ac2d286c70bb219cc36a8db29c570bd428885950a5a14c42db8359082538a636586749c4f0bfc712c2fd00490bde17d82f700490d661ac86749c4700840944e21841a009270fce050db5387629b85b69c3715dc2db464f8d4a193a70cc4ef068a0bc4040830c9be337c41874e178a52385636486cb0d3d384e6c9869c9c231414707c5950b71383627c84e69c17158c27b84949c1306e40f74e079bda1b52702c6bb0d1d380e0d481f503c1380615984a28b53165c20985310b5137fe100825082b703ac0ad4dfd835e080412c4dfb822203c26fcc4eb1bef164c2d245b78b2a16da6cdc4951b36126a6fac6c70b4937c66f886729be71b546f8c6d70c9137be3398ded8dae1b1a307c6a50c1d37ae0c48519031937a602181890a3218ba125c24b008e379e31485e18d3617826f1c295057d37861bb842c819b033c06685529baf152c2a883e49a2f0f2c1e9855299ef33dc66e819f19d533de0cd819d19ed342e25582e11bad12b625684e69a1301146f14d059bc234241678d169a07340c16482c71a09340e68582cf1a0537966f28d11058e34226f2c2cd05a6340a6f1c299057905a60b481c09bc30b5c1698d049baf010c6eb4ddf819603826eec19b0491376e0d984ff05f2139a6ecc05d00b601246ebc18d00460b021edc3df07b6154a6eac2dd06b5374e2ce85810aa537460e8808b805e022a317c1a10086058c0c646018c5e1b2c3004dcf8b2618b431a85d90bae1b1c33d8dcd882a105c29884c70b59056613f809902b1372e12b853f083137262ca8579051216fa6e3cdc70b5a1b1c2ec862d0d52094426985409b8f1314264854104a2371635686bb0c6136f62ca82831b7a36c26e1c3770b3e10cc17e82be9b831b5c3164dbf8b2a08042bc82591b7b36942dc4dbb8dae1a021acc5d50db10d4e1a9805d06b136e61a182f10619362e6c584329b3f13d46cf4db787e611926dac59f05f210c26d9c5950a220bd42db8537082536c62ca8283023206b412a4daf824209626d6cd930d01055e07581569b5705dc6d4c2ab0935369e2af84f30b4d36862ca81191b42176436385a90a5a14cc2dd82531b4b1b646d1c6cb0c5d36862ca862d0daa094c29c85ba9b3f02040e54d9d83fe09426cdc2e70981130e2ca86730cea17642ea86c70db2169426185b69b33155c27885a69b2f080412b4d958b2e0d8c2094d938dae1b526c8c5d70dbd363e040813c9b1b10c46c5c37d06fe00926c4c43d0855) (q (ReplayFast.packedGroup 6 0x3da6031805b06b5385e0688dfa864713ac70b4317862e0c8c27343a5872a0e942a94f67890210327b2c0d70aa5088611080e0891f123c0664f638196038a7b0c4ab09813d7e036808c9ebb12041aa4f5b80d2026a7acc3a301c53d5e1ad8f5580b210327a9c06b017a02827a8c5350a7a3d3e7078f4d9b4a094270bce171bed3d2e1bb83e88cc3198435b4f498cba16327a3c5e50d693d1610086b09e8702b40558ce29e8302e40578b88980b00a4016802b180906160c88184921b2434496856114b524362ac855b12190de61bc83e89e7f197436d4f3d89e616aa79dce071dcd3ce608980e69e6f0fcc06e836107153cd603681289e6701cc0944b8d829a2e32798c61f04313cbe0fe8f2d81ba0862795c5571bf13ca61b08ef69e4f15747474f2587e6119a791c1b904c13c86179830e9e3f38ec2fa4f1d8ada384278dc4f10b553c6606880f2847307f411c4ee383523b8a78bc55d1bf13c562b786709e2706cc0f74f118366139a787c12104ad3c3608d8f0b86c61052784c25d0aa53c1e2af8e549e0b37dc7038e109e0716142a94f0189f215a4249441389a2104a77fc51b0b8d3bf62ab8df69df7157c6fb4ef99b9e19d277bc0eb07ea0f1277ac3f5070d3bce1428ee29de3157c261c4c31c393bbe08780f09ddb05dc24a457d890a15f43384eeb8d123842774c4b9096536ae2b38daa9dcf157c6fc4ee5835a1b52771c0990a2a078a63ec141028a31f2770c20104793b7e08880f49dbb12e424a4edb8ace0ed276cc05906b93b5e08c82529dab160c2e34ed39c663232645cc8b028e2ef22f8c1d309cd17762f885dc9da305dc27d849a9d9f01642074da18506368235cc3710ba610ec09286b89d9b08142a942138c8a1974338838b0426163a765c67b0dbe3842762c56d0aae3b12764c07501493b1e037808a9b5f0be46d74ec58986104c26384cd1d793b0e2b086709d83046c6c74ebf89720abc2584ebd9d6e16da759ce471bed11d617c84f905563a3423a832c896b12c425a84d90a3238ac75981889d770fc42c54eb986e20ec275bce071bed3ad60b381789d67058c24a4eb1852a0af2700c43b06e23a3470082ab05da103408983b89b7f39541a18dbf0da13abe6fb866d9cbe094a2a0c66d0a813ab628b858105be0bb4258409d837602740f74eab81e200640524ea983460622753cbef07cd3a9671484128c7f157472a4047854218fc0234ea38d4a162c750c6670d693a2627b8e889d3f01cc04f4e9d9c8e1ada6cbc2f11b2d3a6e0f781f1036e063274cc66b0ced185e30b85e29d2f37f420b4e95841e006c0934e9380e60292700c4f91c013a4606680e09d1f13cc6fb4e8d86e210ec72bc2ab076117ce0af811b1cad03b607685f30bb53a2e2b384929d13158c2494e8788820aac1b784030ace0ec271ec4f91c793a1603980a09d0703440934e81887639fe1b8842a9b1f057c6c74e57882a19cc2334e5589e237da701c4f90ace380615584929bdf37bc6fc4dcb835e372a6fecdef1bed372e6fb8e5f04a9371e1fc84649b87050c2344dbf8bae11926d7c4370855365e2c981af0b59362e17a841297df034407846e18ab20fe42c546d782361b2e17984168d8b0fdc2c546c38012176a35dc3f50b151ae61068e548d6706e470043bb8b320eea32ac2f10ca91ac62c98dc68d5f0bcc6e546a98b3e362a352c57b1cad1a8e0228dc28d3716646d7469984fa36fa2dcc59917dd16562ca85b88d2f1424701468d84f237f22ddc5950b7509562cc8254893f121424f42a1805a0a82041c027010503b601c80ec81bf00a406f409b806e026a0c1c03b0305061601d81848d1716646cb42b5807a0ad215bc03d056d128624284a08bef1b2c2fb464b8d96192a330c6cb0cc1179636b85e48ccf1b5c34646478dae199a2ffc6d70bfd185634d861484071acc10146438d66190a320c6b30c8d188632086208cdb1a2c33646518d161942301c68b0c0517f634585fc8cff1a9434b46638d4a1a8a32ec6bb0d71187e35d861e8c8b1aec331463f8c7e191231cc63f0cb9185e33f861683631b140d840098d86002230cc6c30c71181636186048a831ac42a046078d5e15022f2c6a90a81135e34c84d68407186410141b18c0e06c2023c5e5008d178e2f180468bbb177402345db8bb6011a31bc6370c821b84707467585060484129853f0b2a095426a8539099e383c36c86cb0cea10626e6c5951b9909462cc825084b3166412c42538b32094a12bc59904ad16ae2c985aa9b33164c6cc44178b2e105a209c597082510562cb84148833165c20c4e7b808a39ea73cc03f1cf137ee0208dfa9bd306846f44deb808637aa6f1c0451bc538ce0208e329cfb144470d4de18b3e3782685c1a31a15377e0188dde9cef01b46e84189808606220c5c04303150636021818c8583011416042bf808a0afa15ec04505790b0e02282c28b8f16742e3418f8086063a217c59f085d10b62cf842c84c3168413044338b3e10ca215c59f085510c62cf84309b13167c6c4408f805e023a046c02f0119039601880e481c700c407140e180620382052c03f014903ce02080f281ef010407b40f5808203d2051c03f0145027e01f809e814300fc0504091805e0242078c04101e1039e01880e682f300cc0bc42ad806a0ab26d3c5931b4d39d62c98e769ca7164c73a45d38b3e) (ReplayFast.packedGroup 6 0x3e6a83cc3770aa51aee2ac86baa0ef106426a8254a0b7156482d4ef586c23bd282fc50720bd0e367ba829f0ab2125411284b901b60e3235dc5710d7519867b2812e871b19841c6505f868a149a732ce6520bd32c60988cb09dd3183c33181e10a5205ec774507589723bb2839c5170b0212ca838c3f5071541be2cc86770cfa19c473084d304b13e6e2ac8f9a830f0b94156416f830e05ba010c01d0042049a836cde91dda0b9c156506b8bfa04fa0e4c08109ea0722834c2f1061d419e1fa8a72852f0a5c1804ba799ea2e9c63c506586c60bd420c4e458a0e3912831c1812095418625d852886530c6419484e6a0bf0d8c82ec2f30831388e00e8e22a0b715c41fa858e995b339c60981311959416602282bb0049415e06090188ccf199c34e50559d0a07a2552caa515461792829c07b00da0cca725c29509260b847e146618cc2162a217ce4b09ca10ba6fdcdd71bf60fba828c20b20760982827c4c109293f0e7e184c109254136357806305ce05e424a504b8ade140c25d84a11d421632824c4ef03913a8e2cb83630d5538ae7158d9a947f156475141bf837e389413046af89363f0c0bc467f8ada15dc51f44d785e6135c33f8e610cf21aba752ce1b06d23a9436c504780da023a822c4b90a51410e17c842e9c4f15441048e270865410617f8024a07f0df417e842a9fcf37dc72f86d4899f046c70e44cd8b323f9a1ddc1210b7a384426784cd0a6e0eea81ec2e1057918461bb8610a077006c00f81289d2f0bcc74b4eb79d6e383a2dccefb1cbe16e2818c1ff1dad405e12185730b193eee2758fba9edf0dbc76d4047858e011a77bc57f1ded195627686548c6f15e431b4eef8ada405a077c05301dd03260648eee9ea30bb47b744cb89963d42794c57f1e5111d622084749c03159c700501b840240f2804c51720753fe62c190309ee30bf480d4f5b83464022352c50d0d493d0e0548f5a9e8302bc7a14ed181763d02746c5671d191a362cc868c80d701ac7fc4dff8b023dc26f4c5691da1378e0b18de885b70b6c6f1463784fa18dc6ff503d835a09f4128503b8b023f125d3c147174d409610490249f773adc7dd5039a07213bc421503984e613ac52950378236105a732ce6504ad40d634884a0a0670bb420750318a2e3dc41f084b6a05f404c156502d85aa02ec2ed502b818202421d7c56709310e761ce83af0aa540a601c81010bbd190e05f8e84854304342ef4003805a190c2ef80030541409e03d807909cd409610380249d9b1684766502385e20c22810ce150a553d5616e82be83e301747aa41e983e213840f441e38a12078a454c51b0a2e22a280fc42f08620ddc22e4dad9c9a36b423540d581aa3c64218501d86ee115c21541579b92055c30186dea0370074010837d024e10c280cc06d01153a8e2bd83f51d45405e2ab8ebc9aef06bc34c4bbd977a35f419c8d76a02b364c73e4f6581b23d926d4c4f91b51404e27c8494a0230b7c032500f817e0282806c567076d402e00c808aa01312ac0c6500788421122802cfcd02f10a5614a82db0559400e1b88430a0030b7c15e4fff80d602f40464ffd86e210b27e3c167041d0a3e06680e2808f00f4147804680df01bc03884e6834306847e34ffb82223c627fcc0bd01153fde1b783ee9ebb0ba47ae4f6180be01847b04ff183263fc273dc2e1095639ea7fac11107aa03ca124c5e30c56092206ac3dd01aa03ca7acc1131eb13ac616d8eb09fe7364c7084ff1845a09227f4c0bd1fd13fbe72885890c5209327f6c1130746103a7f5c10f0192038a7f4c06b013d3f9e33f863304ad3f9607083b49fc7032c0724fcb821e3f2a7f0cdc10c353f7e00c808c9fbb135420c4fdb86d210527abc2e91ead3f6636c8da304a53f5e30b81f89fab0e8c79c4fd385ea105a776c5691dd904b609683fc9bbb178c3158ddc9fa3136426e81ee9f9f05ac1074fcd89f6124a7e5c0c901c13f26064810f01e53f1e0b181789f8b12dc75484b09f87126c0d28492913b0d341a4889c9f83044c6ef4f8b87f215b47c584669f7f2e54630815319fd3ef617c8437085d38962a88e24837f13940de81bf0d513eee2bc8e0e9f730be421546a5890a1a926e3c551083a109c6c682608ce719cc6e34fb79bee3ed674e858a9b870d2417a850709d637dc36786c70da2196471d85d7067a370c20b4fb3893e162c15783f107c93ec622b85c69f333e642934ea38a0e121425d8ea29f5f199c3634fad8d9e3eae33185269c4b10cc17f8e249f530ddc1f24fa78db619742c54fa58d8e364c72c4da98ace36a27d1c4511bc118462288dae8bc317843084fa19b263e4a7cfc29f0972124a30ec61d0d6d3e7670784cf04a13e6e30f865d0ce208641c1858e9f3319743504f978b0a12c2303c67f0c0d3e5625c8e029f2714147c8c56d0b6d36ae27f8daa82af0a240ab4f8f89d616aa7c6c45107c93d267a486da9f1736b42db4f89869a11927c3c2ab07713bb627d8eec86f315746fb40ef803e006407783789f0b035406985529f0706dc7c0c1871eff14640f54f7d84c6049a19bc4d909be0cc2197c33709b60cba7bdc32b0636139a7bcc1e71e213dde27d84949eeb15a424d4f73807a00e46424f718a2e171a7b7c4c11edb017c2064f6b85c20b0a740c2f91d0120fe7b583f907ee20fa7b5c84507e62132788c4ff1e21))) (q (ReplayFast.packedGroup 6 0x3e6a323c1bb04fa00243238f1d0db2368c80d82731021191e13880088837037420d45e7803e049a0ddc0090b9606ea2dfc289127515061a289a0878b12ec2b98e050cba4244116858c837724ec4e68289139a24ec00485591e3a1b6c32e81bb138e12ec80b827111c506ee78e86d91c5242d478e86db0cd624ec2b980091e5226d41bb81bb1342225404c83c5132a0bc41a285be878b13dc4d0809905f210fc21890ef175906ee28c86dd0cc6196428283770b0a26840dd8995068a13b4115c2f10a4e3afc19d41bb89ee158c2cd82f9087e139c21881bb20fd089e0d181e8801315640048227045615044be83c512e11506004827b044d0f162758df70d8e38ec74c422b8ab208ac2e8827b12fa259c2b890771bf10d9e1c5868a848b05c40e5422b845609ec4be422b8ab208ac8648fb10a02145c122888312f213ac25d8df706461b3c0ed90b0848b09e4466817f89d637dc36786cd0d2219740bf422b8ab209ec4bf856d09d637dc3638d931c99089e00489cb0456089c4de893b0ae6164c87390ea844f167449d85730b2615641c08245081226d41b083f5078a16040758ef70cd2191c35a905b0486089c47186ab152a0d962b482599f0a03da122d0c91f62225428b89c709d612ec6fb8faf1b3908ae4e6893b051200220bfd087045a42420bec377086640d46f0411d823232d2004c22b04b215642a085d10bce2144004897d12ce25e46fc83f50ae212ec7da40098b3208040048a690cda2a12004c2010ae615646fc90971e8a1b3c36686c70f7e1eec532836706ca1a44331865d1b8213ac25d8503212214a4293904d0b16094c0be817f048a0474004902c8cdb12ec7a345e786ee43247d8845709be10cc08b85e712fa220c2758dca8bcf19b454288d109761a342f38d9c8cdb08043368df8a06b0be422745418b320e042e88dff08ae102481a897d0a8229a281ac559206a3f7486cc6cd1bf140d62ac82011d6713ac08c8eae8457272c75983c51d6626d44e585590456145c2c090d91bf108ae1c08eb30812272c4da893b0b26273411589a09d6724ec2b989cb04b2156475989c70ba243247d88df9112a140436784bb030240d2759c5d108ae37fa1e2c4eb136a15644e384bb0d763acc35b422b87ea0d842b98e7d0db619ac32e90e504560f12877cf530c860cca876c5051f7543962ac90e4a1d318bc0f550778d9e1b34348865d1cea25e47eecdff0a2e160422b83c312cd39d62ac84bb0a061aec24f858b12ce0abc1f88aa988ae423a428c3810812121455383f514c9096673a85590702112455490ed10a20d8c83b85730ce218c433b86cd04b237e44e54259823e3f7412c4851a1da0e042248a77137a25c4874885104de24641218d50a1db156487690e720ef25f483b893aa1db26f41008970a1d70d8c2ac89cb09d6104e6fb86cd0d8e19c471d8412a1d306b47938e5f04a1439e2ac8201139613ac6fb86c71c7642d274cc36302421052115c22b20b5393e075811b1c9e3a6420a50e586c20fd45538670a1c7385c1f7506f8346063a34dc18121211a3e090906f08321354268868f0d35150610083f506c215cc2ac827b1dee2a9c2a0506f84f60804090906e86b316541ac8e1aa1c3141470d4f478ab20d847a34db1850636c46d28f1ca1470d848514f4f8502144c0d78f4ea1bf409c0934fd982320a0c7ec8e0e883715641b083f50bca106a86ec1f50a51436e27281eea03b3ec426f901ca08340fc820842a9f3b1b1c6c98dc11f39142e28885b68947142c2514a1b93e6286c70c8848a1b30f0c3664ddd83363772827c2f920390f0e2b883f506c219ac32e83c31d7e1aea826c55920b6421c5324a2b82f241348274a0584fe16e247dca05068a28aa478c8fb11e1435e36d85ba91f70d1447d50d5811e411c0388430a1a7160c2a950d18b3e160c22b901d1bc20bfc83f50cf835a3f9a866c21d0aa5432e1bb84570865432628d8fb18b063ec25ceccdf18de051c5ce50c78a263ada83bcdf920ee1b1a862c65d210d06de0db8430a1871b1c6c98f1ca18318c436d8f9c8997134c265408386b23c2a034c0690152020a85fc2e5081d42f62ce851b1c8542ee813907ea173167428d8ddaa16f12ec4bc4dfd9bfa324a7f0cfe1206142d64de8c93134142a612f84e686fb243c47d892106c20fd42b890a8836f0df41bf81b709cd42ce5d68c7f028e33f276ec1710ac63b72330d0270cc142c634890908ce70d243398c928963145c2584f478ae23d1c35d50af8ac613dc24d50ad8d76243a855c0350066126a838c36120e142a615983c282c706cc78981eb1ea6058c0eb50a785f20cca852c6bb122d3c562428f14a1470fd435d8f9f9f3e0e1a850c6210da5427e037808ea13b389c2a950978402157484b4e27840e389a84dd0250aa5425e1b09096a13304d458b4d9781ba1d1228ac4f10a2a365a84bc57f0d61419608f9064a0ef370471d8363023e41da1c5c131071512de0218045096d425627281d6a0c3140c8304f458ae63d120c5c0630315424e2c184551dfd3e6e2b981fd1f353b362b48ecc8d2f060434b50918a0612ec2b784a0a11f160c7d4508d89f6125a845c1fd20f54226014802d071d421e25d856f0b19421627c84969fbf01647ef5083819a03920dbc1bb036e0092840c345204541fe7b28126a0fb0e1468c507b9546) (q (ReplayFast.packedGroup 6 0x15142a8837f125e414c15281750719132e22385591a8215cc10085990d56179435b865f20b6090c2e787bd125d111e15c8d410827173c539438b857215641c08d410ae608042cc84470afa168c2098df9089a1b3436386450ce2370426984cb14c60fd412b838b1539104e2ac8d410572104c53183f51bf2187427c86cd123e15a4322865d0d8115f66a085730402173c81a8a80888f0d8c1b08a628573413415c844708ae37fc2be82b9088e115c2c18377070215cc316800902fa045c3df850309761b8435e8691093e0abc34747bf87f20ae422384570b063bfc469868d02be18d42eb846d069228c2316c5cd057115f62e582b8896b13dc85543838b9a002215dc43f209d0ae625a85d1096a111c1bb859f0ab2350422886111cca0e0c7cf880110060ae413d8fe1125e15a483887bf0cd90ae62c2837707ca0aec15c804507d213b42cf83811a8208044008a3904f604647f0850705e20d14497856920e241b43368f8520b2218c71380f100da06b40408059099a0d5c54843839cca13b425a85591a8215cc08c857d07062a3475184bb0c590e0e6a084ed0ab215f41c1827b1fc209bc497457d8ab2080413d8eae87072a3443182010b3206b404082570c6218d42be85fd070604fa732c4470c2212d42ac8d411f3e283225ac447070235042b985cf00120fe430e9077211613b41a68e650ac613dc138892902be161425a846d20ca2402767c05d1d9d419625c90650d0d422e2238d410b9e00241fc907702be27941a4846d0d0641ee6d18ea2a0ef10fc0af827b19f941c62cf8569040e19b2832c66315453e6602c83569ccb140c25d8f98888f0e041278e650012111c224812b02be0464651505d9cbe39a2223c5cb088d3f867f0861a899715642b984ca9ccb1734223c4471a823994540904d8ab23e7e6fc8ed78d8e3704751c20104f63b5a732cd41088e173c00483f90c3a09c448f461d8ab215cc121861b0c3a163a551c5070692149a268c5030a4d111e2098381209a002426884470ba235042b982010b32158c27b827304e23a8c55182431cc9134682685d1001215cc10084fd0b32047c1b18f9f0cee10642b184d11d45399647b8815023e3992826c5731a8208042e790358b32047c1b185591472419433ec6770cfa19c473084d304ad39960d68e649d4315cc25d869b1d421b82816c59d0b06154c1f78dd72037044480bcf8501e13e7e27b856307f21564322865d1f3d3f7614f84b91d11104e2ac857306c616641008fdd098a104a7eec3631f6b19c486c4ea387f20d8c2ac8ea31f413e667cc86e0899709ec2654e69840239a27d0c5e50d6e197c7cfcf9f0dc139162768e449f3729141fb8a3a9f2f159c7e64f3187ee2902797c3490a553ca62828526906f13b441b45e18bc207e275dc5671c060aac25c8ebb07613c9e13e90ec9e1b19d478e447588ea3a02781cf65041d3bce2ad90169dc70d3471048eb869a23aa75fc6df0bae3e226bbc6df0bae35da74cc2e507711b0e17a8e5c8ceb1b646d19030877719d46d283ba85630ac43614e758b0a0b6a6fec2db076d17761a28a1681bf177406f4dcb887a3ff26d8c11f20b935de1a484648c371564100861a9a8315cc10085051fb12a9601082be94ef144c6bb42198512086250dc1f51dc50a9627c82f7054a00924aac58507d124666fb88119f421b1a3dfc20908fa41023dec4f90ad21b02152c2a506591b062ac90a28d6b06a40fa81c88473090c11c468fa1c6423a310c5191f2d186e1218f2c899708042cb868e8787034c07b42199e5219ac86b40838236020c2db4009843200241e1826712f90f0e10c8559078625c44aa84eb1bf90f0e1e182190996237477386cf0d9a1a4432e8fdd12f215bc73a44cb84c600221e1c21912fe15b410c85591bf21b1c6c9850b12a90df62ac9070843300242ac83810ae61efc2e5826306fa249412181fd01ba086430d83c3089229dc1b18aa4878700243df85cb06fa0f0c5428263124a090c2ac81fd01ba086431086c1210d0f0e00482630f7e172c1be8925048615640fe80dd043218843608dff08ae132a1bec3810f7e172c1be844907850df63df837d1bfe002413185591bf21b3c36686910cba1ad449087bd0976432485646b58c3e106e2ac86b48787156400482631bf21b3c34886cd0f7e0df46ff859308360f0c3dec9210d3621c220dc7bf0a3600240dc826303d60f0c0bd909112410df600487bf0b960df41c084490b26098c2ac8df90d9a1b1c71d83c31e1a24621e1c5730486422a1bec00904ca098c3df84570f7a0f0c1be86cd0b2615cc2ac8df71e4e1314408884903fa106a1e1c00904ca098c3df85590a2e16046fc86cd0786243c42488bd03ea090c1428d408f7b1efc00482630f7a115c2ac8df90d9a0df6335865d06fa090c82647bd8f7e146c004845704ca15642c084b71bf21b3c366864f07861ef450d84f90d652a5628d81ee90a306a40fa8ef28d2f0a1434b47bf80121eee13385d08dab38a41b1841909a23a8a35ac2431e5d132e82d8a6883773cc436640098012132c0dd85cb12fd06ee00485cb0012132c0dd85b30d6912d6249829509691ad610085730b3209cc138885d124e06b4121907b0c621b52265c1bb0012132c1398db1104119b61bb8f028c8f0d144aa44cb8376191c121827d040215b42cc90c10996) (ReplayFast.packedGroup 6 0x2540d58654812709940bd8e83150e3a844bd8285119e141c2af885909e6024c2b585830b02299c541866911bd024e1308117042209940d0817b0a3625ec0fe850710b216843ef87db0fba1f6477f8da703de1b3c36686c701263a1403986590d2218943358e3b0bfe029c7008a7502464324214842714ce154c2bf80eb02aa08ec0ae823f11be2a0c0b78025067e0abc152848d05390cfe283833f07920f1c1a3836108013a860dc88cf050a25ea741c5cb1cdf2a24144897a9ccb1b1c71d8e009c37146c0f54e018236105c17a8a289bb73b2c20b4db78b3e41e26c5cd8b1bed36be4df8a8907e629c26d5c569006600c41124d8b9cbe095a663c15f1e492abe70a8aa2955b0484787853f08292aae28490dc8d8b15c43624aa78232095a550c56f1f652a6e366863e952304744bb4a31823a256a4ecc0eb078d274e4ec811d131521ee144887a93a3364c71649cf935a35044af49c7938635044ba49bf87f200224d7c2f31d49268e6a0894e8bbb17744f749978a8a150c7c649339c22142c1418932923309fc12a427d910e09f444b453982323adc29c8eae91cb175c234482987e629ba2dec5050b79078e0fa81e29007115c77f47bf86920de43648db68f7b0d2471046ab850e43b2347c5551bf11a3617c84328d0b3a7431f447588ea10ca33cc3d5081119c62b784eb09763eda336c4eb212219a67d78df68c3b3cfc35d45e58ada3d247c942a9855219b44e342a98bca274c15489af139e1414300c15f1f1517963008669138e057c33489c7055226bc27583790da2175c4e783f908da0d244d144c380e63a0a154c9a30cda271c15489d109d6057c1a484c308d2265c34386631f2a2a8a261c66d138e0d0c15489d109e238842f28682861b01cc09342a9861a26fc21e85650986265c15490d107190aa630e8341061a26fc2618997087a159433689c702be0dc44e982a9076a0fc46d6856d139d0aa627e82f90ba610f4065812700da0cd4154835b00b209c46ef461d8986265c18689bf0ba613f4740843d0aca0dc4829812701960ed406b866d061a26fc2cf8f651a2e170c22e44c38cda271c0af834d08d21a1c32789a31b7209cc414430d8c3a274c4e7856d0cda271c261899705e61414186461d939e130c4cb82f3206e19ec3688d990c01130e33689c7082204ac0af811b139e18744e9856d0ce227442ab84c28ce31114651461d939e046c338867b0da218042ab8ee71d1e18744724671882e0bd44d1466d8b9e2744334c4eb139e155c2e6891913a5192e1a484eb08ca1b246fb462d86e210d4215461d9b5620a2186c4ed069a16dc36e86d90dbe193c71485d7061a105c09984688c37381c31f4609868a331a2f2c64b1c8e408c6dc8ee7053e1792300c5cb13a117964148de911c9164679f8e1a825f154c7b28423025d125631784948afb3a041c68d171d19134e33c864f1e41132e00c84c580b20382258c6cf1ca9128e0b883ae88eb01c4047444786d2362a1ddc283077510e62cf8dda882706f482840ef809603ba1c6ce0106cf159c23a435f8b3e19b21aac5750945084e2ad82128563187c32e82171dba164204bce6f1a3d025617883450a0e0cf419d8095012e0ac215cc2e906a90a962c084b082b3057c08c868d0c020562122c4f3219d05d60308f98823b413408e838d00120fe415c824506c205d42e5861d122904761c6800907f20ae41c08409048a0d841b181750b962984152835f084209ec08e435f848a0d8415c836302ea172c5308381071a0d7c004840907f20a9422782f90b3a15cc100824f0866045c2b484f906ce29b475084bb11861b8428d86b709ce368c0d3825686cf167428b858121750a9613d8d66848b0ae42ac83810ae60804122838d001210241fc82a509a613146fb86cd0d8e19146e08366870f12e478042a58ab216647da424585720e04122838d001210241fc82a4848b05d415c8559070215cc10085990d5619a41c6800908120fe41228ef70b960e1a122c57302ea166410085590d5619a415c838d00123bdc2e5859907f209121c6c5cd02e90e1e2b982010b322454121858f0d6e2a8435542a584f62a9a122c5590ad219c4152868509f23e244fb417582ea17441228361057235040ba800907f218741388916848b15642b982010b320e1c33890d904890e1e0ba800907f20ae41c08409155e16cc2e84245871a05d400483f90ab235042b982010b3219c435585e51e8e182435b865f0972163c1c38243053e104c497824509f215a4152441382ea00242b985990402158c27b82a4871b05d400483f90572350430e8917071709c42e842a587f215643558fa082eb0ae42ac8d4102ea0d842e78f9f14e505d62ac8573040216641528df90d9a1b1c32286711b8205d41fa838b09a611f41b3c36715350e2e2698367153905d62ac8d4102ea0a946fc86cd0c3e1b3c32782b913f2186c48b826f109e386451042a582ea0e2c15c8d4108260fd415284470872283423f847d071a2aaa223cd41155e173c2408a0d155a0e361a28a38854b166410085731a820ae40ba841307ea156433886ab0bca3d1c30486b70cbe12e482d838704860a7c2e78245941a24bc276826f0ad2218c24c81ad010209120bac1750ab209ec7a24175871610dc6a08573088e0fd42658aaf0b9e11dc2408801100636bc7de861d09f2)))) (q (q (ReplayFast.packedGroup 6 0x1dc23b0cdb30f39047600685b505ba1742006c11d001a1d843b3878c962b00c40178035155d1d9e3b38031005e00d42e88aaf88820ecc3fec481065d1d9e0298031005e00d402b8565088a0ecc1dc832f06de3d9a3b0c2dd0ece047400687fd1002155c3e98e550d9a197455785730ec12abe3a28569006200d42c583f1076e15446324767823a00343fe88010aae1f4c72a86cd0cba1d9a3e9c033006a1f2625c83ae8ecf047400687fd1de61d823aacc9717ae085464846f3955e37da188c5570c9500361888461001a014c018803500ae1bcc206875506e240323aac031006a014c2308057081a0ecc2d180331b52112a37ccbfd162a04d465046f3a1920dbc0198da90622118400685a3006200d4225856707710c4628d805100160c440dc80a103dd0c4600680510b46002c18882770366028454a43118b9a1d9c13786f3001a17341888557048a1d52006c00d0b9a172c3f0400d80a6003402b84610b961fd40af87d3081a03cc3e483f719f631740a986f917211f4e0af805108c20034005805721921e843e9812906b60d2408d8c9e955b397426a8aac98cf13c474b414d829a318260cc55107712e362a1854907712a5e64c8b8d18ad1ee627587be8d0b2ffc84c8ca28377341c83e8bfe823b06ec08e86848ec7042460c43838b063d2a08ec1bb0f7204743b6875b0b9a1f6c3ce805300a2015c2308349081e0d6c13d8031006a356c6b08385184104760dd87b9070606ec3dc8763152e047416e8770952f0b743ae476387f21564325874b023a1d8a3dcc5cb0f6e3e3c3638dc10eca00bc019874f1dca1bbc382c1b309f6075a0ddc70503751d4e3a9873304861f42382c51b03721be40f746ff8eba1d0412187f48df3014400580a083771d843fe87b904c61d1412181fd0ab2365c133826510021c0c27981ba8d0b1d843dc87fd023a1dd231ec6850d7512d6728863c86ab00c401a840307650b762b184b48317010c01f84e509be07ca03bc18b006e2de4640807703aa2bac6308145189a01cc70f81e784ca049a0c5c03b18da062c3178c67006e2de463881e7038a01ac57541e7831600ec636807709b23dcc37c81e70e0a171c2c186ff1a1612ec64741e7807600f41aa418b9ee600ec63684ab191e00dc5bc8c7100ee149464480bf05ba0d5c1908c8c80ef00dc5bc803b18da3dcc54b8077017e322473281e503ce139c73d818a9ccb00dc5bc8077017e322402d803b18da3dcc0c784ab0317062c6474077806e2de401d8c6d1ee62a5c7328076831714946384077813e007400d807500ee12b40c582be9ccb00dc5bc803b18da3dcc54b81e503ce31c42738e7b191e3dcc2928c8905ba0d6c23f8c8c9c5f07740fc4e1f826e04cc5e980cb189938766f58f130311386e79c8569051d383e1cb83a90aa51a36227868d089138061e0812c85430b2c150438f86c20e3a6fdc4731b8b16cc2254d7d8b66113a6bbc2eb06b531966d5874493a7274c52e4a8992a227c4505811d133928ce281850714652a1e7678a8385d20d6a528ca51012529d649680dd14b5299e49780dd14b929460048a5486ab396470f83549453002404947ab80121eaa501c4b9202527261b78e2e837706ec6fb497b86d23b12491c4f10aae12ec7d68e54923304ac09383710036410246fcd81177e0ce46bc48cf86ee3ee2338c5570ce11ae62c183770d7121666bb87dc8fbf15b47d387dd8a223e4225bc5170b0212da3ecc1471a1a0ce4689421b9dce428410d46b9808201141f746b18a9637ea334c4351ff9195602290108c6f0a2414588868b7311841a183531af9143e86584df1f6106062878180847b144c11e45a784f63b821b5c5cd012509060a18bae8127024c42c831104e62a1a049c36b1512141404989c9035a09021b5c31106d50cfe2bb8e0e8623024c4e484eb0b561b1c6e0833e847f046411f8310880315a42cf82ff21350f262cf8552878f15a42cf837708ae160c84e436d86c63b0a1b5c5cb150d0d1e29d852f0a6a14f4358433f9d4625ea188c1af12310c2e18884c70615090631b897a847f398436985aa847b169c11e85331e9908f6707852d0b4d078630586cf0b55060613c8e69030237140f041bd89d616e20d5c1b31c35025610581bd04c1024e131892304ce2a1c13288591b4e1b3c3058095012608f446781a903ea41240d58caa847b02540dc826103f625ec131892304ce2a1c13288591b4e1b1c71d86cd0c4a024c2e8851b03d605ec11e8e0114ce3ec453a423b966604cc67641ab8266337a04ac267012a17420b7c55f21d9025604a82631246172c54388cf0126099442c8a2914360fb46d3409584c6025453a90c90a3606e413281ef03d601ac0d08a670126099442c897b1c6603ac5728c6f038a319204ac0951512099442c85cb150e098c4918e651b4d057615383b8812b024c04a86d91c52045c70e8267150d02562dd897a8127024c1318922812739bc5148ea112f60a14467851b03d63a0c543897b050a233c132885902f6024c2a58eff1b4e1b1c71d809508ae380453a409584ca21642a58da70d9a19ac31286cf0cc61a4432c8eff03fa141c27985930fbe1f6c53384590afe03ac46f86b304762a0c11f8241012a0abc15284b90a4e0d1427c8a02812b099442c87df0fb61f743ec83c9078e14ec1b0836b06da0fc452886b91406) (q (ReplayFast.packedGroup 6 0x2a007c00b04c60b74007878b001a1c843b881af0eba39a4319860b00621c040e482dd006200bc380403184de002a017c2dd001a07d4390400f801615a4221400b805e0cc42e6800b0bca0b7401887f50f12157c275800f00a900c6017805100ae0cc42e6835b001600340298033006a00c418284b909661c343c08349075e125c207877b09f626fc37581f51a9912ce19885cd005e00c400783048063014402b835b00160b740068053006613ac390878b0fc236a41a480310f6e103c4df8d2c860b00bc19885cd00161794182878115461a8432e8ef30e910c162f2855b005e0cc42e682dd00aa1f8455186a10cba3bcc3ae4055806637dc3678663154636a42d4402f8016179416e87a10eee1e742af84eb1bee1b3432e800f1de61d2a007c4b90965002e19885e505ba0034019803500161e84387855f09e214242e68795069a395400786cf0dda198c29384b92119003e006800b0e1e142416e87a109e217942af859300a2015c1818357005e00d40d481f51656352c54f83050b59002e198852b001a002c1a2850705ba1c8427885e5001e015478386cf0cc6149c25c85288a57003400583450a0e1c7416e800d0e42248c38f400b80a2015c18183570016003404f8033068a00c404c8b988063002c028800d013e00c42958b611842077c607452b8bca08540178b37026e33ba198c5e505ba0474028805710021e942af84eb0dfe1f941ad834906621e3472a86cf0cc61c1c551433185ba047440084eb001a1c8c284802f006600d46fc86cf0cc614ac0fa870309fe0cc237fc11d0f4a1c1436786630bca1b1c6e0870705ba047440084eb001a1c8c284802f006a149c37f8341068a0cbc3c64707823a00343918033006a12e425984970f1a13ec72281f50e051bfe16e811d100213ac2af800d0e46142419185270dfe0d143ba878d03fe06bc12b8437023e1f52382c11d05ba200477385e48dff0474006872303ea099438146f18296054c62946ef842a333a2f2c00d0e0e0b743a0811d0e8a014400580570b9a179439a809f06b61ca41a480991b861bbc5dc873308ae1cc2377c11d0e8a173439a82dd0e82179439e84eb00660fdc3df8dbf0e5a36a439246ab9d3a3bca2d4c7ab0fb5164609b813115e514a60c49072830306bc0c044d78b2e135a289cc0b164e04dc66f411d85ba04742c8851303ea1c0413287710b521fd2289c11d0b221fd428986ab0d39144e377811d0b22144c29446ef823a13bc38082650b521dc2294c529097212cc3c58e450f411b9601980352156126427490448dc7085459946ab93a21d72347c1ff1e9d16a62b68591023a3d3c0ff826f0e811646006811d05ba1c82259c033006a4212198d0950661047608e84b30b2200342d4870b1e4e1c222d4c11d0b5116462aa8442823b12cc132826309f2047400685910e221bbc396855f0d1d1646006855d1bf21b34363861f1b26164434787090e0e106c38f468f8a0a00cc01a81f5064612e424b4591801a1b9437144b389660a2c34785910e921d6c861863e8b2304742c890ec8d1f04742c885051f761d3a2c8c5570aba1ed2259c11d0a0a0034388855d09663eec38444b38b22098c00687070e1a0474388863f0d9a19742ae800f006600d402a871f03121c2412183c51de6416c38e84b90e26161425984d9092d164608e800d0b521c34388870b0c7e1b1c6c985908b53047411e87650e8e1574355423d89d608f21bec0dd06f908f6140823c8b23398c384411d823a168c718411d806200bc01a85a907661ff401a85a9023a141401987890aae1f242c845a98ace2c546b0811d0a0a11043bf877d0aee16a208ec11d0d1e04742828b150de226bc6fc85570fa11bc66b08e550aae1f1a08ec6c71b261b3c33184eb0a0a00cc01a83af0ace42ac25c8d61162a13ec29486ff03ea047437846ff8a0a003438989af0e290476716811c8dcb38b4373423d835e08f22f2c5570abe1cf22c6c50505123eea221c033006a13e424d411d9cfa1d2a006c11d0b1a2044006411d888604742798efd0b1904762c6811d001a179437782650eca35043a745e5888616342f2826304ca1b9477386cd0c3e106c37345e5805e00cc2f287050dd11796006858d005e00cc6a087050dcd1636221811d001a1ed42ae858d0dfa09943b68df90d8e364c731875a8b1b110c279875b001a15e4221811d0f6a157475e85110f39110e16e87f5001a163436d84428b1b0b743fa858d0e8217940fe875c8bcb047416e87b70fea16343a0861f0ab21bfc79644438fba1e8208ec56702390d560f78deb03d104762218355023a16343a0855b088604741aa858d001a1f4c37f85e48b1b1d9c006411d823a0d5455785570f223cac3e9811d162a00341aa856d006200d4366865d0b1616341f883b70aa236ac3a94791801a35846d9897b0f213586018803506de100c1db4b15806200d41b8843507711d861b884350861110e2e7811c86ab2abc08e800d06aa10d422187d10ec21fd21aacaaf023a0034018803506aa1f1c2b383b906e21f4428289ae955f0474018802f006a2c545578788962b04740068033006a2c5416e83af0f1612e427585570a0a164421a8d610efd16462b68031006a0ecc1aa83f10efa16442c54d618b4a1dda685c24303fa085a636c03901d931963ee8e071b311d9e3ae8d4104c6) (ReplayFast.packedGroup 6 0x395209cc00f0b9e1fcc016802902721ecc2ae879b0b9a1fec73e86db0c8a0e3a12bc64521b1072e2ae82570c8a2a6a09cc79b0af6143415981390f0e380c25c849f1c0a1b6c0e541398a1a173c3f98593090a13c4178826d0c9a19243278e050d261b3c35284b91e0e1cec77681390df509b627886ec84d71bb43cd4257805a00a41c741cb8b9a39643fd4139835a098c3b5400f801e1f5c0e585cf0fd5003e13587ef0f32003c2fa8d930fba1fa2007c26d0f0a095c3e68027005204e43e1800f0f62174c08b813e8273095c3e681cb0fd609b43c2843f004e00a41bb81391b69003e3cc826b0fde00b401483f3001e405432f426d84d61fbc3f4826d0f3104e608b815f027109b6013802d06861f746f9830a84d7072c2e587ea84af009c014826b0992131c13682a9023e04fc2fa8e3b1b82106429f825684db09ac13684ef0ded09b60e5826d0fd509ae2fc826b0f6215643f4426b8bf214c4013802d098a1e14179830f0c9238ec6d882a904d61ce42ad87e884d7072c13587ea898b15540e587eb09fa1114013802d00520aac6d48b471852074411186af0036007c2628dd08bf3072c3f58027005a00a408d813f0bf617e432786451e421e141b187b1088a0aac6d48b47185232fc1118ddf00b239da1b1c3632111072e01380290dea1bdc27986fd1bee1b442fe81cb0f9a046c09f41cb8dea1bdc279802700561bf46fb86cf0c16072c0d4871b035a0aa43638d930c9e1e64376878509f20be485e87591b921fba37ec5570fd11bd613282a9005600a413787390abe07fc10d46ed804e00b483443c78196049a005c00b078d100600584008cab002c32a41bf801606fa375c00b123106de00581b68dd3002c82c46e78016389a372c00b20491ae60058dc68d67002c71246b180163632354c00b0d650bde00582f686e7002c1b9467580161aa2012c00b0049019600580648cdb16842cf812a85030404700427d84fa0a1c140893c8caf167486946179bde10522dcc15f1a3d15360f88f5c84b315242a6854504b1165e18185b886db165c1b645e58226386a150c03d0541176e2a886b08b5b00244e7457d8ace15f22a0c57f0a8101561a280548b53156477a45618aae19b21c1c457070501de01c80768a9f115c35c454186d2393a24ec9bf1f35011e016804688d713b4840439183662a521bace471b4607fc77d84c904a10ac600582ab06ea0dcc17b8087066909d62b08f36809b050c5bb4015802a1e9c02687e6840b052c0a98c5a802f064430b8e2e802b150400a8017040a1cac2af82750db2391c72a877905f238f478b878e84eb37243a6420584ea013601f80410692321c5db80450fb1005e13a80170026004401f8041024e057c72d401784ea011401f804d002e1de40af82b11a1a0ce45c94017840a00542a0804109e2005c1c8845d0f263234075874c872315a46db874d0ad60a2478285570f3d0ac601f8041190e2edc0a38d12802f09d4022803f00820d0c64387d9176d005600a8263002d01362a08049002213e485382690115005e00a82710ee61d7c6a087f8802b00543cf804d0e86012c02480130022005c3b98265011603843af8289167d0136133876f0e7e005e14186751b99005613a85410096004c00a87a30e56158c158804d07ee26fc3c980170f1d01363a6855b09ee15b402642b18ab613dc2b683f10e9a01366e4824303fa0ac436d401786ee3f9200ac2750fba1b6c32e86250ada15040228041002a1d0c00b8377009a0fac2c2875f0fda0a241218ef303fa08dc24e8d52809b156c1f8858f04861d7a00bc04b008a00fc027845d0f9610341fb8bbc802b09d42a0801508ba0e4200ac7dd0db619742b6846b002a12e4370854f0e5d005627b8563002a005c026804f1d1240bc156817903a2429a2a7c6e11de61d42235c04b0026153c23585a90b5911ae3ee86df0bae1b7432c85110096004c23583f10b5b03847b7446b80821c9c1a18e7308d6051c0a58c7a8b530fc400a804d0ab61f7c25c8e0b04e605e213ac5410b3e1e5c288839108ba28a43d7854f0f06159c049856d0a161b6c36c8e470b520fc468b81fb18ca1f8c27b82750e6e156c15882430ead09d613582750ed236f437a45a981261e0c7b787571a821da4025801301c209ac6cc87e28a9f0be471e454188b613a2295cc8506723222294c14b02922de2274c03f008212ce5df8c8d028e347a221c045007e34545ca83391a1d0e46022803f11bd08962b4822487130f5476f43318226383c70d4305804e02a42ed42dd80ba016c260422b8ae2141c15984bb093e195c19d41c98aae157452441c78aae157c724411d8052009c56140578a0e198c32c83450455015617885070675014e0ef81dd1a7900d65d08b9b03b62eb2019c4ef035207d40e340318016153c7338e42805f0d342a0400f872214c41c4400d837207aa005c02f00621db4017800d00621c2c01a800b1bd21ba401981f50a1215a424c84b9001e01462ab83228063002c01a8de900a2003c00585690062110c37386eb0dfa39a472f8d98806300c402880530d3e002c2b4850903ea1b92029c00f1b46391c7348df70aae1d6a028c00b0ad2003401980351eea110c24c84e90e1a003425c811d0e46014436786630b9a1c64551870e80a3003c0068d990e3d00c60058033006a13a47ba402f84c6))) (q (ReplayFast.packedGroup 6 0x74c23b81110b831d6c20682e51f2d153609a8b1283a709cc0e9452182263a42262cdff0a3643a20e9c5cd1bfe3d440e983a71f2d074e2e68dff1ea2074c1ca8f9683a71734290856703e21674262840d00be04442a681cd03a61f3c2e084e70fa339e405a47cf9dfe1f3605180b48f9704c4616454d9bfe13ec6cd45218b9a09943e5854d098a148420680d700961baa2a6c371025514862e6826f04ca1f2c6ff8f5103e216741f884c50aa610341ad856b0b82017c0888e0309f6366c813862f0356027c3bd8d870a4a14842a647cb8a8615142e384df085604aa3e4c1b31d9112b62ce9073054a342425647c789fe0cca3e1c137157d1efe2828a3282bb159c0ae47b78ace057401247af8f5e0a923dac5671eed00a62b380290f630ee41b884588f5f0f446ff47ab869223f23d3c34912ad1e964be834912b11e8e26d90948e631cc404947a19bfe13023cfc02506e60a723cec2d3059a35b2377c56720091af65f886ef19b91a5627584ef106d15362a68d8706920d3439884bb13bd153604986bd0976289c1a28a0089270bb434a40298ace37fc5c683b90b8e0dbc26c8f510925009e014802d004e2b3a05dc4810a9902c605880ba8f3705240a38ba88e9700f43a540fb81f62f1407f8bf28f331e640a2814118dd1e666558149187d1e5637a88188f27116473c90028f2323c43c7c34911d51d1e3a38bc0816302dc05840bb816202ec0598b128f1b00a4015802715891e2e0a48c248d7b23c42ad858b0d7a1adc3318e4720c23b9c54247899bfe159c1d7849b1ea2136476a47859a02149467c47658eca33a23c1cb9718c6054c68047818f02353c63d82331a751e063c08c75045a31a23c0c22f046a34d23bfc22f046a34da395c22f046a336205ac0b50e551df62a38c188ef734545db814719111de60a08c7a8eef314c2928c628ed300e43b4477596ea081463d475f816e1d7a3b9cdff0a363a6a395ca970e562df40a98c3a8bd317a45fd4771845a31423a7c74f0ebd1dbe0a0814919711db62c18dff0ed903f608180fc8edb0b6c1f747658eca31c23a7c0bb0e9d1dae5fd83a31a2506660cc819f1a4d17a65f8852518050c1618285e91e851da601d803716d51d8e5d2814916dd1cee0cf873a8ebb1c343b1472d9892052465a40fb820a040c07d8c54816b1cac396814b02922d9a058c0b5016202e459540b5961202d467140a98eba2e240548b08815702ac05787688ecf1d9c5c740af816a02bc55a4769962602a45c740ab816202e40558abc8ecf081467c4765828e2e8a07ec10901fa2f1a05ec03f017a01923afcf411da22e7a3aec0b101562ae23adc2ed08191d662b484c91ba613023abcbfb179a051c5b04753906a0d1441e474182061d023a8cc970292310237bc89d0dee227a3a7c0ad171d1d3626084b700c91d2e01b8b728e9302b40598ab485373ac415e829b07710a0601c82808e8f051c6474745828e2f4a3a1c14715d51d0608380fb18b9042e07e810b179d1cfe0a48b7a8e7b051c0a58c828e4f02fc393473b85b23fba39ccbc3028a2f2239bc1db03be2d72268c3e101ed0f5e16f83d7022210320cbc03b006e2e1a0cac1951a86065c69441958332066c6924193832606540ce81911a7106560c98d31032a35120c9c193033e066c699425987ba0962238c4710642134239ac11b1fb51cce145887a8e630d341a489e08c6f16141f545bd8b7a3e4c31b472f8692250a396cc431932051c5bf472b8e5605440a2814f16d11cae54b814302822dc20a6c729029a05045bc4729994a05345ca42a3854600920bfc17f0551194e1a4850705ea0cec3298df88de713ac379472785c60d72392c4b91c151c8e32e8eba8e43175c3de471f89da198c32783091fba149a38ec59f0b0241fa38dc1b30e291c6628184bb077d1c5627d84e68e2715a4866471182ca05e2387c5470aa20ec2386c107021604345f9470b873611220a6c14302991c261f98ebf21c11c1e5ef8c99026e2bda382ccfd184604c465b46fb80361bea0b5c16b03191c0e0748e5b0282051c5c147018af215d42bb89688deb0d3437a418183ea060237fc13502662fd237ec119023626f237dc019041d068e6d285bc8087010c0d180648def0d1445346f5868a20ea371c2830dc503b601c80c7045e03b2376c289102900be017899506922632371c97f04f6273235fc28905162192352c02d0056009c58f469384fe0a2c4a0467791360a2443c42b988f60ae232fc1370dc62c72326cced19a608545fa4649989a051c5c244d7835a13d426b436d86da19da30bc0a50146006c02d81888bf711a436485aa893f160c77f43bf8ae2381432e8f15093e0efc2c545f985e60d342c745f585e6163e08d815f1b76105a2bec57d140e0d244f2457d869a0d145164537848615cc2c7450d91ca1afa27ec68702be11b2268c0611db113260d28224898f13b41a684d0898b3a641da44859db60ab21b1c52d0a6e185a187c54b0b3e15f2175c10d04910ace175835c84db12a431741e189e207846cf40e181c2007c0bc426b804e00b45a48b350b122d1210dc55f0435095e036812682eb009c0158b2116460f04570413982ea120a007c00f027217343fd87c50b9e1fcc2ba82570f663a1c3c384f104d619246c9850b0f35095e2e787f30aba095c2ae87c506c61f3c30887871f4a) (q (ReplayFast.packedGroup 6 0x1fe62ce83530f9613e411042e985d20b7401a835c8feb405c05a475d950e380c1a9410382061d720a6c11702991fbe2778aaa878f01cc1e3459189d62a8a0b4c07502d1066606b85908217066c0cc40b98206042a057c0b9015d002e2a7800a8fd7142477440178076005a29cc2830a711f9628189228fc733440e28b0a8de32e743788b6d02922e220d1c28303451f7e14582830ced1cfe3db812a89031e0c39e873e84a701bc24041a38346094a3ecc8cf06a51f5601e803717651f3e04985ad14a11f362c28f648f9707941a947b78b423c223d8cb0d038a334a3cec22f045a31aa3c9c1dd16491206240808a836f436c0db41e58ace3e1a0b4c1e502d109f613e879313ae09e44c4479384fa235a3c2c7cb18551e061d38f5307191dde7a987508ee732546538525193d1dae2758eee8ebf305461c8525185d1d566658c350262347a3a8cb55199604cc68f474f84ca3b1c13047498206306a39cc5af0ba10b0e08980b70a4a0b0c3ea4703817e3a7a375c7b70dd50ebe1768fc281130dc42194085810a02243728276816f0ebc69040a9816e02a2342c47b06a5197e3f1813302622b2a2a6c54d17ca1ce464f454d8a9a1ce40998ad28a9b15345fd464d805e06bc37b45e9841600922e0c02f0dee09fc59f459180da097409340c7818e33e225bc2f908b1120627f81cf09cd10062c88c26816f02dc3a441b5836a075a1d4c75f0e9d0e5e1d48520872b02340ea806e8727073475a438d8b821a12026c7df0e06013472d4389843a3ad2172cd13058730b409b8b4c8537317c0a98b9280a7014c65d81411905064e0c981d399f2316c0a78c9e83271ddc0b585250f0a053c653416b99be053c64a40c7967a04dc61040bba07e388a03ec2fb00f900a63f585cd005100d62498da8805300a40e981f10122022c00e801b200200d419580bb2012074c01481f10712024205dc59d0a3601ba01ac02903a607c404880c701160bec71e4029805202ec23e80350bd1031e2408f56817700a43b584810c9900d60148477071900a601a8029074e0e5c2b482230fb217347a88498806b00a401a8edf0b023ab405d859d0b9a098c0f88dff08b20dc438980c7073e10840b59001003a028405a416b8f1a084405880fb0cbe00bc08c87070ea21d5413d87e71a06377464a40c788b20dc425b85810ad20a6c7b883b9054a12240b540358b9a0b941c980351ea21f6c0f882c3017600a42d9844b1dbe05740638e8b09b610cc7428192818f08441c087ed0eb6031a172c035005215a41dc837108b23b7c5c68f510fb607c416180bb1dfe0574051819282d715a42e284590cc210048014035873e00d404b415d8c5e05ac1124035873e0e540ae82e5081a012c0148edf1ea21f6c0f880bb0b3a170c22c83a5080205ac8018e8520aa044c3ea8773006a360a3b9cb3f0a4a1f3c3ab475b8b22197c292818e875f30dc09b8b5682271fbc67340298b9a00a41d381d302261f6c070875b075d0e361c684588ed707c4541864d85560cba2f4cdff071100a62e681f11506074c3ed80290c9a0aac19783a10726374c75a8da8831f17a40c78bec8b231f942c88133159119362e6802907133d44701418f826e2c12014c5cd00521f6c0f880bb03a619341cf85b3089609dc6ff8f510586063c0208ffb037d063e6ff83891d0a1dcc0c7819383261da40588dff004e2e9c3b287470a4a1e743c08d150eae36540af90b68e8f1d1c3c1464d8052025a1c4ce410f9900a62e587db0176074c13b80290fda02540bc83890c9a197e32f873915a604cc5f24739826204dc57e465f993e2c4c09a876a8c9b1e4432687550e0e197c0a087388eab05240a28add026e1ce2326c64d15be053c3aa402983e200a474287928053074c2e582770b8616743d8825d074a00a23e1c7c316c51fbe597813718251ec60e985cb04ee1fbc2b387b08fdf02542e1859d05ca0e94206825b041a012c3da845905fe01f2151c2f705461e7a3f6c42108951fae2e6840883a717340e947e982263d8a3a5c0390e951f9e01e803918b11f7e3818c4a83a7074c2044035806a1bda2e0ce7117d204cc56b41d383a611f42e08517073e0e842ce8dff09f6126c0e6841f08b1000e3ef87e30fca066c0018cc1008e32f23f2c59117b51f8e57a813717b9000e0018be3008e2f82001c591026e07e457c8613059e000a3efc13102662b3c5688acb0fbe2b223f0c7e10fc604d464a8c9b192e1f7c64e47e397e22fe45f987df17ed1f865878b1116162c243efc19b008d1f6e0318f6c8bd304c40998ada8b83074c23e87db00c21702063c0fb0162009c67b85e91a0a2b7c01c80c68fb7074c1cf83a10fb5148629083308fb713ec7e147d98b3a16046e98521843e14823ebcae9026e2f423eacd2119ce149468947d398be33f40a78ca280a705140a48c4e806b014c01a47cf82961f0a2efc5df0c2607e40ed81df170d1f2e09b8b4a81bf04246f340c7818e037a110c567074e126c08980cd04420cc23dbc011024d1ed61b987b681fb32b407e85250e3b344c3e58cc481fb34846668131186d03ee07e80fa8cc3167485d45f198062c6c09a8ca683a7074c23b85c30b8a1f3c2f881f10f2602d2161c2df058517c6132859d0be219842b384fb204e1c72330c59d0ace13ec33045f18b3a3d4409584290f6a07360e685f08f9f) (ReplayFast.packedGroup 6 0xac617982b109ad16665488a7e8b1729246a0895c8a5f15b42bc896a856314bc158453d8aae162a29dc56d0aee26da29ac55d0aae26c2158c53b0a6a14f42cc41739b523aec0b982b08fb328dc5188a188faf3bbc75e855d13611f4e70887a18f421b623e8ce1910c11a6e495868f11a90ac627f82b08ccf3c9c73488ba877f1a6c33387ee8453421c11483be80a307d4028467d89763bca29fc4f90cf913566fb86c71c76047c20b841509aa14fc6c547cd8c66145c3f547cb9452241a2ccc59908311f0e2af8c668d5f16cc5aa467d8556159c357418b85fe0bf40c580248c8f191c4a5405789da015a2ccc5990cf91e1625d80508cbf141c51641e78aba079a006c51b001904d632f81348a2b1e146864347868e14523d7c5b307191e867238f8e8e8b3984383c6d31f1d1bfe38386ff161a04c456643a1887e410a09acbf3161604d464b43958a4a02da0eecb4f185e04dc68a408983ba04dc1d040719d023d7c0468071011102766f5809c84a7094c1ca809084a70cac12947298e521d1467f4793941e0fe450e478b81721d045fe404385c23d8402146b98d7210c23c4ccf317fe085466a47818f020fe441447819e6229623bdca1507ee283a3adc75b0ef51d365e2814f17ad074e3a681d28ef7279c1fc89f48ef31de41fc83f312251de648183f712111dbe5ad815117ad1cb63968ca119f6053c62e476d8ace3d923a1c74319f61d0c650815117211d760a5815119451ca63a287288d270a1434945c18b82359a120c75d028a09023aeccb902962e123a2c7450ede31323adc3f707e627b23a6c74d028a1de23a6ccb30292311a3a2c14502823202396cc7d0e591d0e3a18cb502862eaa3a1c14502962e0239dc74516c91ce658c874315811bae5d78c81028e33fa1c9c0cb0dd50a6e1c9829b21651bd637a88328dc726545038d41129516fe37185bf13991cde060902b1d8e0c5a394cca5029e3182364c3710ba64352342c06100b20d6a33cc2f906a5192638085b68bcf209c13d882c8bcb12ec1544235991a08d469f45c19776052c68c4521821a1cea25fc4bf07f20fcc46044bf916e0fdc458449385060a2449f442d93a62a3a203c99b134628221ebc283051622621acc50506b10f566d78a4307ee0fcc52d43d19a3e36042318d84879f032c86f43cd972a054c63043cb8fae317a043c08705450e8e3e18b92872f0e5c79c439f873e300458c813519490e861d081db03be2ada1d0c7931575077639b8c0703ba2d7a1cfc39f17d604cc56c439f826e04c458141b589f21aba0c9c20f032606d218ac3150fa50e4e1c98149028e2eb21c9cc7f02962dda18ac3150292050465b43159896051463f42fb991205246b242ed8f162f4a0cec19d0336356216fca7d138e2a02163c55b0ab2242a12dc25b0aa5061e0c3846683cf157c48341878d923b9a0bbc9a712b229dc456414d8036179a042c4eb1be900d627590211f1d000e0428187000616cc2e8814d07420dbc1cf8177006a124c3f6878882ef160c0f38dfe829b0bb4819900700be1e82001c085030e16cc2e8850f0006112422583a106de36a40a686568007061c2d985d10a1e02142ce82ed1fda0b1c1c083a106de101c1cf865708960c0c01a8da9097e145c6ff838902ee0e4c3a683d507a2070c18a82fb014e030c07d87e1014a076400142c7830e16cc2e8850f0891005e69d8ba91ab635741638016853b04dc59441938e263f1a0a6c1a503a20e22088c14d0c921ca2042c187010a1a147018a86810b02141eb83d5030e04441b783a10b6640b42e84085830e0444042819283cf1edc6c8419386de10141d085b30ba2112c2c184570f5e143c1f782bf0f6e0082088c0851afa061a042c1870b6617442c1808507aa04442e38193066e0f5c1ea83cf03ce0e8481641e79d9e1a34068901900da079a0c9c39f217d02160c385b30ba2160c2ce82df07960f4422b85c503260c9c195831b1ef61124129829d074201242a9825b0109064e0c385b30ba20b7c22b83cb030e16cc2e8858308920e841d1873f0eb6064a16fc1870b6617443d785830a4210b41e682df057e380c2e0442d9fee10b41f745c1803a3b3c346808b04ca0082290c1870b6617442c185c7066e0e7c3b6842d86ee11221d7c0cd1f9d0e9e0688f3485d30ddc6da418785d2167c80e85d10e7216c4139827104ce061c2028407085a0ebc1d390a70bca14840398e85024e1f3416e4521802a3f040618065008612fc0f4851d0b82409c093801f01a214822f2cfc1058514863bd83d31e06345a216c3770b3e400c2168db509be0f4c84f852107190ebe2cf8199208e345c46743a78b3e1f641e98d171eca3a520c3cf71203a0ddc7678a871e720e9c80c90a7030e179481983af00be126c75a835e8bcb2a1c16143a79d9e10b480f86790fa10ba61d3858305d20dbc3c083a705d216742c18397080e0e347a985670fe90ba61d385830b3a0ba476785e50f9640ec0958e850ff20b0c176903300be130404b851707a21d723fcc12b04ca40623c0c5670e7d1d767048fc4874f0ba42e887390b3616c4138826702561fe41b7875d074e0ee43c080b507aa1d523aec75d01f91fe679c87cb81fa0e348198f53022202d21d3c3a70a4216141d7475d874e3a2a174c75d150e0dbc17485850ff20ba42c2836f0ba21ce42cd85210f95))))) (q (q (q (ReplayFast.packedGroup 6 0x91c2e9818b0a461e0425f8779140a06d2123c02f03ab09fc37b41b788ae00a20cbc3410d0a0d4c0db85d30872039c37f83af03161e040af84eb0bf5062e049800910de09fc4d640a5814a132c0514163811200ac03c84570b3e172c2e185c504ee058c7a981d50bbe0e4417784b7123232b438e802f0f2207fc37b864d0a3e148c13f8119153213320b1c4570b3e0e340cb84db09ca0bfc3d18247072206ac0b18e790c5e062c02e848f0959091e1c68fcb0be107562cf86790bbe1cda0dbc40903e2174c15c41978b3e400c218854521050226015842900f2167c04480a98b9617142ef8276811301e42e5808900561084214807908ae167c13b85c50152032c27d90de81531f1c05881130ffa0b9459f87310f22091c1ca802f0ffa066c0e180a900ba018416282e105ce3a1478c80270e961ea2054c02f0ffa066c0e18021057a145401e82c9039a1e343d44089829a00ac210842900f2115c2cf8f690d0a0d4c6ef8f190112172c13b408982261ff40cd80fb0c8602a40e1839109fe0cd41718eb10e9614542e28b3f039a1e3470e9009098202dc1668fd70112065a0b6c63708b903362038a0c80f300ac22e837700f2167c0668429084217440b682730b6216bc59f81b706662a1c1a98f690d0a190c19a82e303aa2fbc1c441d5834207a40ea43898042366c81786370b0a129485d41d58b3e07541c4835f0a390cce19982e5074b15f4141802e836f000c4e4416d8056033422e825701ae007c2e882730b6216bc80c835f00b628aa067c3d307490336015845d00f217443d783770b6609cc17490d480f30334065812700f2006c015859f1f823f8c6ef805f084e10a47e5845d0ba21594139817909ee382c51584e70c6e146443840cd8ba23f2c01582730b6616c42d780cd01ca039c00c80cf00b210c473c84e509be07bc2f840cd9f96167c1b8900309ca137c17f867908ba005406683b10be206dc0f58e7902da068402d87ac8be3029405a43019022174c18c42998196095a14bc003005100ae015845883ab1c4470641958a4a1532015c02b0b96116a066c3d3072d00ae09580cd089217c4066844904ee073c0e181d103aa17442ce85c511fa01bc2ef8003052e00ac0958705021232b47a98195062e0d4c180871d07520a6401787d50e821ea613f8fd6862f04246568195077a0c0c18b871d07520c541f080470f161ea42e048fd82560faa066c8fd025603342f8c38d07d73f2c18a40cd8006112c1b7894111fa09dc2e885830b3a112c1b783eb0be213fc1b783ad019925067e585f091fb000c22d85c504ee3d4c2ce81d5025623f42ef806f052e0ecc48ccfcb016923f613b81d11b5237ea32ac36f1fee19541f4429d981a0a7467048e58956318a464c1df03b625023ecc7d919c9214e5988c17026e33aa3cecc25026e33fa3bfc59913891be67e58fe31e72039c03086a281ff0b5407f45f185564032169c54706de37f46eb40ff81fe0b4a2bacfd10ae90f7e57d8be3026e32721d7c9190df10d1e42981f51191064e1d7855280db01b4226808d0b3e109416e84a50bbd063e47988e7125621cc1a388fc8263063c2f840ef979604c462240cd87be0f6c0668192805b03bc472402b805a00ac69543b986de0ee218cc0e701ca0164805429786320a5a3a4c77f0f3a31da084c97b02121d224bdccf3020a2ffa4a1c36f07ce1bec1f48e75076125060448b868d470ddc1f383e90b0a1a8a077c36f01dd23ae4758c1c8203168485440b9817204023eccc11026e2cb2386c7d9160d177e0e781d509cd065e0cb85de8df7150c2a283e88aeb06cc38681d6837715b42ba8980808f2e4c6868d07037602b4023420f8b1208b4443416d86de3f2c1ce80cd07d63a4437d820f05b601640b68f81013d1eb62c28d9a8f53024c00487a90f5a04b23c5c463186204c4664474185aa0b246ba42d3845e31b2168cc2b0262330a080c7410f1604045e242cf859e0b446bf82d31add248e25382dc801f09ac00744ab95da04dc5ea4043808612ac16e491992322b540998be6923304dc0988afe8fb31f64563813317b11f6609b813115e10b3e16a82ce8e1b3c4c6f181e885af14945a1410382061c3416b42d98fb226a20dac1b5137e0d244cf42d799e204140848bfc859f0b3c16b8d7285a30b4416c8d709207024c49388dd1a82238a3b8c77118a902fe05f8dd491e3090c4af41b5869226920b3c167036906960d2817890e3129428e486f8126002445a4837967e20dc1d1486b90e221bc43488730ce621aa475ccf5026e2cea472cfcb1faa0fa2096c2d5025903be07380e51e7203ba1ffc2d507fd237e1b883b48ef703743bd4343929a0d0c4ab48b78b66344a458c0591bbd22761a4834d13b921ee4c78d41128921966188d19026e2d4a1bfcfe301ca0dfc6da482987e61dea379c4bb0de50db61b68c928fd712e415782a5055114463f58511105100d60fa80348303275442f88d5130e060454545378ab614da34dc69b13a920ee1b18ef0906f077c089483382622d8a414c52f0b6d20667098e7c9023023c2658090900333cc6588c1a8ffb306c679813716710efe25d83be8ff705c4501457f94de090c4b6457b8af615fc4c240518a120142297c5770a5d1fe62ab855f12251fd679e8f2b1e3620d23f5cf9314391f8628c81ee89af155c496855f151d) (q (ReplayFast.packedGroup 6 0x1ac000802b04c6411c815871d0b8a07bc01781d50e09014e015827100de014c224807506de116203ac02b04e2098c03780530892112c00085d10b8a170c03a803f0b3a15a42a9820704120bdc2738325052e0eda029c02b04e2098c000806f1b2217442e285c300ea04d4200819b0b3a1bfc2b48211083a107c22b85530e26139c1b282070f1a03ec02981eb00fa174c1908409016215341d782d50a4a04c47ad80ef1bba394413d8629036a26b4004824c80fb113c14b8195076d014e37f80a30c2e07c43868053075e076c11d40759b2216742b480750896112403e80b5008209647c284d10aa6081c15140758b3a364422b8365016901be015826304e215a41c6812b0cda17442e184571eca38cc09380730535000627084e309ba00ac1318271020215a400087371d8e427c02c806f043e0a6403a805180a201e62a985c302c501d627284e309ba0cb409985c3073a0a3a037c02b04e2000408084e109c6137484f807502c63b1c024806f02c2170c03c4161864e13740158569043a126a03cc4e30ad208942a98165083a0dcc224407580ea04040008ec700b2138c015856900f205842e1901682c30404000807500d602d203cc4dd09c2138c099909e80eb04040008ec700b6138427184dd213e1cdc035806f09ca00ac13185691b22053409381990256109c19681c101a23d9403c85c309c207a474d84af02d9000601582630002002c0b184e30192087c13885690b86154c02883148017138427184dd079d000601582630202058c0c48d910dfe16d40d38211080204d40cd800b00ea05a40b3870d0076076c1168297075e040c7f886270c5218ac30286190c2a060c0c2828d03f200040b08503154e13bc2f185210c660b547d5400b8056098c1388163031236442e184e30ad206847c2825901ee1c4c005844b1b5211220d0c02b04c6058c0c48d910169062627084dd005615a41c685c30cc1059e05380a082c70e2c015410184de00aa07ec8290f25014620e870a805700ac13380318ba203f4018802b0b420994028881106320e6c1d685c50b86096c7bd405181fa00c401585a11ea604042e88265012a1714704814f0636094c02d817906560c9c14b874300a2125a0a7c44b0122115c02c814581ea02d2028c4b91b52112422b805102be20fc25f877903ea1af2028c0930012210c437805114a50506030805f098103f60808031005616847a982650ba202542e287371c1205147e5814100b601640c480f51ff20b7407e4141805600c408085d10b8a05040a28fcb04ca16847a9808b1d8e1d3c00c83290a8e3fd407b877d02ce0c5a0a2cf530169050601580311ea60994048808f00b20064078829a8267116c174845c82030404133802a820300c401585a11ea617442e28265208e406402c8bef04be3dec14d40a58ece14943c1405380a608bc1168ae3187a04cc6284053839a08cc5928cdb026632a2018c0311f96036c080802b0b42093c1328267028a16d405a85c30b8a0e5c39680a503723c8c0f5854703f63a4484180591cf242f40a783ab08e205ac05881d30a4a014c16a81a10d4a076402184f90f221cc40a082050336090c14687a50f2a18ec10d82a120520714573414182c6073412187a50f2a086c3d881c502822bda0a7c10107d502960188fcb02020292029c0531a021dcc0a78c62828b1eec0154031820200ac1c6826504ce17442da86ff0b8a100409a8297075e040c0a281b91e4607b470485470aa2083401881a502be06541db844f08920c84864854d01ee1de41a4877b0e9906561c6832509121c9c0ca8130834b0ebc04980090b1204c424483b711e21f2a018c6a90062112a0a2c19b02021bfc0158095049e05140d2815f023a185c386803b045a076c4438807051a0fec0fb84b4834b024c2c481311d521c3411681db1105051637f81450342069438688c9041e04c20a2c21502960514559813716b108563b78e6d02a2077c5778c91038a0854402423b910e22041fb8882840b08140a78149192d081662a8145188105ae3cc816b18a5073662b8ae50266310a0b1c23b195d03be01e803901de1f9a080c02b04ce058c0808fe3039a0eb41cd873f0b8617420e6c10102c6032c7998fcb053504060b1903b0056099c13281010fda14fc80341b785ae144a0cbc6f10a4a2d0c47281490f05064e0638757040a1d9c09b8abc8203058c015826704ca16842e885c30b8a044c0c982e5032e3ccc7b28525016e1234243832f0cb604020cbc2e502261ff40cd802b167e174412f83a303de077c14b8103036e21bc1a48196836f3dbc22c4197806e219416a830502962c5a0c9c11300562cfc2e8903b04be190c1d181ef03be0a5c0c983b310de3da4435817902be1e220c9c02b06a60c7c189810082c700ac1338421084e10a42e885c30b8a1edc08081630ace3f8a0b1c11302c60b94243839482c713e41a940cf99da08cc66d40a9887e0dfa044cbb10e7a340203cc1f1019e3b3a015c02b00f2167c0b1841f015200ac0b1841d083e022403c859f0b96170c2e28277032e06dc0d58f11089e0eb40c941b79f96029605280b4832f00ac03c84570112058c2e585c504ee065c05881c3083e167c2a68401026a07340cd878d036e076485c81ab03f21cc40178613023200a41d78589054204c402183de836f1bfc22b81b7075e) (ReplayFast.packedGroup 6 0x4c61328131036a03740c28e191201065682382650149062e5a188e50292348a0aec92901ba295a0a0c103004e13ac0b4815d0d9e198c0c5885320c2050452b418b833a3f5a052cfff01de1d1c3b280a50a4a0bea0b6c16d04fe23a44dd837d136505b643b88c506fa22ea0aec03b0ac21fc2098c131108d050614e87d9070a16246044131909e0df440a4115802e11cc08a412f904a261c4c18959010212ec1a28b50822b11340a083770a0a057408a813102da1a5482380c705120a0c097849282db05340b64115803e062c0638115208d062e2da87de822b03bc0c5401f822a007a0aec141089a06fc1318125024606641329047018e0a240ae816911c2258c4128195129d057606382890a0a1b1c6c9815d037616da0ccc11704c6099482381990187030c0b4828905161afc39986d1100e21fc06e808120d506660638289051622220b6c16d0aea01cc09380d103171bec7e6416d9ffe3d7c0f4805b1c3904c600f813108663ffc26f8f1282bb3e0c3748620828314bc0b6818b02ba05041448283126e24d4498861b21c1050628281410a663f6429a418b84c6099400d8695018e0a240bb88e112c603743af41778a5e14140e38ebc82db14bc2da816d02ba1f7c3e9415d89260574080416d889a06fc1318265208e05b4063401b8122016c00d4169838e37e20aec0c71ffe03bc0a8413188ea007e2a6801f0261031e0db80c6828313ac0b4401f8a4a100200bc44d002e11cc00f8feb06ee0fa41f3858505c21304351805f1ec5007e2e6801708e6113400f826300da37a47b1805f00c21304065812700e6002c7f584b90fc205740c586ea80db3fac394401f9fd6039c0728fe300b2007c00c86751cf20442032c3e507ce16140a08bee802f173400b40439bfe2a942874017889a005c228806d0972098c1378199022e019401081a11bae1b94021807303d21a540bb842d15120b647c781a59c2a417a0bbc1a50926101c0bb8345018d06967c786c71b2616f20d0c569099208941af848b0982392c0308ea6833315a41bb86e7086608941e4835f09ca137c13682dd03d60626051815080db01b448680170972062421684eb1bf21b3c3318a8920be0b620c7c9d71d4626220c4c44d08a212e413281bf0d2a411c0c18a8f14ce24bc431898b141a02041218aca830724346fc86cf0d9a193c331861f036a060c0c2905f12b6106c480418592a2106c47b418394161f4451b41159ffe0542061c1c71bf216343638d93018501b6226801708a2045413b8183013a124c0b280ef00da0f9a0c1c505038e13ac29c858d025f3bbc49e411588a212e413281bf208e04540b2828912b2253c1a281dc822b1a5428281c70fea1b3c32786631e5216347778753129a38644ab40c39e3a37344ab401788e6173400b40659bd2411a00bc01704c609bc04e8e33022a411c010844d022e15a425c859f0d2a030c03280730dca04bc1128587095205c47bf81a7030610b43fa86c71b8206142f381e11511061606382550311060e282852f02ca0a2414187d7127d019611380648187030c0aec1990859030e0c5816480cb3f4403281e901ae057425390de813b05447a9839e80cb132406181e900ca12f40ae401b9ffe023c04881e90036027209fc5190e35005e0b08103002d04063758f5302c9005e2268425031e09dc00b842d020224342168df90d9a197425c859f02ca06140d985751d0a0b7428c8714820324346fc86d10bfa1b1c6e086cd0cba045c25c807f1ffe3d7c0e7813f05ba07043f089b30cce259200bc50504ee070c719844d084a12e42cf81831ffe3d7c03681d1039e177c1d4876505ba248c60287e10316040400b418f9c6612e413290470342063c3fa86cf0d9a193c32e81b5034a070653a80dd214906d64f88a191c32211a0d2c2ed1801068625c81838a0a14bc0b2828903ba16dc36d86d90cba391c7c785dd03061aec4c34185830a09fc4d989d70d7626ea0ccc7f50d9e1b34331865d030a1fbc41c8861108e18f4427416d8d2a1414145816d117221d4450880d032b03740408ad882db0a2c0b6418f94ce059c6194185830a22ea0c5c50505060a2c1eb876b112d06264d483451339061646b86bb118905b60e38eef1d7a15dc46041018202148c0b641018a5a04040e3869a82db05a42ee81830aee0cfc30e816c830727dc1a28a1e82db063c46a868f13a905a66fc85390d8e14ec7f9416182c20e7a0a8c169048232940a88b9482d3090467f4167951e419c52e41658f3a2d020b1c4230f6d05867ff8111029f03d47ef80f6826b1ae4217413388c20f52084c5770af504062ab82c681f70b2c14040ef81a2095a03ac9bf111d014e1f183dd1d9901461798dda80030004015827100e900060158001043e09c4029802b0ad20142029c053000201f6064831480f3155c37940758b3a1742029c0010056098c10f8569025619b42138078808f0a1413f893a8003011c02981630b3a000403a85c51ef501d60158263008e3644029810102c601ac138814e80df006407b80b4808f058c2ce8053020201bc181806b000200ac131856900ea32b42e2880106521cdc0f7819b0e3a01f41dc81090e0a062c14b83170f1608741ed804680fb0404029806b00ea01bc25b84590862096405a407582c61674029802b04c615a412b85c31ec901be0b1810100a6))) (q (ReplayFast.packedGroup 6 0x1dfa036c00f088201546fc86c71c76046c78580551bf21b1c71d8fd31431019648f841b12ed008e0078473086e394c220802300ca01b45258a6114fa0d841fa85771f262ac403b86da80db046c28280df06b215b40418a4080cb01440e4806c8047019402a8023149a298c53f8df90d9a191432e85a906fa1aec14f8387123d008e02a8df90d8e38ec011408586c63baa03bc6450cba084c27c86c10ad22472036cdf90d8e364c7c990e114bd01960b38a8114e615044c540558aae157452d405182360212011c11b1e163f6c521400f8b9a003a00ec11f0561005e00e802305fa19d2007c473002e003c03b8051052a01941f38feb00aa0272032c05500da058202ac0c302ed005e007807708e6014414a844d037e108c091801700aa3ea41f3806501e2161413180591ebe023c13280c7051204bc4a7408f951e262c546892f14ce12ec1218c1e80ab0a7c02a8263089a06fc282829f1c6614bc04785b70dba1b6c3278645019a11ac4fb89ef0432253a066c8ff142e0df450f408f94b229bc4c3892b01d603745e94055941a2a3c52e8a730b521994327846b1471014621a805502ae11cc079808f0ada033416f849300a1023e0ab812b0262283202ac47300aa0eac0ae405588e610d4079811707320a7c04780f9025a01544fe40f9822e28342768265141a2a0443182f3082e0204269408f81e60eac14f8e3304c609940478695027e03e4080413f931624bc12188ea81f30a244ba894f104a0bcc07c80811be101de007807708e604fc0b6844d052a3e3c3638d9302ee060c6e481611f5215ac499418382da11340bb8f8f0d9e193c275829f02c20ddc21982ef15120b641a2830882ef0084156805d00c20b9c7af8e8517de065c0c9416d886a04ac0aec1511ffe0e7a09fc3ab1fd61ca4061c0211ec601841564077801e01dc21a8473037e005c08b8435052a04fc0ae83e7132e375c5f7835f00c2017c02c82ad1d0a098c011818d04ca030c51581b909b207ca0aec26309d605da09fc423086a0a540ae806504c604fa0aec29f04c605a4366864502ba23dc50589f906fa27c20aec1690d9a187c32286cf0c9e11ac0ae8a4314e225bc20d891682bb071c50c838f0b5229d200bc263002d01de03b815d13fe27ec2ab858d1291057678d86c71b261b3c327829f08d605746e4895282bb3c6c367864f053e11ac5124157823604644e1410d829631ca047d047011d03ce53e811b0219023e7ff808f0122044400c805901e503e608d84170b2a0bcc4fb403b8aae37e4366865d0d9e198c27586710ac21f948309087007606441a780f881cb03ac7198c608037155c6fc86cd0cba164c28184bb04521582007c00f086a11cc2e680e500362a0416f8a7d13fa055c1b7805592ea0a2478e86dd0db6196432e814114f616141f280551445050625d8ef30281055e53e8f930db61894530856d12ea03ac14482390283098c48e401b823604340968a0d003604ac098c609147104b67c986d91c523f4c20b82f313c5006e506898b025a2364131892f04860994431801b01022cea096ca0d050a28e41a28d64821b2a3c50482f3082e19ec36f8dc9130d0396007810d09d6173421a81310aae37e43638dc101ca04b428285390b1a24e2096c5cd025903962ab8df90d8e364c366865d0c3e10d4072856d0b1a142c4a940e592ee155c072413189d629fc2828131138204f629c82831f1e14b42998f9c826325cc2c6855f04c6246a096c9c51d4625da072c263123e07f407241158f424382086c5cd00ef046c04280770aae37e43638e3b1fa61b2c4f240f9821a04b203bc11b00ee282c08d82630f8624b2073cdf90d8e38ec7e98a3681cb3bcc12184b90946085a06fca6f06b22a3a052cdef1fa502860658f3280ef13ac7c786c71c76105c20a82f30a6213544ce401f8e76300200bcfeb01ce03947f1805900320284088400f80ee005c00f84731fd6113406f83770df20e0c1f482110b0a1ca40658f6300b23d7c052800f174e1d1c05581310b121ffc29040df80ee007c2398feb01be1734394816701963f8c052813081bf01dc00b801f08e63fac16785cd0e52032c7b18fe300b203e41088f5f014a2e9c3a380ab0262067c2c487ff022901de00b801f08e63fac226807706ee1be41f486fb0422161439480cb1ec601647af80a5001e2e9c3a380ab093218bc3b48521026101de00b801f08e63fac16780770e52045c0658f631fc6016407c82111ebe02945d387470156067c06f85890263322c68d40df94de1fdc3f9824b01be055a03bcfeb0e523fac16780cb1ec63f8c02c80f904223d7c0528ba70e8e02ac0cf8077022a155c135858d0491045612686291ca21ecc3e281cb0f0d02960398f7c803f045400b84730b9a04c4131842d1512007c08b80a5018e0504068812700e609bc7c785e70da202042fe813d02962b020a0c26f1f1e179c36880810bfa04f40a48aea8263113400f8131032a031c09f842d15121a4c0b486cf0d8e19646e0818f02ba0b3c13b80b1038605020aec5851f520b6402ac2af00a904fe00f8125024609943af869514ea299c0b486cf0d9a193c305861f030612ec0ae85851f5206d437480dd030a3e0c40a86b510ed04c6226801f084a167c7198195018e062c3af8a7514ce12ec0b486cf0d9a193c322861f02ba04c413b813f02d9) (q (ReplayFast.packedGroup 6 0x141409b898f11da0a2478e86d904ce391c77389ee826f23b40ff8fd882630bcc1a6871e806325740368a4b026209bc42084f3026e00c44d5858b149a05a40c188b2826300c4098806d8b9601b45264137806217340b04131826e2572036c06d006305bc4598031149a099c131826514962414420855f09e604c44ae403182de22cc2e6826704c6099452588410a1207d452480310f0a37fc523416f84ce292c0c78265108205bc5268a4904c624142af8da70d9a19ac32e85cd02e5063e131816f149a160c84980311dfd05be4ae828904ce098c525816f120905ce0ab8a3b093a15c436284b9097605ca0c1c4eb039229246fb86cf0cc619640ab851b0306160c5088507069201e45518a470972188402b895d055e27a4122833b09f226ac17790bc830713ac0e48a491bee1b3432e866b02ae28ec24e85710d8a19c425c8173948e0a944ae82af13b104de4d5813702c301b452641379496241413d8137037a22ca09bc55f040229242b9824306ea188c11b817b0356091442041358012060a088c47301c711fc23e808c81af080412840118022035a047c011011d033e0088172811b00440b0400f8022003a02ac01100a901960088064802f004400b4087802204d2027c011010d012e008879e809300443da4045802206fa020c0110d6500fe00886b0804b0044012401f803e1cac067401f8ee2315a00acd6908c63592009c3490bf5004601f8041016a00fc02080111bda108414d40118092013c008835b008a010400a83e7026e057c3e0818f0f2d004600a804b0092004c008803f0082013c0da808d06ae04442418ded003e10d4071418f802a011401f8041177a063c1e08bb502a606ca0dac041007e004400981b7086e13a200ac01503763a040da804b009e103a0ddc013002200fc02081b78252044200ac04b007e010402781111bda06d4206854f002906d623e84e8802b0124008808d002600547ac801e826f01140208d0f18c2346c22186ac803f00fc0208739003e04dc7df4197832e11720d9c0450082357c64083c11ad1069e6468d7907823612097cf930ada04ba0d0c4f9214d05f62838f2e81af035c2f4812682d341742d541558a0e0bc41a2833c81d303a4409815504ca239a074c1c302d2024c2e780e9123624ac0288e3e82d3055447380e908c200ac0da85b308960644224415582aa24ac71c80e90776246a0aac0e912363e3c3638e3b1b822ab2074c1a70126057c07486810f5611a2074c5ff0bb224b420581a70342168c07486831c8e05a2074c09302be00ac4848cc708ce244c1f883770b0605f41f4811701d205548648e3510e5069e0d085cf125605a40d386c6834306cc49685d90d8e0684495843d0b9e06d6049802b0b7106ce0d986c70342102a0d9c1a70366024c01586d102be3a040d0892b087a1e3c1a98d128367175c0d3809300563a0471b41a78bb238fa0d0c1a70b4600c474081a0834f0d9c0d0cf1b11e5067e3b3879b0ee9067631986310d221974550419982be0464652418b80ba0184031818a832f172c22d843d1f4600046e540df8222032406f4195a0360f6476f419384e609c42e58185000210f473f83711d0243547fe826702023f0433c82e5074a2cfa0c8ce81082614fa080c565087a04046e540158092013c1ae80148143108405040cd819a355a0c7c52b16f1062e078865480ef03ac03b4185812600240ab400f88de003a00dc01b1199055e0ab818394a606140c18a55120e3b9c3638d931b92257a0abc15704ce26b20c1c1850b96294c0c1895e830b055c13189ac82af093c3e781851086055c1378906830b024c4af9039035a172c52985571fcd055e0ab8a530b96295404982831e19055e81c8efb0d8e364c0ab8a55050606120abd0391df61b1c6e086cd0c4a281445a818b031e055c421418fa19228f40d5817b0b4e257a0c5c1ff042240e452281210316294c0f38eaf04f6257a0c5ca450b960eec52a41859b9a284a0c1c7cb0126155c2d181831d3a3b9a0c1c09300121f2c01882431bfe421c527416d89da417a09fc16d027e27da0b6c16d13f2050e2e6814282ef05ec006416d928e372436c8e4702da3b9c477416d82da098c4c8416d928e372483d86d882c30194241415d82560004665415783fe06b4553414393e604fc4fb8f8f0da222740a0c5d71c4104fe4fa85cb13f215b42828273106236f4133899082630a1c2bc90c6825f3cfc370412d9d1a08840f241018726237a07cc7511bbe025a079c7a11b91037e6008b6502862faa066c3c11aa9031e3948eab02a1030e08c811b1389023e237806480ef15cc11c40358a1200d2036c58b135501962e7800e80ab008400b402d9b82063a007c47f0b9a003a011c1371581003e007843700ca01b416f8055001e10dc0368065004629f423989750b4215b4511850b0db6197436e860f0512050453d858500ee232c13181b90a3200b47bd816480ef288c50d826510a901b602a811b00ca003c220806d0cf61b7c6e48f93130d01b67e98f0b142d019602a800f086e110402881c900a237e43638d931b923e4c4b9405580aa003c2208023085a2a3c21b8a81023611cc2208a5d0ab210dc540898b0ae6098c4978a67048607f436a86b7210e2a342c28a39005a2a4c1b64055801e110402a84371bf21b3430f806d14fe29340328a4d04c6) (ReplayFast.packedGroup 6 0x194435385270a02427c061812b0b662c02036c27100060d3423085cb0606099c059802b04e601b42fc8857087a0dc40c181011b1243547e0867905c901b6230882d108e20544df80dd02be046409d846d0bee1a0a001c5cb04ce01b454485cf04e201b4503826711ee00ac0af80d913fe09cc0c18101029a000c3ed8fc102f2335a06cc12d04ce10440a1406d825a099c03680d90b9e1114208811f02b903662e7812d04e601b413380d9108e047c0d689650d1618d433d86c305b10366059818504ce0362036c26700da173c138802b1d0204ac0cc8a7880db01b413380a90b3101b6036843f0b9e00040c2815f119e10240998d1a825b099c4ce8197138a10fc09680a91365065e2e7827104ce104409580c3139a00ac07ac15f1949036633982d8815309c405482f9087e02cc2e789bf00560e84467842b0812036412b8864816702cc13880e88167173c108802b0166099c07a812b0b66332a059c2670b9e024c059815f032e0844015819d1fc626c406e8c00833b00ac0498e81087a39fc0ce8998832f173c04985cb0166057c08b8211005607fc0d181971d0210f473f8a0b033b19e41a688b6832f3f8c53a8c008167173c108802b0b96060c1d082110056024c0cc89b11332275c06e834d0e1226dc37c80b2831f01e4442418b88061fa20c3c6d71e3e3b020c1c43d032e3ff2059c353185d02b6056819b03be3f5a00ac01519fd01a605981df0bc201a207dcd1d1a2203ec631412d86e2167c18784f9025904860908f2b1b9e1b1c71d8aac80e316fc038410984620424380896e82ff156c685417388f60192097c749025d05be1458285131103d608d81191381034e07880f506f6034c32b41639ea604520b0cf791fd1055e0d58fe8826b100c4a1413188c200045aa412f9a7a1d2463f82331aa1045603e838c818f1bac7a98b4080e300040a880551ea61bfa01dc001007501560648728807700ec0ec818500aa01c408a80a300b2031a08ac18500aa0544038c36f0b0604ac7118ecd005637fc08a80c900e104561b783e907de101415f40718b060dbc0958ecd005637fc2ce80710a8e0654169407186de159c32b40558a1e06142c1901d00aa159c0b140558b06115c2e384e109b2143c6ff81850b9601540a6811504ee01c414b8aa880e30afc16d805d00c60b8403886ef03ad045628784571bfe0dbc2c1859d0ad23d94816818b057d00ee2c181150076172c46889cb1dfe0296131802a807700ec08a8583030a024c1b78557025e3bfc0158ecd137a1bf405289a0825f024c2ab88c702360294453403b8b060ef422b8eff0e2e37fc0c28093119a0e04740803b113d04562c181150b9623440008efe822b045422b809309d6155c26a8df91dae25c208acdff0b063bfc46680930a06160c77f85a3026a155c25d836f033a3a8c441410f824a0042071c4ed034a18fa06fc0e31bc1015e02b80df021e172c08a89b9025e0fdc4ea412f8052165c4d34115893e043e08780570b962752087c10f0b96037c1a680570bea270a087c4570b86037c1a680570a36172c4dc89a707ee043c27e40df8b9a015c2e589ca80af173402b80df136a160c28d80931342155c08784b081bf015c1a6811501be26da08ac58310060d3408a89a513820bc42c74115869a037e2ea8d9880af173402b8093069a13c40af85fa80af015c2e680de80af155c2e6851b06060bc4017822b0552160402b84b081bf037c4d0410f89da198c02b85e520bd037e6cc86d10bae0c0c1fb8461005e119203ac0df00ea09c444c4075821e225444b807511220fdc0b040df80ea224444b810f112a0fdc433815f01be061c44c40df81be01d4448811511260da444b810f112a0fdc2f94115821e225403a8891112e219c1fb85710056057c8708dad0db60d34322888b04ea3a04447410f80ea173c44c8891022a055a06fc5cb113501d603a889b01be05ba03ac173112e01d415484bb111a037c44c88950fba1b740978663111e131c1b78565021e222a03ac88d0a0a225c06f88990b0a05cc44a87dd0dba193c098889302fe10f403a885882ff225406f889904e209cc404802b1b72233c445413181be226444b88950ac6166c3398131111e222c1b784450556154c001870e82e7037c2e78898821f11140018e5681bf225c087888f01be22541fc81618aae192c446410f81be225427588970aae043c4498df70d9e1b1c3318d931f26226c44685570ca601e43f58590821f0dbc44b8557021e222c21d904f113615b47c987230db5043e06f8895112e36641a686cf0d8e1f946c982a90b0a22343ee889b0a2e015a06fc89702ae15b406f88931c9a1b6471484ce81bf037c447840308a219a421a89431ede043c5f740df912e055c27585571bee1b1c6c980df1e39055e2e6889a81bf21e42ac867702c2224c06f8173055212ec1e286a10d9a131c78b888b11320aec0ab889082e7058444980df0cee145c7d88891111a1ee40b7c5cb1131058633b83810b9a21bc339888c82af28fc44640df8ab2225443c86770b92114c44c8dff02fd036e3bb875501b6037a0a1c12b033104de09b89f10b9627bc4f685570b9a055c0b0814313b601e44f585171f62370c0184161826e27c42e5813713e205842e6815682c3276c4f689ef0aae0ef43ad864a826f27b409b826310f504de4a289ed0ada)))) (q (q (ReplayFast.packedGroup 6 0x3d436386d11c76175c04189731c420d0c2e18e8081070fdc223895680c7160c0144033806216042c185490a8600cc2e180831c6602ec031842b09b619e41e88f51092a04ba031c41300c5025611a8d6a80c704bc0c680630fb60b040d340838b8600cc2c181988067170c132854904c600cc022809502f214fc6e240338b0600c40af80e48063160c01880330b9a09944244079832e3a4c13040338b9a00cc13181b90a3600c42c0858301fe259c0498a65121e155c1218e6b209500ce01885810b0617344b3809314ca0efc45e4031810616042c182650062036c426884b0aae13ac25d8263101e1aac6fb4031810616042c185431e7a1b3c305866300f200c445f86b5006605743f740318b02160c03c896902ee020c79e86cd0c3e152c13284611e46098c0008911048605fc018817102be061a03cc17701063cf436786630b06067425d80790fde228a0cec1770106146c0dc81eb02f615820c3c7e319d105de0418f3d0da217f436786910c1611842c085830a96150c4b58a6b02ee230428d81b91e46000408b8d8f03d6131409f84f91c5505de35a8d9d006605763fd813e81371b3412190c48107160c09d82630106156c0c385810b06026c0ae813b20c6412c0bb814680cf24c40ce899d01e6019a0cec19d131a26640d1813f07ee0c4403341a39332173403385570346264c4ca8dc31319068e4cc80670aae37e436885d7015226540178e20833b17344ca419982a21ca47a98fc90719065e0dc8ec8832739e474287608007000c26b41678006059a0c0c0030301061e001857e8307000c47d417980061a320aec00312d9054e00188d2829b000c43a41478006230a0a1c00310bd05060018a348277000c53741398006275209ac003089104ce0018a5c8263000c4be412d80062492086c0031509041e00188888203000c4c540ff800629a2076c003130d037e00188d4819f000c54740c580062342061c003115902be00188d88137000c5364087800628e2042c00304ed020e00189148103000c4f140678006266a029c00310b501360018a40807f000c50b4025807e0254043826105fa0bfc1068024802302ec03980110196009409a86431d26120c7c183310b9a161a007ce930e51001e6fb86c71b2643846e4896a800b000c002800f02c6000c002800f08a2013409680c902190016001808508a204ac127805303b211e423b84551ca6003c1de8461018a030c1f183e1074e034406482e510ca14540948f33167e02bc3a08067025a052c067809b153a2ffc58b85550bda17ac2f781070c8219bc31c82b5056e0ff41ff8351000a001c14882930a0615bc06e8081060e06c4303890111f2020c37682028187000c228847908ee003c061829a818b1144131812a81870ef47a98e851e66029c065811301722cfc17283cb10ca052416a87fd17fe04740cd80ec810b000c228800f08f2021481d812b08ee0ef4131829b1ea63a14799826500b6029c06280cb022605e43fe88650f1a2cfc17283cb033603fa042c3e1074e0344064851505ca3ccc19c80de80a7000c080847908aa003c22880c3025a014c026875d07c2032438e808506720b4468640858006229445688af02360212029c00308a2003c061812d020211e422a8117025604c41f080c9074e014c28a82e50672229445688af107621a2098c003001e030c14d41018006003c22880c3020204b608f829b01bf032406f411f972601345c180c910650406001800f01860384001800f018611440868101053504363ae870482030e9c41b40e181920a6a06fc3a70745036e00188250202209c27580e11042037c40e80a901b6207a06fc003104a0404413881b1cfa1b6472380de820303842e6882081eb3cf406f40e190360d242ea8003104a037e2758df70aae208a06dc5a51035000e2e7800281b31bd41a68349105d033e39f83dd053501b60368c551716054c67640cd823603d2061ce9302c5020e2e78051023614144708579051216ec04186d9121638a436588f511c216ec36c8e290db619742bc811101d223fc17a84190a62033a059c5cd0b9e2832054c1110152114481f80c3026a02cc3f484b31ea6025a061c45106ee25541f38f55011902ce22880de8153044422886111f46385c09c8bee8123033463c40719a922e8c0a58ce880db1d8c0a3810c80633d4c80c8ba700b22fba00ec5d10007099c00185b5003a02cc01886e302be09c4015800319fe0a241418930806309c4015826700623a04222812b01b500c6138802b04ce000c018843f015201b46b540318166000c13385ad04e200ac09585050c0201b4018811b197100761338271000616d4038801d0122240c1419031032618d44b8867b0dad024600182830166024478e401d84ce01c449d801d060609c40158273102e02040c386af127216cc82386c880e3099c00185b50186064c09580708187000c6e480918dbe175c771406d85120a0c49a401d8166000c13385ad000602cc1a68f9302821b7a001c5cf00da172c0c98a7904ce2734001827310ba197c00e406d80da070c001830301020d3406185b3012211841a94091969a34bc048904700b6016438e822301c1030e0618003069a01b404081c3060609c42d98131208e40ac180871c818705c4001834d00da020427a81c30b960c0c133859b0e4a13dc857829f0616) (q (ReplayFast.packedGroup 6 0x109c214800502060b5408987c70a4a02dc81e8515007a004c78c829b1d263a1416e85190f921c52009c06100b212147428027015a0e8a005c04b010a006c0958fcb1f82032c7f1800b061a004c21080150de2067c292801709f6159c0eb84911d71005600a84790025005601580138036032c093807b1fc60c346ef805900c23f047e5812b0c5a3a041ae819f002a004c0c1401582be0f3400a404b80363d4c077807f005a031c01ac5290799006e01a801b006a3d4c000808f016a3f2c38280478eba047a01ac03500aa0e7a01ac001011e0452019c45b000a117a018cf5302220e3200dcf5302a1004e049800f0056004c018803b0b2637fc6fc86cd0d8e370475188dd12ce25e40ff8718802700c401d8013137a238c4da855f0056061474080671caa015c3668625003500c6018855f006607fc2df8eb28067273479d8dc9127500c64718da1124d006e03a893b008e01dc04940138036004c01d811b09d63e3c3638e3b0e6a10544da853109a9006e0af84110256046c0008ca48027046c0098053099e1a2433d8dc90da23b9c46d4013882204ac00989cd00560332009c02b0242104409580cd0125003e2ab855f01d1002600e80078b9a0024028801b1bfe171c2808263097200c40078013000e00ec04c809b018605340af83490a1a3bca003c00f0b9a00c400d84b900a2098c00485c70a02004c0198dff05ba35dc05180068027004c07480df0abe0c8a003c0091bfe3dac01485c709be16848378e33009e049409180350122159c1b885530416001c153804a812335f404a8098806b00a40048035030a12fc04c809b177a030a027ce330b42104c04c8091034e371409a853f05561db4027833680670144018801b1bfe0b740c4401b80121734018800f0002171c6ff8263013200cc062803b0126006c45e4033813e00cc06f409f8136054c0af84bb1a45026e2ab8df90d9a197404d88690cfa22a204dc5571bf21c8436840999106041c43e818f110d02460a3886d117e1fe404d8df8806301440184089a0ae0f4203ccbb71ac6344a00bc4810111003e03c85cd0012003c04885c709c2099400b8261052e03440fa80db01ee03c401d8685050a005200bcdff0b42151c10683c30bb6065406980c905a601843428185057e0f4412e8017026902462e68000801f01e400781f500a2099406d82850dd501462e680a4801f17340ec800f0b8a014203cc1d900f21bc4749816a80f30764048807900e102462e6800904b23b34015407980f2028c2a3805901a5018e2e680028087115c021405382363be2022cf530535010603980cb0142049c0188e92805b02d46c8829a800f043c020400380060014003802d022201143638e3b0e6a29fc1318025000e262471980eb05363d4c74288b1079501160678ee71e7a03a413488608007011453f802d019e098c001811b01cd01160168111131202a400380eb1da60112016c0cf1f1e00b43634051801202942e3403586e23b340158e808027004c13280348027014c01a801304fa014403180ed047a2622031c119035e142434586991cc21c1c06740518272275c49e85bb0db2391c773826f01d1004e00980630b9a024c0af8053006a0244028401380a6018c2e68093002603a2048c4eb047d018e09c85cd01da014c04981590281004e0af84eb140a004c4d24053806a099444380df00ea1d14751405189d626941a484690d0e198c83a8aa2806b014404980350286018c13180e900a63b9a031c035028613ac405882b02d2036a028c5cd006a218401a8063108a202c0a1805105160d1c41e8dcd01321b7436f86590c06055441a85d30c22045c003815b01b5018e01a814309d60de43638d9300c6024c2e688611b92036a031c14309d60de4029c6d10bae1ef441e4035806a018c0b781f500a5018e01a88d701be03cc4434053803a04446a3403580c6093c02985cd012613bc0e180910b0200d40c0409180c6014c2e6809309de024401ac1690f4e00d2048c063049e014c0d481f509de070c076818104f21f3406b406380a617340498091134a098c031409183ea13bc0be869d0c1a1a7c72385ab10a203b2031c0e90126018c048802b1bfd018e0d481f509de05f404c869f0d3a391c3068da700c6078a048c4ef0282255c51785ab07da1a5a031c28501d9014e06f85cd012600ce0af80131155001e09d84eb143a141c0198a71027a26dc00382630ff100ce1b5813b02be2874009c4eb002500c60048efe8033190c259400d8e0a415c59f40098b9a170c00c87290066014c1f88093001200c42c0858304c6097c006851b03de07ac2628f530c863a14058805905ba37646ef809102ea162408580fb16860524255400d80660994006826301061b3c30580190126014c0c285810b06018c5d385890e8e0b740c882b3033e03643c8824304761ad44a540638a9601e200cc5830a96150c06980f71c66000402c80191e46027c0a8400d806604c42c0810d0126099400640538066024c2c0826500c60434098800d80a6098c09682430ab6412c1df817b001a0312031c26500c6036c2c0803312f2024c2ab856b01763a3a031c03300c61adc72380839e56024a031c033012616042b585370a7a12ec1318920806700cc031808281771b3432e84bb0a79020e0af80011a3500ce019826500620fdc1f980ed12c2) (ReplayFast.packedGroup 5 0x94006400f802a04441318f53004a003c59f4015802a00f418a80c9004a1c1200ac2630029005e37586f1002e11e4292819e80570b74260901900c2377c59f4025800e000c00e40158056008a001c02504c6000c01180110222005401083a71f96025a00ac0231fd20052012c111000600140128e331d260a6a012c163008d000e0018008802b025c007c0531bbd000e088801b000600440118035009a006c0018011004600d401980c9012d000e00d801504c606e40038005011e11e423b800f1bf21b3c36386911b2600e40128123024a38cc01f81e90fc21bc40cf806d02f61efc29281090c9212840018985048624a201fc06b1d0a017402d80591bbe013c02484c0802b0054004803f04c609940028023006a0444028805f01f101460048015000a008c01f8265006a104c0dc8355009b01cc0288128802b002401f8007009a0154039826500d604a4065845f00290156003845f004501360dc804d000e00fc719845f0041014e02c8e84806b01ac1d38033800e00cc01a404f9ea6403c161403f807e001c0278052807f001c01f8011003900fe131802b011e0094092812308f200fc7a98e8500b2377c172811308ee149405b82dd009306847c18049006d00fe131802b011e0094228803e80a702bc1428100809b09841e180b4807f38cc14d4039800e00ca01bc011097211442298037026e00e452d8a1902663cac70a816c807304dc282803f0cfe16dc36e86d90cc6391c0b68f2b142900de25c803709d615746fb86cd0d8e19746c9801108a200e4870851080730044228845300c61aec09f80e3144100de0088479011e114422980370166021c1a281671af500de0088479011e1144026805300723a1405580790b82038459f811305aa0e8c3fe8289006e052c0cd811d17fe037417540398852016405380d51ec60f2c17280b910ca2cfc01c82d502920a243fe8113023a2ffc06e8ddc80a7006c823404d822a053c18a403f826e013401f881902d90046054801080a3032c00a40118222008c0298643011a3d4c028859f012e008c00887e880a7044425980519c66008a027c28b0512041a025c72f129500f60478022804f04ac011c72901920272010c0350dd5006e13782650015004e3428bee80170084005804b02ca0084009800b009602140e1801b004e052c0118b64804f01c408e8b19172a30044758037020a066c056806906060d2c1a981dc8037008400d80130256012c0058097084a0214336801d1d26146c38d40218056004e005804b002611e40b980968027006c0958021010a012c005801308ee005608880968027070c3368065011a1ff459f886505ca))) (q (ReplayFast.packedGroup 4 0x17402d80bd0002001e088829a800300040048023002a001c00780130059005600e80150255003e007815f1a29001e00e80070e06130c0138015002d001e00e8eff0b0600a42c085490a96006c00380210986002c108800f004e01040af8015017204746748017017e1f9c4758225033618bc00f80db03ee09241628759005d00862ce806b1ffe055c18d8160800f00040128033003a001c04b80cb01920c3401040258066000400e80250036001c044800e80670004011402f9bca0c741a9402d805a0082015c3b5006e0b0a012c2970039003e007801c802f074c0cf812b1ea60c3406582e508420772007c01700760004011812b001e0d4c0128f53061a032c0ee4025804600ec7198020802f06140008e81004d0056007829708ae160c003800b0ad23d2c55480d300c2010a007c0010052003c7408185069203f40af8d1a801f003c1a6804b001e0d341a480810e623cac3638dc1000e3a8c017400f800e00bc0c186471d4639843698082801b002400a800d000a38cc088802504c6005c00a800d000a38cc00781111d3e0a6a007c0150222098c00680051c660094007801780b2377c0228b3e801f003400a811104c60014719801b0372009480c8b3f1bbe3f8c02f80390326005c3f0802a801b044400a800f0042032470b808d0036) (q (ReplayFast.packedGroup 2 0x2400580011d0a001471980068007002c00480010222006c0019019167d002e004800102220e3401180050016006c037808a801700c400040098002044400484790182025a004c001022200241c6800d012e002c0958477034215a4213802a8013016402d805d000202f40048023000a0512004c05917de) (ReplayFast.packedGroup 1 0xa000c000811100f900160028e33000600341e3802c800b000c0648001000a000c0c5808d02220062001c001000e00440018026800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22092 : (runProg 6 (evenMask 217) (s22092,get4 s22092 0) p22092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [5, 39] [48] 0 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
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
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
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
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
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
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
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
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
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
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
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
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h47 h56 h64 h78 h79 h91 h94 h96 h103 h114 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s22092 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4730,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u57 Z1248 57),Z5688,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2268,(R (R Z7079 u47 47) u80 80),Z2268,Z2268⟩,Z3462⟩,⟨⟨(R u14 Z248 14),(R Z5213 u91 91),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1568,Z5837,Z1568,Z1568⟩,⟨(R u128 Z2497 128),(R (R Z7262 u47 47) u95 95),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3758⟩,⟨⟨(R u4 Z555 4),(R Z5372 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1919 u103 103),(R Z6775 u46 46),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2806,(R (R Z7459 u80 80) u95 95),Z2806,Z2806⟩,Z4182⟩,⟨⟨Z935,(R (R Z5500 u91 91) u124 124),Z935,Z935⟩,⟨Z2136,Z6927,Z2136,Z2136⟩,⟨(R u121 Z3036 121),(R (R Z7837 u46 46) u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩,Z4486⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5095 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1322,(R Z5724 u103 103),Z1322,Z1322⟩,⟨Z2325,(R Z7139 u95 95),Z2325,Z2325⟩,Z3570⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z5256,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1734,(R Z6513 u92 92),Z1734,Z1734⟩,⟨Z2635,(R Z7302 u80 80),Z2635,Z2635⟩,Z3828⟩,⟨⟨(R u15 Z615 15),Z5398,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1964,Z6799,Z1964,Z1964⟩,⟨(R u56 Z2871 56),(R (R Z7484 u46 46) u80 80),(R u56 Z2871 56),(R u56 Z2871 56)⟩,Z4246⟩,⟨⟨(R u68 Z999 68),(R Z5535 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2174,(R (R Z6978 u46 46) u88 88),Z2174,Z2174⟩,(R u121 (R u117 Z3149 117) 121),(R Z4546 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5149,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1397,Z5759,Z1397,Z1397⟩,⟨Z2385,(R Z7177 u92 92),Z2385,Z2385⟩,Z3620⟩,⟨⟨(R u68 Z373 68),(R Z5282 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1815,(R Z6728 u47 47),Z1815,Z1815⟩,⟨(R (R Z2717 u120 120) u124 124),Z7377,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3864⟩,⟨⟨(R u15 Z706 15),(R Z5430 u91 91),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z2030,(R (R Z6853 u47 47) u95 95),Z2030,Z2030⟩,⟨(R u57 Z2929 57),(R (R (R Z7634 u88 88) u92 92) u95 95),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4306⟩,⟨⟨Z1070,(R Z5563 u124 124),Z1070,Z1070⟩,⟨Z2198,(R Z7034 u47 47),Z2198,Z2198⟩,(R u128 Z3242 128),Z4596⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5191 u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1499 u95 95),Z5794,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2454,(R (R Z7199 u47 47) u80 80),Z2454,Z2454⟩,Z3708⟩,⟨⟨(R Z487 u78 78),(R Z5325 u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u68 Z1854 68),Z6750,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),(R (R Z7426 u80 80) u88 88),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3886⟩,⟨⟨(R u1 Z825 1),(R (R Z5470 u91 91) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u57 Z2086 57),Z6895,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2956 57),(R Z7782 u95 95),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4366 u91 91)⟩,⟨⟨Z1151,(R (R Z5660 u103 103) u124 124),Z1151,Z1151⟩,⟨Z2233,Z7060,Z2233,Z2233⟩,Z3355,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5059,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 Z1271 121),(R Z5705 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2289 u124 124),(R (R Z7107 u88 88) u92 92),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3530⟩,⟨⟨Z270,(R Z5220 u91 91),Z270,Z270⟩,⟨(R u15 Z1572 15),(R Z5851 u124 124),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u114 Z2598 114),(R Z7280 u47 47),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3762⟩,⟨⟨(R u4 Z563 4),(R Z5379 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1945 u46 46),(R (R Z6781 u80 80) u88 88),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u56 (R u53 Z2810 53) 56),(R Z7466 u80 80),(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩,(R Z4194 u91 91)⟩,⟨⟨(R Z964 u91 91),(R (R Z5507 u91 91) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z2158 u46 46),(R (R Z6934 u80 80) u88 88),(R Z2158 u46 46),(R Z2158 u46 46)⟩,Z3072,(R Z4502 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5110,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1343,(R (R Z5735 u103 103) u124 124),Z1343,Z1343⟩,⟨Z2336,(R Z7148 u46 46),Z2336,Z2336⟩,Z3585⟩,⟨⟨(R u4 Z335 4),(R Z5263 u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1749,(R (R Z6585 u46 46) u95 95),Z1749,Z1749⟩,⟨Z2648,(R Z7323 u95 95),Z2648,Z2648⟩,Z3833⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z5411,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1969,(R Z6821 u88 88),Z1969,Z1969⟩,⟨(R (R u56 Z2881 56) u64 64),(R (R Z7518 u46 46) u92 92),(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩,(R Z4270 u103 103)⟩,⟨⟨(R u53 Z1027 53),(R Z5541 u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2178,(R Z7003 u95 95),Z2178,Z2178⟩,(R (R (R Z3181 u30 30) u46 46) u64 64),Z4561⟩⟩,⟨⟨⟨(R u68 Z160 68),Z5158,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1415 u32 32),(R Z5765 u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2397 u78 78),Z7183,(R Z2397 u78 78),(R Z2397 u78 78)⟩,Z3671⟩,⟨⟨(R u65 Z415 65),(R Z5289 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u4 Z1825 4),(R Z6736 u88 88),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2725 53),(R Z7388 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3874⟩,⟨⟨(R u15 Z711 15),(R Z5446 u91 91),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u56 Z2038 56),Z6861,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2937 121),(R (R (R Z7657 u47 47) u88 88) u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4322 u91 91)⟩,⟨⟨(R Z1100 u30 30),(R Z5569 u124 124),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2215 u47 47),(R Z7044 u95 95),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u128 Z3293 128),Z4614⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5197 u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u94 Z1531 94),Z5800,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z7221,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3718⟩,⟨⟨Z493,Z5339,Z493,Z493⟩,⟨(R u68 Z1862 68),(R Z6760 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2753,(R (R (R Z7431 u47 47) u80 80) u88 88),Z2753,Z2753⟩,Z4134⟩,⟨⟨(R u65 Z849 65),(R Z5476 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2095 57),(R Z6902 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u114 Z2981 114) 121),(R (R Z7788 u47 47) u95 95),(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩,Z4396⟩,⟨⟨(R (R Z1176 u88 88) u95 95),Z5664,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2238,(R Z7064 u46 46),Z2238,Z2238⟩,Z3382,(R Z4697 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5081,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1288,(R Z5709 u103 103),Z1288,Z1288⟩,⟨Z2295,(R Z7113 u88 88),Z2295,Z2295⟩,Z3546⟩,⟨⟨(R Z280 u78 78),Z5226,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u1 Z1672 1),Z6005,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 Z2602 114),(R Z7293 u80 80),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3789⟩,⟨⟨(R u68 Z581 68),Z5385,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1950 u46 46),(R Z6786 u80 80),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2820 53),(R Z7472 u80 80),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4214⟩,⟨⟨(R u4 Z976 4),Z5523,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2162 u46 46),(R Z6941 u80 80),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3076,(R Z4518 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5129,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1348,(R Z5745 u103 103),Z1348,Z1348⟩,⟨Z2346,(R Z7163 u46 46),Z2346,Z2346⟩,Z3593⟩,⟨⟨(R u4 Z345 4),Z5268,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1770,(R Z6677 u47 47),Z1770,Z1770⟩,⟨(R Z2660 u113 113),(R (R Z7349 u46 46) u92 92),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3840⟩,⟨⟨(R u14 Z653 14),(R Z5419 u91 91),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1973,(R Z6827 u88 88),Z1973,Z1973⟩,⟨(R u57 Z2917 57),(R (R Z7567 u88 88) u92 92),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4278⟩,⟨⟨Z1044,(R Z5548 u124 124),Z1044,Z1044⟩,⟨Z2183,(R Z7007 u95 95),Z2183,Z2183⟩,(R u128 (R u94 Z3199 94) 128),Z4569⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5165,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1469 u30 30),(R Z5771 u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2428,(R Z7189 u80 80),Z2428,Z2428⟩,Z3677⟩,⟨⟨(R u65 Z424 65),Z5296,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u4 Z1833 4),Z6741,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2731 53),(R (R Z7400 u80 80) u92 92),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3878⟩,⟨⟨(R u15 Z719 15),(R Z5453 u91 91),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z2052,Z6872,Z2052,Z2052⟩,⟨(R u121 Z2944 121),(R (R (R Z7701 u46 46) u92 92) u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4332 u91 91)⟩,⟨⟨(R u94 Z1119 94),Z5579,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2220,(R Z7049 u46 46),Z2220,Z2220⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128),(R Z4638 u124 124)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5201,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 (R u94 Z1539 94) 96),(R Z5815 u124 124),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨Z2482,(R (R Z7235 u47 47) u88 88),Z2482,Z2482⟩,Z3729⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z5356,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u53 Z1874 53),Z6766,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2761 53),(R (R Z7439 u80 80) u92 92),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z4154⟩,⟨⟨Z864,(R Z5481 u91 91),Z864,Z864⟩,⟨(R u121 Z2115 121),(R Z6908 u95 95),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3002 57),Z7806,(R u57 Z3002 57),(R u57 Z3002 57)⟩,Z4414⟩,⟨⟨(R (R Z1180 u88 88) u95 95),Z5671,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2242,(R (R Z7070 u80 80) u88 88),Z2242,Z2242⟩,Z3413,Z4707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5090 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1311 u30 30),(R Z5716 u103 103),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2320 u46 46),(R Z7123 u92 92),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3557⟩,⟨⟨(R u15 Z301 15),Z5233,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u65 Z1698 65),(R Z6257 u95 95),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u114 (R Z2610 u113 113) 114),(R (R Z7298 u80 80) u95 95),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,Z3809⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z5390,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1957,(R (R Z6790 u47 47) u80 80),Z1957,Z1957⟩,⟨(R u117 Z2845 117),(R (R Z7479 u46 46) u80 80),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4226⟩,⟨⟨(R u4 Z984 4),(R Z5529 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2167,Z6953,Z2167,Z2167⟩,(R u57 (R u53 Z3123 53) 57),(R Z4533 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5137,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1364,(R Z5752 u103 103),Z1364,Z1364⟩,⟨Z2377,(R Z7170 u47 47),Z2377,Z2377⟩,Z3606⟩,⟨⟨(R u4 Z352 4),Z5275,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1799,(R Z6719 u88 88),Z1799,Z1799⟩,⟨Z2666,(R (R Z7367 u47 47) u95 95),Z2666,Z2666⟩,Z3860⟩,⟨⟨(R (R u14 Z674 14) u46 46),(R Z5423 u91 91),(R (R u14 Z674 14) u46 46),(R (R u14 Z674 14) u46 46)⟩,⟨Z1984,(R (R Z6835 u46 46) u92 92),Z1984,Z1984⟩,⟨(R u57 Z2922 57),(R Z7586 u92 92),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4293⟩,⟨⟨(R u117 Z1064 117),Z5557,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2187,(R Z7024 u47 47),Z2187,Z2187⟩,(R Z3233 u64 64),Z4586⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5175 u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1473,(R Z5786 u124 124),Z1473,Z1473⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z7195 u80 80),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3684⟩,⟨⟨(R u65 Z431 65),Z5312,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u4 Z1838 4),(R Z6745 u47 47),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),(R (R Z7412 u80 80) u92 92),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3882⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R Z5462 u91 91) u103 103),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6885,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u57 Z2949 57),(R (R Z7730 u47 47) u92 92),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z4349 u91 91)⟩,⟨⟨Z1129,Z5586,Z1129,Z1129⟩,⟨Z2225,Z7055,Z2225,Z2225⟩,Z3341,(R Z4661 u124 124)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z5208 u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1564,Z5822,Z1564,Z1564⟩,⟨(R u128 Z2488 128),(R (R Z7245 u47 47) u92 92),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3738⟩,⟨⟨Z546,(R Z5365 u103 103),Z546,Z546⟩,⟨(R u117 Z1905 117),Z6771,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 (R u114 Z2785 114) 117),(R (R Z7455 u80 80) u95 95),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩,Z4171⟩,⟨⟨Z911,(R Z5489 u91 91),Z911,Z911⟩,⟨(R u121 Z2123 121),(R Z6914 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3012 57),(R (R Z7827 u46 46) u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R Z4472 u103 103)⟩,⟨⟨(R Z1203 u32 32),Z5679,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2254,(R Z7075 u80 80),Z2254,Z2254⟩,Z3454,(R Z4724 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4732,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1256,(R Z5690 u124 124),Z1256,Z1256⟩,⟨Z2269,(R Z7080 u80 80),Z2269,Z2269⟩,Z3465⟩,⟨⟨Z251,(R Z5215 u91 91),Z251,Z251⟩,⟨(R u15 Z1569 15),(R Z5844 u124 124),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R Z2502 u80 80),(R Z7263 u95 95),(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3759⟩,⟨⟨(R u4 Z557 4),Z5373,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1924,(R Z6776 u47 47),Z1924,Z1924⟩,⟨(R u56 (R u53 Z2807 53) 56),(R Z7461 u80 80),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩,Z4186⟩,⟨⟨Z938,(R Z5501 u91 91),Z938,Z938⟩,⟨Z2140,(R Z6928 u46 46),Z2140,Z2140⟩,⟨(R u121 Z3037 121),(R Z7838 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩,Z4488⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5099 u91 91) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u94 Z1331 94),(R Z5730 u103 103),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2328,(R (R Z7141 u46 46) u95 95),Z2328,Z2328⟩,Z3574⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z5259 u103 103),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1743,(R (R Z6517 u46 46) u92 92),Z1743,Z1743⟩,⟨Z2639,(R (R Z7303 u46 46) u80 80),Z2639,Z2639⟩,Z3829⟩,⟨⟨Z644,(R Z5400 u124 124),Z644,Z644⟩,⟨Z1966,Z6801,Z1966,Z1966⟩,⟨(R u56 Z2875 56),(R (R Z7486 u47 47) u80 80),(R u56 Z2875 56),(R u56 Z2875 56)⟩,Z4250⟩,⟨⟨(R u68 Z1006 68),(R Z5537 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2175,(R (R Z6979 u47 47) u88 88),Z2175,Z2175⟩,Z3158,(R Z4548 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5150,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1398,Z5760,Z1398,Z1398⟩,⟨Z2386,(R Z7179 u95 95),Z2386,Z2386⟩,Z3635⟩,⟨⟨(R (R Z384 u80 80) u88 88),Z5283,(R (R Z384 u80 80) u88 88),(R (R Z384 u80 80) u88 88)⟩,⟨(R Z1816 u103 103),(R Z6733 u80 80),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2721 53),(R Z7379 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3866⟩,⟨⟨(R u15 Z707 15),(R (R Z5443 u91 91) u103 103),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z2032,(R Z6854 u95 95),Z2032,Z2032⟩,⟨(R u121 Z2930 121),(R (R (R Z7639 u46 46) u88 88) u92 92),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4308⟩,⟨⟨Z1076,Z5564,Z1076,Z1076⟩,⟨(R Z2210 u47 47),Z7037,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u128 Z3243 128),Z4601⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5192,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 (R u94 Z1527 94) 96),Z5795,(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨Z2472,(R Z7200 u80 80),Z2472,Z2472⟩,Z3710⟩,⟨⟨(R Z488 u78 78),Z5333,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u68 Z1857 68),Z6751,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2750 117),(R (R Z7428 u80 80) u88 88),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z4122⟩,⟨⟨(R u65 Z840 65),(R Z5471 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2089 57),(R Z6897 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u114 Z2977 114) 121),(R (R Z7783 u46 46) u95 95),(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩,(R Z4378 u103 103)⟩,⟨⟨Z1153,(R Z5661 u103 103),Z1153,Z1153⟩,⟨Z2234,Z7061,Z2234,Z2234⟩,Z3357,Z4668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5070 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u121 Z1279 121),(R Z5706 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2291 u124 124),(R (R Z7109 u88 88) u95 95),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3531⟩,⟨⟨(R Z275 u78 78),Z5223,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u15 Z1573 15),(R Z5866 u124 124),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u114 Z2599 114),(R Z7284 u47 47),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3763⟩,⟨⟨(R u4 Z564 4),Z5380,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1946 u46 46),(R (R Z6782 u80 80) u92 92),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2817 53),(R Z7468 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4198⟩,⟨⟨Z966,(R Z5508 u91 91),Z966,Z966⟩,⟨(R Z2159 u46 46),(R (R Z6935 u80 80) u92 92),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R Z3073 u64 64),Z4506⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5112 u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1344,(R Z5736 u103 103),Z1344,Z1344⟩,⟨Z2342,(R Z7154 u46 46),Z2342,Z2342⟩,Z3586⟩,⟨⟨(R u4 Z339 4),(R (R Z5265 u103 103) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u114 Z1755 114),Z6653,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2649,(R (R Z7334 u88 88) u95 95),Z2649,Z2649⟩,Z3835⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z5415 u124 124),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1970,(R Z6823 u88 88),Z1970,Z1970⟩,⟨(R (R u56 Z2883 56) u64 64),(R Z7542 u46 46),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩,(R Z4272 u103 103)⟩,⟨⟨(R u53 Z1030 53),Z5543,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2180,(R Z7004 u95 95),Z2180,Z2180⟩,(R (R (R Z3182 u30 30) u46 46) u64 64),Z4562⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5160,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1419 u32 32),Z5766,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2398 u78 78),(R Z7184 u46 46),(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3672⟩,⟨⟨(R u65 Z418 65),Z5290,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u4 Z1827 4),(R Z6737 u92 92),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2726 53),(R (R Z7392 u46 46) u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3875⟩,⟨⟨(R u15 Z713 15),(R Z5447 u91 91),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u56 Z2042 56),(R Z6865 u46 46),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2938 121),(R Z7661 u88 88),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4326 u91 91) u103 103)⟩,⟨⟨(R Z1101 u30 30),Z5570,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2216,Z7046,Z2216,Z2216⟩,(R u128 (R u96 Z3294 96) 128),Z4616⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5198,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u94 Z1533 94),(R Z5808 u124 124),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z7223 u46 46),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3719⟩,⟨⟨(R u15 Z512 15),(R Z5352 u103 103),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u68 Z1863 68),(R Z6761 u47 47),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u56 (R u53 Z2755 53) 56),(R (R Z7432 u80 80) u88 88),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩,Z4142⟩,⟨⟨(R u65 Z851 65),(R (R Z5478 u91 91) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2097 57),Z6904,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2999,(R (R (R Z7791 u46 46) u47 47) u95 95),Z2999,Z2999⟩,(R Z4409 u124 124)⟩,⟨⟨(R (R Z1177 u88 88) u95 95),Z5667,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2239,(R Z7065 u47 47),Z2239,Z2239⟩,Z3384,Z4701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5085 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1291,(R Z5710 u103 103),Z1291,Z1291⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z7114 u46 46) u88 88),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3547⟩,⟨⟨Z281,Z5227,Z281,Z281⟩,⟨(R u1 Z1674 1),(R Z6157 u47 47),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u114 (R Z2607 u113 113) 114),(R Z7294 u80 80),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,Z3801⟩,⟨⟨(R u68 Z587 68),(R Z5387 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1951,(R Z6787 u80 80),Z1951,Z1951⟩,⟨(R u53 Z2821 53),(R (R Z7475 u46 46) u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4218⟩,⟨⟨(R u4 Z978 4),Z5524,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2163,(R (R Z6942 u46 46) u80 80),Z2163,Z2163⟩,(R u57 (R u53 Z3110 53) 57),(R Z4520 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5131,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1349,(R Z5746 u103 103),Z1349,Z1349⟩,⟨Z2347,(R Z7164 u47 47),Z2347,Z2347⟩,Z3594⟩,⟨⟨(R u4 Z346 4),Z5269,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1782,Z6715,Z1782,Z1782⟩,⟨(R Z2661 u113 113),(R Z7364 u95 95),(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3854⟩,⟨⟨(R u14 Z654 14),(R (R Z5420 u91 91) u103 103),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1974,(R (R Z6830 u92 92) u95 95),Z1974,Z1974⟩,⟨(R u57 Z2918 57),(R Z7576 u88 88),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4282⟩,⟨⟨(R u117 Z1053 117),Z5550,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2184,(R Z7018 u46 46),Z2184,Z2184⟩,(R u128 (R u94 Z3200 94) 128),(R Z4577 u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5169 u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1470 u30 30),Z5772,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2430,(R (R Z7190 u80 80) u88 88),Z2430,Z2430⟩,Z3680⟩,⟨⟨(R u65 Z427 65),Z5305,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u4 Z1834 4),Z6742,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2732 53),(R (R Z7402 u80 80) u95 95),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3879⟩,⟨⟨(R u15 Z722 15),(R (R Z5456 u91 91) u103 103),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6874 u46 46),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u121 (R Z2945 u113 113) 121),(R (R Z7714 u46 46) u92 92),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩,(R Z4338 u91 91)⟩,⟨⟨(R u94 Z1120 94),Z5580,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨Z2221,(R Z7050 u47 47),Z2221,Z2221⟩,Z3317,Z4642⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5205 u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 (R u94 Z1541 94) 96),Z5816,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u128 Z2483 128),(R (R Z7239 u92 92) u95 95),(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3733⟩,⟨⟨(R Z543 u91 91),(R Z5360 u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u53 Z1879 53),(R Z6767 u88 88),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2762 53),(R (R (R Z7440 u46 46) u80 80) u92 92),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z4162⟩,⟨⟨(R u114 Z897 114),(R (R Z5485 u91 91) u124 124),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u121 Z2117 121),Z6910,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3003 57),Z7810,(R u57 Z3003 57),(R u57 Z3003 57)⟩,Z4416⟩,⟨⟨(R Z1181 u95 95),Z5673,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2243,(R (R Z7071 u80 80) u92 92),Z2243,Z2243⟩,Z3422,(R Z4721 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5091 u91 91) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1313 u30 30),(R Z5718 u103 103),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2321 u47 47),(R (R Z7124 u46 46) u92 92),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3563⟩,⟨⟨Z304,Z5234,Z304,Z304⟩,⟨(R u65 Z1700 65),(R Z6329 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 (R Z2611 u113 113) 114),(R Z7299 u80 80),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,Z3823⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R Z5394 u124 124),(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨Z1959,(R Z6791 u80 80),Z1959,Z1959⟩,⟨(R u117 Z2847 117),(R (R Z7480 u47 47) u80 80),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z4233⟩,⟨⟨(R u4 Z987 4),Z5530,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2169,(R Z6967 u46 46),Z2169,Z2169⟩,(R u121 (R u117 Z3136 117) 121),(R (R Z4541 u103 103) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5141 u103 103),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1365,Z5753,Z1365,Z1365⟩,⟨Z2379,(R Z7173 u80 80),Z2379,Z2379⟩,Z3609⟩,⟨⟨(R u4 Z353 4),Z5276,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1805,(R Z6722 u95 95),Z1805,Z1805⟩,⟨(R u56 Z2671 56),(R Z7368 u95 95),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3861⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),(R Z5424 u91 91),(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨(R Z1998 u47 47),(R (R Z6836 u47 47) u92 92),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2926 57),(R Z7599 u95 95),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4301 u124 124)⟩,⟨⟨(R u117 Z1065 117),Z5558,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2188,(R Z7027 u46 46),Z2188,Z2188⟩,(R (R Z3234 u47 47) u64 64),Z4593⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5176,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u94 Z1478 94),(R Z5787 u124 124),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z7196 u80 80),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3686⟩,⟨⟨Z440,(R Z5313 u91 91),Z440,Z440⟩,⟨(R u68 Z1848 68),Z6746,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2740 117),(R (R Z7414 u80 80) u95 95),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3883⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R Z5463 u91 91) u103 103),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6886 u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u57 Z2950 57),(R Z7770 u95 95),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R (R Z4358 u91 91) u124 124)⟩,⟨⟨Z1134,(R Z5653 u103 103),Z1134,Z1134⟩,⟨Z2226,(R Z7056 u88 88),Z2226,Z2226⟩,Z3351,(R Z4662 u124 124)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z5210 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u15 Z1565 15),Z5830,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2491,(R Z7259 u95 95),Z2491,Z2491⟩,Z3739⟩,⟨⟨(R u4 Z548 4),(R Z5366 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u117 Z1907 117),Z6772,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 (R u114 Z2786 114) 117),(R (R Z7456 u80 80) u95 95),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩,(R Z4177 u124 124)⟩,⟨⟨Z917,(R (R Z5491 u91 91) u124 124),Z917,Z917⟩,⟨(R u121 Z2125 121),Z6915,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3013 57),(R Z7833 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩,Z4474⟩,⟨⟨Z1235,(R Z5684 u124 124),Z1235,Z1235⟩,⟨Z2259,(R Z7076 u80 80),Z2259,Z2259⟩,Z3455,(R Z4725 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5057,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 Z1268 121),Z5691,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2270,Z7087,Z2270,Z2270⟩,Z3498⟩,⟨⟨Z258,(R Z5217 u91 91),Z258,Z258⟩,⟨(R u15 Z1570 15),Z5845,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7275 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3760⟩,⟨⟨(R u4 Z560 4),Z5374,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1931,Z6777,Z1931,Z1931⟩,⟨(R u56 (R u53 Z2808 53) 56),(R Z7462 u80 80),(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩,Z4187⟩,⟨⟨Z942,(R Z5502 u91 91),Z942,Z942⟩,⟨Z2151,(R Z6929 u47 47),Z2151,Z2151⟩,⟨(R u121 Z3039 121),(R (R Z7843 u46 46) u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩,Z4493⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5100 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1338 u92 92),(R Z5731 u103 103),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2330,(R (R Z7142 u47 47) u95 95),Z2330,Z2330⟩,Z3575⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z5260 u103 103),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u114 Z1744 114),(R (R Z6519 u46 46) u92 92),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2645,(R (R Z7304 u47 47) u80 80),Z2645,Z2645⟩,Z3830⟩,⟨⟨Z645,Z5401,Z645,Z645⟩,⟨Z1967,(R Z6809 u95 95),Z1967,Z1967⟩,⟨(R u56 Z2878 56),(R (R Z7508 u46 46) u88 88),(R u56 Z2878 56),(R u56 Z2878 56)⟩,Z4266⟩,⟨⟨(R u68 Z1012 68),(R (R Z5539 u103 103) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2176,(R (R Z6983 u92 92) u95 95),Z2176,Z2176⟩,(R (R Z3179 u46 46) u64 64),(R Z4550 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5154 u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1404,Z5761,Z1404,Z1404⟩,⟨Z2391,Z7181,Z2391,Z2391⟩,Z3641⟩,⟨⟨Z387,Z5284,Z387,Z387⟩,⟨Z1818,Z6734,Z1818,Z1818⟩,⟨(R u53 Z2722 53),(R Z7384 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3868⟩,⟨⟨(R u15 Z708 15),(R Z5444 u91 91),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u56 Z2033 56),Z6858,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u121 Z2933 121),(R (R Z7641 u88 88) u92 92),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4310⟩,⟨⟨Z1088,Z5565,Z1088,Z1088⟩,⟨(R Z2212 u47 47),(R Z7038 u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u128 Z3245 128),(R Z4609 u124 124)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5193 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z5797,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z7206 u95 95),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3712⟩,⟨⟨(R Z491 u78 78),Z5335,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u68 Z1859 68),(R Z6755 u95 95),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2751 117),(R (R Z7429 u80 80) u88 88),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z4126⟩,⟨⟨(R u65 Z843 65),(R Z5472 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2091 57),(R Z6898 u47 47),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2978 121),(R (R Z7784 u47 47) u95 95),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4382⟩,⟨⟨Z1167,(R Z5662 u103 103),Z1167,Z1167⟩,⟨Z2236,Z7062,Z2236,Z2236⟩,Z3359,Z4670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5071,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1280 121),Z5707,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2293 u124 124),(R Z7110 u88 88),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3536⟩,⟨⟨(R Z276 u78 78),(R Z5224 u103 103),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1575 u32 32),Z5868,(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨(R u114 Z2600 114),(R (R Z7287 u46 46) u47 47),(R u114 Z2600 114),(R u114 Z2600 114)⟩,Z3784⟩,⟨⟨(R u4 Z566 4),Z5381,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1948 u46 46),(R (R Z6784 u80 80) u95 95),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2818 53),(R (R Z7470 u46 46) u80 80),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4206⟩,⟨⟨(R Z967 u91 91),(R Z5521 u103 103),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2160,(R (R Z6937 u80 80) u95 95),Z2160,Z2160⟩,(R Z3074 u64 64),Z4510⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5114,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1346,(R Z5737 u103 103),Z1346,Z1346⟩,⟨Z2344,(R Z7159 u46 46),Z2344,Z2344⟩,Z3589⟩,⟨⟨(R u4 Z340 4),(R Z5266 u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1760,(R Z6657 u46 46),Z1760,Z1760⟩,⟨Z2658,(R (R Z7339 u46 46) u88 88),Z2658,Z2658⟩,Z3837⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z5416 u124 124),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1971,(R Z6824 u88 88),Z1971,Z1971⟩,⟨(R u57 Z2914 57),Z7552,(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4274⟩,⟨⟨(R u53 Z1032 53),Z5544,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2181,(R (R Z7005 u46 46) u95 95),Z2181,Z2181⟩,(R (R Z3183 u30 30) u46 46),Z4563⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5162 u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1420 u32 32),Z5767,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2399 u78 78),(R Z7185 u47 47),(R Z2399 u78 78),(R Z2399 u78 78)⟩,Z3674⟩,⟨⟨(R u65 Z421 65),Z5293,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u4 Z1828 4),(R Z6739 u95 95),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),(R Z7393 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3876⟩,⟨⟨(R u15 Z716 15),(R (R Z5451 u91 91) u124 124),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u56 Z2044 56),(R Z6870 u46 46),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2940 121),(R Z7673 u88 88),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R Z4328 u91 91) u103 103)⟩,⟨⟨(R u94 Z1107 94),Z5571,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2217,Z7047,Z2217,Z2217⟩,(R u128 (R u96 Z3300 96) 128),Z4629⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5199,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u94 Z1535 94),Z5809,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7224 u47 47),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3722⟩,⟨⟨Z517,Z5353,Z517,Z517⟩,⟨(R u68 Z1864 68),Z6762,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u56 (R u53 Z2756 53) 56),(R (R (R Z7435 u80 80) u92 92) u95 95),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩,(R Z4146 u103 103)⟩,⟨⟨(R u65 Z854 65),(R Z5479 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2099 57),(R Z6905 u88 88),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3000 57),Z7797,(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R Z4410 u124 124)⟩,⟨⟨(R Z1178 u88 88),(R Z5669 u124 124),(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z2240,Z7066,Z2240,Z2240⟩,Z3385,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5087,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1302,(R (R Z5714 u103 103) u124 124),Z1302,Z1302⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z7115 u47 47) u88 88),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3548⟩,⟨⟨(R u15 Z290 15),Z5228,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u65 Z1689 65),Z6213,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u114 (R Z2608 u113 113) 114),(R (R Z7295 u80 80) u88 88),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,Z3803⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z5388,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨Z1952,(R Z6788 u80 80),Z1952,Z1952⟩,⟨(R u53 Z2822 53),(R (R Z7476 u47 47) u80 80),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4222⟩,⟨⟨(R u4 Z980 4),Z5525,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2164,(R (R Z6943 u47 47) u80 80),Z2164,Z2164⟩,(R u57 (R u53 Z3116 53) 57),(R Z4526 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5135 u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1358,(R (R Z5750 u103 103) u124 124),Z1358,Z1358⟩,⟨Z2375,(R (R Z7167 u46 46) u47 47),Z2375,Z2375⟩,Z3595⟩,⟨⟨(R u4 Z347 4),Z5270,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1787,(R Z6716 u80 80),Z1787,Z1787⟩,⟨(R Z2663 u113 113),(R Z7365 u95 95),(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3858⟩,⟨⟨(R u14 Z657 14),(R Z5421 u91 91),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1975,(R Z6831 u92 92),Z1975,Z1975⟩,⟨(R u57 Z2920 57),(R Z7582 u92 92),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4286⟩,⟨⟨(R u117 Z1056 117),Z5552,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2185,(R Z7019 u47 47),Z2185,Z2185⟩,Z3211,(R Z4578 u124 124)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5170,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1471 u30 30),Z5773,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2433,(R (R Z7191 u80 80) u92 92),Z2433,Z2433⟩,Z3682⟩,⟨⟨(R u65 Z428 65),(R Z5310 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u4 Z1836 4),Z6743,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2735 53),(R (R Z7407 u46 46) u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3880⟩,⟨⟨(R (R u15 Z727 15) u47 47),(R (R Z5457 u91 91) u103 103),(R (R u15 Z727 15) u47 47),(R (R u15 Z727 15) u47 47)⟩,⟨(R Z2078 u103 103),(R (R Z6878 u46 46) u47 47),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2946,(R (R Z7715 u47 47) u92 92),Z2946,Z2946⟩,(R Z4342 u91 91)⟩,⟨⟨(R u94 Z1122 94),(R Z5584 u124 124),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2222,Z7051,Z2222,Z2222⟩,Z3331,Z4646⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5206,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u94 Z1544 94),(R Z5820 u124 124),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2485,(R Z7242 u92 92),Z2485,Z2485⟩,Z3735⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z5361,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u53 Z1885 53),(R Z6768 u92 92),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2763 53),(R (R (R Z7441 u47 47) u80 80) u92 92),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z4164⟩,⟨⟨(R u114 Z899 114),(R Z5486 u91 91),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u121 Z2119 121),Z6911,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3010 57),(R Z7823 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩,Z4418⟩,⟨⟨(R u56 Z1186 56),(R Z5677 u124 124),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2245,(R (R Z7073 u80 80) u95 95),Z2245,Z2245⟩,Z3451,(R Z4722 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5093 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u94 Z1319 94),(R (R Z5722 u103 103) u124 124),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2322,(R (R Z7125 u47 47) u92 92),Z2322,Z2322⟩,Z3564⟩,⟨⟨Z310,(R Z5247 u103 103),Z310,Z310⟩,⟨(R Z1706 u113 113),(R (R Z6333 u46 46) u80 80),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2623,(R Z7300 u80 80),Z2623,Z2623⟩,Z3826⟩,⟨⟨(R u14 Z607 14),Z5395,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1961,(R Z6797 u95 95),Z1961,Z1961⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z7481 u80 80),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,Z4234⟩,⟨⟨(R u4 Z989 4),Z5531,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2171,(R (R Z6973 u88 88) u95 95),Z2171,Z2171⟩,(R u121 (R u117 Z3142 117) 121),(R (R Z4542 u103 103) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5145 u103 103) u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1367,Z5754,Z1367,Z1367⟩,⟨Z2380,Z7175,Z2380,Z2380⟩,Z3610⟩,⟨⟨(R u68 Z361 68),Z5278,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1813 u103 103),Z6725,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u114 Z2695 114),Z7371,(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3862⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R (R Z5428 u91 91) u124 124),(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R Z2001 u47 47),(R Z6850 u95 95),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2927 57),(R (R Z7601 u46 46) u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4302 u124 124)⟩,⟨⟨(R u117 Z1067 117),Z5559,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2189,(R Z7028 u47 47),Z2189,Z2189⟩,(R (R Z3235 u47 47) u64 64),Z4594⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5177,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u94 Z1479 94),Z5788,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z7197 u80 80),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3696⟩,⟨⟨(R u14 Z459 14),(R Z5320 u91 91),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u68 Z1851 68),Z6748,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2741 117),(R (R (R Z7423 u80 80) u88 88) u92 92),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3884⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R Z5465 u91 91),(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R Z2082 u120 120),Z6888,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2952 57),(R Z7776 u95 95),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4362 u91 91)⟩,⟨⟨Z1135,(R Z5654 u103 103),Z1135,Z1135⟩,⟨Z2228,(R Z7057 u92 92),Z2228,Z2228⟩,Z3352,(R Z4663 u124 124)⟩⟩,⟨⟨⟨Z225,(R (R Z5211 u91 91) u103 103),Z225,Z225⟩,⟨Z1566,(R Z5835 u124 124),Z1566,Z1566⟩,⟨(R u128 Z2492 128),(R Z7260 u95 95),(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3741⟩,⟨⟨(R u4 Z551 4),(R (R Z5370 u103 103) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u117 Z1914 117),Z6773,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2787 117),(R (R (R Z7457 u46 46) u80 80) u95 95),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z4178 u124 124)⟩,⟨⟨Z926,(R Z5492 u91 91),Z926,Z926⟩,⟨(R u121 Z2126 121),(R Z6917 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3014 57),(R Z7834 u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩,Z4478⟩,⟨⟨(R u57 Z1239 57),Z5685,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2264,(R Z7077 u80 80),Z2264,Z2264⟩,Z3456,(R Z4726 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z5058 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 Z1270 121),Z5692,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2272,(R Z7098 u95 95),Z2272,Z2272⟩,Z3519⟩,⟨⟨Z264,(R (R Z5219 u91 91) u124 124),Z264,Z264⟩,⟨Z1571,(R Z5850 u124 124),Z1571,Z1571⟩,⟨(R u114 Z2597 114),(R Z7279 u46 46),(R u114 Z2597 114),(R u114 Z2597 114)⟩,Z3761⟩,⟨⟨(R u4 Z561 4),Z5375,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1940,(R Z6780 u80 80),Z1940,Z1940⟩,⟨(R u56 (R u53 Z2809 53) 56),(R (R Z7464 u46 46) u80 80),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩,Z4190⟩,⟨⟨Z956,(R (R Z5506 u91 91) u124 124),Z956,Z956⟩,⟨(R Z2157 u46 46),(R Z6933 u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3050 u91 91) u124 124),(R (R Z7849 u46 46) u47 47),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩,(R Z4501 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5101 u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1342,(R Z5733 u103 103),Z1342,Z1342⟩,⟨Z2334,(R Z7143 u95 95),Z2334,Z2334⟩,Z3581⟩,⟨⟨Z334,(R Z5261 u103 103),Z334,Z334⟩,⟨(R u114 Z1746 114),(R Z6581 u95 95),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2646,(R Z7305 u80 80),Z2646,Z2646⟩,Z3831⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z5402,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1968,(R (R Z6820 u88 88) u95 95),Z1968,Z1968⟩,⟨(R (R u56 Z2880 56) u64 64),(R Z7510 u88 88),(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩,Z4268⟩,⟨⟨Z1023,(R Z5540 u103 103),Z1023,Z1023⟩,⟨Z2177,(R (R Z6989 u47 47) u92 92),Z2177,Z2177⟩,(R (R Z3180 u30 30) u64 64),(R Z4552 u103 103)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5156,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1410,Z5763,Z1410,Z1410⟩,⟨(R Z2396 u78 78),Z7182,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3645⟩,⟨⟨(R u1 Z389 1),Z5285,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u4 Z1822 4),Z6735,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2724 53),(R Z7385 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3873⟩,⟨⟨(R u15 Z710 15),(R Z5445 u91 91),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u56 Z2036 56),(R Z6859 u46 46),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2934 121),(R (R (R Z7656 u46 46) u88 88) u95 95),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4314 u91 91)⟩,⟨⟨(R Z1098 u30 30),Z5567,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2214 u47 47),(R Z7042 u92 92),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R Z3263 u95 95),(R Z4610 u124 124)⟩⟩,⟨⟨⟨Z175,Z5194,Z175,Z175⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5799 u124 124),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z7212 u47 47),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3716⟩,⟨⟨(R Z492 u78 78),(R Z5337 u124 124),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u68 Z1860 68),Z6757,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 (R Z2752 u113 113) 117),(R (R (R Z7430 u46 46) u80 80) u88 88),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩,(R Z4130 u91 91)⟩,⟨⟨(R u65 Z845 65),(R Z5474 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2093 57),Z6901,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 (R u114 Z2980 114) 121),(R (R Z7787 u46 46) u95 95),(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩,Z4394⟩,⟨⟨Z1174,Z5663,Z1174,Z1174⟩,⟨Z2237,Z7063,Z2237,Z2237⟩,Z3373,Z4672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5079,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1282 u91 91),(R Z5708 u103 103),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2294 u124 124),(R Z7112 u88 88),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3540⟩,⟨⟨(R Z279 u78 78),Z5225,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u1 Z1663 1),(R Z5872 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u114 Z2601 114),(R Z7290 u47 47),(R u114 Z2601 114),(R u114 Z2601 114)⟩,Z3787⟩,⟨⟨(R u68 Z574 68),Z5383,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1949 u46 46),(R Z6785 u80 80),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2819 53),(R (R Z7471 u47 47) u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4210 u103 103)⟩,⟨⟨(R Z968 u91 91),Z5522,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z2161 u46 46),(R Z6940 u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R Z3075 u64 64),(R Z4516 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5127 u103 103),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1347,(R (R Z5744 u103 103) u124 124),Z1347,Z1347⟩,⟨Z2345,(R Z7160 u47 47),Z2345,Z2345⟩,Z3591⟩,⟨⟨(R u4 Z341 4),(R Z5267 u103 103),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1765,(R Z6673 u46 46),Z1765,Z1765⟩,⟨Z2659,(R (R Z7344 u92 92) u95 95),Z2659,Z2659⟩,Z3839⟩,⟨⟨(R Z650 u78 78),Z5417,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1972,(R (R Z6825 u46 46) u88 88),Z1972,Z1972⟩,⟨(R u57 Z2916 57),(R Z7553 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z4276⟩,⟨⟨(R u53 Z1038 53),Z5546,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2182,(R (R Z7006 u47 47) u95 95),Z2182,Z2182⟩,(R u128 (R u94 Z3197 94) 128),Z4564⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5164,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1447,Z5769,Z1447,Z1447⟩,⟨(R Z2400 u78 78),Z7186,(R Z2400 u78 78),(R Z2400 u78 78)⟩,Z3675⟩,⟨⟨(R u65 Z422 65),(R Z5295 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u4 Z1831 4),Z6740,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2729 53),(R (R Z7399 u80 80) u88 88),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3877⟩,⟨⟨(R u15 Z717 15),(R Z5452 u91 91),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u56 Z2046 56),(R Z6871 u47 47),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u121 Z2941 121),(R (R Z7699 u92 92) u95 95),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4330 u91 91)⟩,⟨⟨(R u94 Z1110 94),(R Z5578 u124 124),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2219,Z7048,Z2219,Z2219⟩,(R u128 (R u96 Z3306 96) 128),(R Z4637 u124 124)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5200,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 (R u94 Z1537 94) 96),(R Z5814 u124 124),(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,⟨Z2481,(R (R Z7229 u88 88) u95 95),Z2481,Z2481⟩,Z3727⟩,⟨⟨Z523,Z5354,Z523,Z523⟩,⟨Z1871,(R Z6764 u80 80),Z1871,Z1871⟩,⟨(R u56 (R u53 Z2757 53) 56),(R (R Z7438 u80 80) u92 92),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩,Z4150⟩,⟨⟨(R Z859 u113 113),(R Z5480 u91 91),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u121 Z2112 121),(R Z6906 u92 92),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3001 57),Z7803,(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R Z4412 u124 124)⟩,⟨⟨(R (R Z1179 u88 88) u95 95),Z5670,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2241,(R Z7069 u80 80),Z2241,Z2241⟩,Z3390,Z4705⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5088 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1310 u30 30),(R Z5715 u103 103),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z7116 u88 88),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3550⟩,⟨⟨(R u15 Z296 15),(R Z5232 u124 124),(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R u65 Z1692 65),(R Z6224 u47 47),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u114 (R Z2609 u113 113) 114),(R (R Z7296 u80 80) u92 92),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3806⟩,⟨⟨Z599,Z5389,Z599,Z599⟩,⟨Z1954,(R (R Z6789 u46 46) u80 80),Z1954,Z1954⟩,⟨(R u117 Z2843 117),(R Z7477 u80 80),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z4225⟩,⟨⟨(R u4 Z982 4),Z5527,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2166,(R Z6944 u80 80),Z2166,Z2166⟩,(R u57 (R u53 Z3122 53) 57),(R Z4528 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5136,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1363,(R (R Z5751 u103 103) u124 124),Z1363,Z1363⟩,⟨Z2376,(R Z7168 u46 46),Z2376,Z2376⟩,Z3596⟩,⟨⟨(R u4 Z351 4),(R Z5274 u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1790,Z6718,Z1790,Z1790⟩,⟨(R Z2665 u113 113),(R (R Z7366 u46 46) u95 95),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3859⟩,⟨⟨(R u14 Z663 14),(R Z5422 u91 91),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1976,(R Z6833 u92 92),Z1976,Z1976⟩,⟨(R u57 Z2921 57),(R (R Z7584 u46 46) u92 92),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4288⟩,⟨⟨(R u117 Z1062 117),(R Z5556 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2186,(R Z7023 u46 46),Z2186,Z2186⟩,(R (R Z3232 u47 47) u64 64),Z4582⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5171,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1472 u30 30),Z5782,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2439,(R (R Z7193 u80 80) u95 95),Z2439,Z2439⟩,Z3683⟩,⟨⟨(R u65 Z430 65),(R Z5311 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u4 Z1837 4),(R Z6744 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),(R (R Z7408 u47 47) u80 80),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3881⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R (R (R Z5461 u91 91) u103 103) u124 124),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6879 u46 46),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u57 Z2947 57),(R (R Z7724 u47 47) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4344 u91 91)⟩,⟨⟨(R Z1125 u88 88),(R Z5585 u124 124),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2224,(R Z7053 u80 80),Z2224,Z2224⟩,Z3337,Z4653⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5207,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u94 (R Z1551 u78 78) 94),Z5821,(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,⟨(R u128 Z2486 128),(R (R Z7244 u46 46) u92 92),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3737⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z5362,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u117 Z1903 117),(R Z6770 u95 95),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 (R u114 Z2784 114) 117),(R (R Z7442 u80 80) u92 92),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩,Z4169⟩,⟨⟨(R u114 Z908 114),(R Z5487 u91 91),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u121 Z2121 121),(R Z6913 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3011 57),(R Z7824 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4470 u103 103)⟩,⟨⟨(R u56 Z1198 56),Z5678,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2248,(R Z7074 u80 80),Z2248,Z2248⟩,Z3452,(R Z4723 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5094 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u94 Z1320 94),(R Z5723 u103 103),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2323,(R Z7126 u92 92),Z2323,Z2323⟩,Z3566⟩,⟨⟨(R Z328 u79 79),Z5251,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1712,(R Z6469 u88 88),Z1712,Z1712⟩,⟨Z2634,(R Z7301 u80 80),Z2634,Z2634⟩,Z3827⟩,⟨⟨(R u14 Z609 14),Z5396,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1962,Z6798,Z1962,Z1962⟩,⟨(R u56 Z2869 56),(R (R (R Z7483 u46 46) u47 47) u80 80),(R u56 Z2869 56),(R u56 Z2869 56)⟩,(R Z4242 u124 124)⟩,⟨⟨(R u4 Z990 4),(R Z5532 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2173,(R Z6976 u88 88),Z2173,Z2173⟩,(R u121 (R u117 Z3148 117) 121),(R (R Z4544 u103 103) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5148,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1396,(R Z5758 u124 124),Z1396,Z1396⟩,⟨Z2382,(R Z7176 u88 88),Z2382,Z2382⟩,Z3613⟩,⟨⟨(R u68 Z367 68),Z5280,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1814 u103 103),(R Z6727 u46 46),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u114 Z2696 114),(R Z7373 u46 46),(R u114 Z2696 114),(R u114 Z2696 114)⟩,Z3863⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z5429 u91 91),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R Z2002 u47 47),(R (R Z6852 u46 46) u95 95),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z2928 57),(R (R Z7627 u46 46) u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4304 u124 124)⟩,⟨⟨(R u117 Z1069 117),Z5561,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2191,(R (R Z7031 u46 46) u47 47),Z2191,Z2191⟩,(R Z3237 u47 47),Z4595⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5190 u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u94 Z1481 94),(R Z5793 u124 124),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R Z7198 u46 46) u80 80),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3707⟩,⟨⟨Z464,(R (R Z5324 u91 91) u124 124),Z464,Z464⟩,⟨(R u68 Z1853 68),(R Z6749 u80 80),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2744 117),(R (R (R Z7425 u80 80) u88 88) u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3885⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z5466 u91 91),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z2083,(R Z6892 u95 95),Z2083,Z2083⟩,⟨(R u57 Z2953 57),(R (R Z7779 u47 47) u95 95),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4364 u91 91)⟩,⟨⟨Z1137,(R Z5658 u103 103),Z1137,Z1137⟩,⟨Z2232,(R Z7059 u95 95),Z2232,Z2232⟩,Z3353,(R Z4664 u124 124)⟩⟩,⟨⟨⟨Z228,(R Z5212 u91 91),Z228,Z228⟩,⟨(R u15 Z1567 15),(R Z5836 u124 124),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u128 Z2494 128),(R (R Z7261 u46 46) u95 95),(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3756⟩,⟨⟨(R u4 Z554 4),(R Z5371 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u117 Z1917 117),Z6774,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2789 117),(R (R (R Z7458 u47 47) u80 80) u95 95),(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R Z4179 u124 124)⟩,⟨⟨Z932,(R Z5493 u91 91),Z932,Z932⟩,⟨(R u121 Z2128 121),(R Z6923 u95 95),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3015 57),Z7835,(R u57 Z3015 57),(R u57 Z3015 57)⟩,Z4482⟩,⟨⟨(R u57 Z1242 57),Z5686,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2267,(R (R Z7078 u46 46) u80 80),Z2267,Z2267⟩,Z3460,(R Z4727 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22092 ok22092)
