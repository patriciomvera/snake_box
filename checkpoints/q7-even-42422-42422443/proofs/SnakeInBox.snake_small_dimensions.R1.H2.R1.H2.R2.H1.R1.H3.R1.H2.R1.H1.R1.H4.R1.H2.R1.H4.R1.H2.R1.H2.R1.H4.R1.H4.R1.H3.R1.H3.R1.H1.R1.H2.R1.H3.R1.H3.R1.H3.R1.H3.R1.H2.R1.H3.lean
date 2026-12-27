import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s30993 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026915281966759980) (lf 120960775290940) (lf 155653)) (node (lf 7046832169) (lf 8264979113515059462196) (lf 7046832169) (lf 7046832169)) (node (lf 15101206673) (lf 1022424878290599968) (lf 15101206673) (lf 15101206673)) (node (lf 13577312605488510992464) (lf 6493974571253223391252) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11476885643) (lf 1080981567239487574) (lf 11476885643) (lf 11476885643)) (node (lf 132503030833297) (lf 1135039055815114806) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798002144061472918) (lf 124809335324742) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783959) (lf 8191093041535610290198) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214797335) (lf 1135001672419229740) (lf 2214797335) (lf 2214797335)) (node (lf 1126004372998078634) (lf 9298167939321234718810) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1585320401457315920) (lf 6789140486433576091660) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195157) (lf 7674701303260138422298) (lf 3195157) (lf 3195157))) (node (node (lf 6375858191) (lf 1080962874132037678) (lf 6375858191) (lf 6375858191)) (node (lf 8486466154191170060422) (lf 1022405085873045518) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751456828358694338600) (lf 8191048001141289992206) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490135) (lf 8560118002699601379364) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597579) (lf 131950321729582) (lf 999920078051590232) (lf 1597579)) (node (lf 3959808043) (lf 1008905280631341108) (lf 3959808043) (lf 3959808043)) (node (lf 14698569923) (lf 1022435873675477028) (lf 14698569923) (lf 14698569923)) (node (lf 16174948529) (lf 7010555462912068419604) (lf 16174948529) (lf 16174948529))) (node (node (lf 1140973581) (lf 1035953267547095140) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 9371927876426256826426) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 5460875833932270125068) (lf 1794139) (lf 1794139)) (node (lf 2056379) (lf 936831191234347030) (lf 2056379) (lf 2056379))) (node (node (lf 12416458905) (lf 1035922479140749356) (lf 12416458905) (lf 12416458905)) (node (lf 1564735) (lf 9298194964217533874272) (lf 1564735) (lf 1564735)) (node (lf 15101304993) (lf 855760899175579660) (lf 15101304993) (lf 15101304993)) (node (lf 3260709) (lf 8191102054232423186464) (lf 3260709) (lf 3260709))) (node (node (lf 11476983971) (lf 1026922976333217838) (lf 11476983971) (lf 11476983971)) (node (lf 14027399365) (lf 1022408384810631188) (lf 14027399365) (lf 14027399365)) (node (lf 909387) (lf 747675607495917582) (lf 909387) (lf 909387)) (node (lf 3514795) (lf 999890383050080294) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 1080962875541815348) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 1008908577555300406) (lf 97318390292621) (lf 97318390292621)) (node (lf 16443285653) (lf 124809335144496) (lf 16443285653) (lf 16443285653)) (node (lf 2023603) (lf 8191327227616722354196) (lf 2023603) (lf 2023603))) (node (node (lf 14026940557) (lf 1135033558861054054) (lf 14026940557) (lf 14026940557)) (node (lf 9002839869819446395028) (lf 9298239979323086733370) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810651) (lf 666609714691473420) (lf 1810651) (lf 1810651)) (node (lf 17114783935) (lf 990910675344359446) (lf 17114783935) (lf 17114783935))) (node (node (lf 981886983751221386) (lf 8486466138791496826924) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819243169) (lf 9372081021903331885156) (lf 12819243169) (lf 12819243169)) (node (lf 107598678076771388835266596) (lf 5682263785514463297550) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408183) (lf 882793492458733600) (lf 3408183) (lf 3408183))) (node (node (lf 99517413531813) (lf 119854821228590) (lf 99517413531813) (lf 99517413531813)) (node (lf 15906414733) (lf 1022424877619511318) (lf 15906414733) (lf 15906414733)) (node (lf 7584194661) (lf 999877188910546958) (lf 7584194661) (lf 7584194661)) (node (lf 3359091) (lf 999895880608219184) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1253509) (lf 131950321729590) (lf 1253509) (lf 1253509)) (node (lf 91277957943850287122169894) (lf 119854821228598) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122610110881991) (lf 15235514428) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072821) (lf 6125039690877872898070) (lf 2072821) (lf 2072821))) (node (node (lf 1220629) (lf 1144046255204073479) (lf 1220629) (lf 1220629)) (node (lf 11511025036863824265240) (lf 8486529212276024311894) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8523604055) (lf 693631312455745548) (lf 8523604055) (lf 8523604055)) (node (lf 3293443) (lf 738675005310926874) (lf 3293443) (lf 3293443))) (node (node (lf 6375612443) (lf 8855464070661142249516) (lf 6375612443) (lf 6375612443)) (node (lf 1459221259681832964) (lf 1022407284762116108) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 135805324288199) (lf 7674521152677973508110) (lf 135805324288199) (lf 135805324288199)) (node (lf 3547567) (lf 8560226086891635212320) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120685952419553286) (lf 1135033558256893998) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130856783577286) (lf 1022425977399590938) (lf 130856783577286) (lf 130856783577286)) (node (lf 1957999) (lf 5903633724897170210836) (lf 1957999) (lf 1957999)) (node (lf 3506557) (lf 8191210153817619808312) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548899) (lf 94566926450732) (lf 127558113624124) (lf 548899)) (node (lf 12416524455) (lf 9297996781644673400884) (lf 12416524455) (lf 12416524455)) (node (lf 1728595) (lf 124809335013408) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 7674566191972782178324) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9887652990688889487364) (lf 1135024762768031830) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466419) (lf 1144052852273938486) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 1130522267685158992) (lf 66526426882121) (lf 66526426882121)) (node (lf 66527500640313) (lf 8191102048734865047574) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825410069) (lf 8043591158634331406380) (lf 3825410069) (lf 3825410069)) (node (lf 9224227823600260169882) (lf 1080983765390327898) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101321437) (lf 8191093036038052151308) (lf 15101321437) (lf 15101321437)) (node (lf 3326229) (lf 8560145018799807512602) (lf 3326229) (lf 3326229))) (node (node (lf 10551960982613844475918) (lf 102258474139694) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 5973286983) (lf 1022418280012775438) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404841) (lf 6789122473134578204686) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293529) (lf 1044925280483246116) (lf 3293529) (lf 3293529)))) (node (node (node (lf 7158066364012550996100) (lf 138546786975749) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 8855464075059188760628) (lf 12550758563) (lf 12550758563)) (node (lf 14564352149) (lf 1022418281623388198) (lf 14564352149) (lf 14564352149)) (node (lf 958515) (lf 990893083023835156) (lf 958515) (lf 958515))) (node (node (lf 2214731789) (lf 125352379449349) (lf 2214731789) (lf 2214731789)) (node (lf 33538661720085) (lf 1008908579166224442) (lf 33538661720085) (lf 33538661720085)) (node (lf 12765696388194831515674) (lf 6124958620587021942796) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065756220) (lf 1044917583901851670) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1269787) (lf 1144008871808253996) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 9372026976508780085344) (lf 4228341807) (lf 4228341807)) (node (lf 15101206689) (lf 999876089398919180) (lf 15101206689) (lf 15101206689)) (node (lf 3227943) (lf 7010555469509138186272) (lf 3227943) (lf 3227943))) (node (node (lf 1351717) (lf 1144016568389681198) (lf 1351717) (lf 1351717)) (node (lf 15638077641) (lf 1022424877485293588) (lf 15638077641) (lf 15638077641)) (node (lf 614443) (lf 7010555459613533536270) (lf 614443) (lf 614443)) (node (lf 3457381) (lf 999920074696146982) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1368199) (lf 98965107179572) (lf 1368199) (lf 1368199)) (node (lf 130304007577741) (lf 102262634922038) (lf 130304007577741) (lf 130304007577741)) (node (lf 1098997070428668052) (lf 1022424879901212728) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1859795) (lf 6125012669280108625942) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 1144040757645852679) (lf 1204243) (lf 1204243)) (node (lf 34638441930775) (lf 9372080998813587701818) (lf 34638441930775) (lf 34638441930775)) (node (lf 16980386013) (lf 8191020978444014092300) (lf 16980386013) (lf 16980386013)) (node (lf 140204310388927) (lf 8560289131788860375062) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1812111373) (lf 9371909854331165917228) (lf 1812111373) (lf 1812111373)) (node (lf 1515697) (lf 1135033558257041510) (lf 1515697) (lf 1515697)) (node (lf 9003074085041039229124) (lf 7010429358823966933006) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178809) (lf 999887084515196960) (lf 3178809) (lf 3178809))) (node (node (lf 8412526037914533249156) (lf 1035951066443415598) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 129756332327052) (lf 138003474464790) (lf 129756332327052) (lf 129756332327052)) (node (lf 7315693613) (lf 990896381156114446) (lf 7315693613) (lf 7315693613)) (node (lf 3375481) (lf 8560145030894435418160) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1384593) (lf 139647037456438) (lf 1384593) (lf 1384593)) (node (lf 62125695688749) (lf 123153356161078) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441649815) (lf 127558583386172) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007221) (lf 7010483406417541988374) (lf 2007221) (lf 2007221))) (node (node (lf 810731505810817156) (lf 139646903238776) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622745) (lf 1035945570093285462) (lf 12416622745) (lf 12416622745)) (node (lf 15101321431) (lf 8191048000041778364428) (lf 15101321431) (lf 15101321431)) (node (lf 3383707) (lf 8560036932408750424090) (lf 3383707) (lf 3383707))) (node (node (lf 4228128783) (lf 8855473077860397006892) (lf 4228128783) (lf 4228128783)) (node (lf 1646789) (lf 124803965485068) (lf 1646789) (lf 1646789)) (node (lf 9076870068535266394310) (lf 8559964868217642598414) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342661) (lf 1044956070567280672) (lf 3342661) (lf 3342661))) (node (node (lf 1035920284480454790) (lf 1144046255204073518) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130856783495310) (lf 1130522264061280282) (lf 130856783495310) (lf 130856783495310)) (node (lf 8523735143) (lf 990874391325884436) (lf 8523735143) (lf 8523735143)) (node (lf 3408255) (lf 882809985133166652) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335429) (lf 8925921326) (lf 8560226106682844512324) (lf 1335429)) (node (lf 15637749925) (lf 963869284357554228) (lf 15637749925) (lf 15637749925)) (node (lf 6107586579) (lf 1044959918857977888) (lf 6107586579) (lf 6107586579)) (node (lf 16175177961) (lf 8560009907512451268628) (lf 16175177961) (lf 16175177961))) (node (node (lf 11611021453) (lf 1026943869403299936) (lf 11611021453) (lf 11611021453)) (node (lf 3691405347) (lf 8855401027962940342330) (lf 3691405347) (lf 3691405347)) (node (lf 12691792317210438467608) (lf 1044959922079203408) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 113643491687329514818043960) (lf 8191147084731138834454) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5973155865) (lf 810742498980167724) (lf 5973155865) (lf 5973155865)) (node (lf 4094124077) (lf 9372081016405773746266) (lf 4094124077) (lf 4094124077)) (node (lf 123710025179297) (lf 7010555458514021908492) (lf 123710025179297) (lf 123710025179297)) (node (lf 3490077) (lf 6789140497428692369440) (lf 3490077) (lf 3490077))) (node (node (lf 794657) (lf 125351036895278) (lf 794657) (lf 794657)) (node (lf 7047028805) (lf 1022431474152505358) (lf 7047028805) (lf 7047028805)) (node (lf 1080992019110461608) (lf 7305631307199385174030) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3440987) (lf 8191147093527231856678) (lf 3440987) (lf 3440987)))) (node (node (node (lf 565253) (lf 139646903238702) (lf 565253) (lf 565253)) (node (lf 33538393350181) (lf 1035926878395613236) (lf 33538393350181) (lf 33538393350181)) (node (lf 16443482329) (lf 124809335062566) (lf 16443482329) (lf 16443482329)) (node (lf 111830139851395718072385586) (lf 972858889278554132) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436088337) (lf 1135032459483644004) (lf 5436088337) (lf 5436088337)) (node (lf 101716973740181) (lf 8855464078357723643962) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610245066907) (lf 990869992742436876) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089087) (lf 8191210135125922136086) (lf 2089087) (lf 2089087))) (node (node (lf 6107389979) (lf 8486340038001930223660) (lf 6107389979) (lf 6107389979)) (node (lf 69823216672815) (lf 8855473108646722584676) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876195) (lf 7969876222341210996748) (lf 1876195) (lf 1876195)) (node (lf 3522861) (lf 8191147090228696973344) (lf 3522861) (lf 3522861))) (node (node (lf 88253503491431971867082756) (lf 1080981565829988398) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14832771269) (lf 1130525562193559572) (lf 14832771269) (lf 14832771269)) (node (lf 1941675) (lf 8560081961807954444302) (lf 1941675) (lf 1941675)) (node (lf 3539303) (lf 990893084902883376) (lf 3539303) (lf 3539303)))) (node (node (node (lf 335897) (lf 117653515976709) (lf 335897) (lf 335897)) (node (lf 8707655931444491223180) (lf 1008923970718318646) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232775721031) (lf 1044959920468590648) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007157) (lf 7010456384819777716246) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 131949449314311) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 9298140915524447191126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 69825498701915) (lf 6124994649384040972300) (lf 69825498701915) (lf 69825498701915)) (node (lf 2089201) (lf 720660606801412122) (lf 2089201) (lf 2089201))) (node (node (lf 4093911061) (lf 9371927868729675431980) (lf 4093911061) (lf 4093911061)) (node (lf 1597507) (lf 1144046255204139120) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 5903633721598635327502) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359035) (lf 8191237162221244547104) (lf 3359035) (lf 3359035))) (node (node (lf 30239321546787) (lf 1144037459110920238) (lf 30239321546787) (lf 30239321546787)) (node (lf 16040730823) (lf 1022405086678351898) (lf 16040730823) (lf 16040730823)) (node (lf 1974509) (lf 990906276760911886) (lf 1974509) (lf 1974509)) (node (lf 3473785) (lf 8191291214212866113584) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1646761) (lf 1135009369605242938) (lf 1646761) (lf 1646761)) (node (lf 62125695672337) (lf 1080989262411497526) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804653068487) (lf 1044959920871243838) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147479) (lf 7969714098252183502870) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546404981246148614) (lf 94561624244268) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124558541550665770) (lf 9372026971011221946454) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17114587355) (lf 6789122472035066576908) (lf 17114587355) (lf 17114587355)) (node (lf 3260681) (lf 828746997858500634) (lf 3260681) (lf 3260681))) (node (node (lf 4228079639) (lf 9372026947921477763116) (lf 4228079639) (lf 4228079639)) (node (lf 12027736542807803314182) (lf 1022431474018287628) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 6789095451536813932558) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 7010555471708161441828) (lf 3342663) (lf 3342663))) (node (node (lf 2751782949) (lf 837768490630168628) (lf 2751782949) (lf 2751782949)) (node (lf 1513262256791027728) (lf 1044959918455324698) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 17114734831) (lf 693635710502256660) (lf 17114734831) (lf 17114734831)) (node (lf 3539327) (lf 999903577189630012) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1335431) (lf 123154362794030) (lf 8191327260602071187536) (lf 1335431)) (node (lf 8560118009301034123428) (lf 8855419039062914973748) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1728659) (lf 124805576097828) (lf 1728659) (lf 1728659)) (node (lf 132507057660081) (lf 990882087907393556) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3154239499) (lf 123153356161031) (lf 3154239499) (lf 3154239499)) (node (lf 12148170899) (lf 8486484160886587736122) (lf 12148170899) (lf 12148170899)) (node (lf 15101272279) (lf 124809469722718) (lf 15101272279) (lf 15101272279)) (node (lf 1007675) (lf 7969822184643240591382) (lf 1007675) (lf 1007675))) (node (node (lf 14563877015) (lf 963864884029079596) (lf 14563877015) (lf 14563877015)) (node (lf 68723570810925) (lf 9298185957018279116896) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101305049) (lf 8560081960708442816524) (lf 15101305049) (lf 15101305049)) (node (lf 3522847) (lf 6789149504627947126816) (lf 3522847) (lf 3522847))) (node (node (lf 2617548835) (lf 139646432886830) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 1044959917650018318) (lf 13490512069) (lf 13490512069)) (node (lf 1080992018976014504) (lf 8191075022739054264334) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3375457) (lf 990893084231794726) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1613957) (lf 963869285229969460) (lf 1613957) (lf 1613957)) (node (lf 33538124849165) (lf 9372026952319524274228) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443449493) (lf 1022424879364341808) (lf 16443449493) (lf 16443449493)) (node (lf 2007219) (lf 990896381558767636) (lf 2007219) (lf 2007219))) (node (node (lf 11879456911) (lf 1144039658738401380) (lf 11879456911) (lf 11879456911)) (node (lf 134702322458773) (lf 1035930176930496570) (lf 134702322458773) (lf 134702322458773)) (node (lf 1126020867820241050) (lf 6051198665889813790732) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 14093884496544365527102) (lf 8191246163922941165590) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 119857170497674) (lf 9371783753541599313964) (lf 119857170497674) (lf 119857170497674)) (node (lf 17047216314) (lf 9298240002412830916708) (lf 17047216314) (lf 17047216314)) (node (lf 1876069) (lf 8191327223218675843084) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 7969822190140798730272) (lf 3211569) (lf 3211569))) (node (node (lf 95119098552483) (lf 1008926169741606958) (lf 95119098552483) (lf 95119098552483)) (node (lf 14832771213) (lf 1130491477466808342) (lf 14832771213) (lf 14832771213)) (node (lf 1859755) (lf 8191183109130111352846) (lf 1859755) (lf 1859755)) (node (lf 3408241) (lf 891809487940714544) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1253511) (lf 125351036895237) (lf 1253511) (lf 1253511)) (node (lf 34637904994343) (lf 1135024762163740726) (lf 34637904994343) (lf 34637904994343)) (node (lf 103367511432038939215151126) (lf 124808529051708) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566565) (lf 7969687076654419230742) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161207443) (lf 1135039055815114759) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813337) (lf 8855446079352376918102) (lf 31339772813337) (lf 31339772813337)) (node (lf 8523620447) (lf 990874390789013516) (lf 8523620447) (lf 8523620447)) (node (lf 1974497) (lf 7674566195271317061658) (lf 1974497) (lf 1974497))) (node (node (lf 1279055281669750796) (lf 1008900882584829996) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 1017928977795809475) (lf 1022398488668962828) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 108203214782563847118798886) (lf 675618013457858574) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506491) (lf 8560181050895361425440) (lf 3506491) (lf 3506491))) (node (node (lf 56628540203047) (lf 1135032458745249838) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040730767) (lf 124804905009178) (lf 16040730767) (lf 16040730767)) (node (lf 15906676909) (lf 999920073085534222) (lf 15906676909) (lf 15906676909)) (node (lf 3391869) (lf 120958627577912) (lf 3391869) (lf 3391869)))) (node (node (node (lf 10403029131) (lf 1026938371845161046) (lf 10403029131) (lf 10403029131)) (node (lf 11879686313) (lf 1080990361923141686) (lf 11879686313) (lf 11879686313)) (node (lf 9076798002144061571270) (lf 124809335308356) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800631) (lf 6789140491931134230550) (lf 8523800631) (lf 8523800631))) (node (node (lf 117657945956486) (lf 1008900880973807660) (lf 117657945956486) (lf 117657945956486)) (node (lf 94905178124557991190806554) (lf 8412724223781565628506) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690018385) (lf 7969714092754625363980) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244301) (lf 120956614311962) (lf 3244301) (lf 3244301))) (node (node (lf 6375858203) (lf 98959670804526) (lf 6375858203) (lf 6375858203)) (node (lf 14430036163) (lf 1044959917515800588) (lf 14430036163) (lf 14430036163)) (node (lf 66528037642343) (lf 7305604285601620901902) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260753) (lf 828752495416639524) (lf 3260753) (lf 3260753))) (node (node (lf 3288670245) (lf 98964100005940) (lf 3288670245) (lf 3288670245)) (node (lf 1843409) (lf 1022418281220735008) (lf 1843409) (lf 1843409)) (node (lf 2089199) (lf 8191048004439824875540) (lf 2089199) (lf 2089199)) (node (lf 94566925910060) (lf 1044943972181000252) (lf 94566925910060) (lf 94566925910060)))))) (node (node (node (node (node (lf 548869) (lf 1026915279751708679) (lf 999917870841004092) (lf 548869)) (node (lf 7046897705) (lf 8486340042399976734772) (lf 7046897705) (lf 7046897705)) (node (lf 16174948553) (lf 1022425977802244128) (lf 16174948553) (lf 16174948553)) (node (lf 13577312605488510992432) (lf 6789122476433113088020) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 765696608578928779) (lf 1080981565829988359) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 16174686377) (lf 1144046255204073526) (lf 16174686377) (lf 16174686377)) (node (lf 9076798001593970114710) (lf 1022439174492110918) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 747680005542428694) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410071) (lf 1144008871808188460) (lf 3825410071) (lf 3825410071)) (node (lf 1126004372998078618) (lf 9371954915616207143002) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1585320401457315872) (lf 738667308729532428) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227925) (lf 7969849208440028119066) (lf 3227925) (lf 3227925))) (node (node (lf 10551960966120767406094) (lf 98964099989550) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1646665) (lf 1130491476929937422) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487591464) (lf 8559982882616152113166) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3211609) (lf 855774093315112996) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1335443) (lf 131950455947310) (lf 1044956074325377112) (lf 1335443)) (node (lf 11611234467) (lf 9298167918430513791028) (lf 11611234467) (lf 11611234467)) (node (lf 14698569875) (lf 1022439172210409508) (lf 14698569875) (lf 14698569875)) (node (lf 8892402629997261095088) (lf 990888684977258516) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214731791) (lf 1035953267681312868) (lf 2214731791) (lf 2214731791)) (node (lf 33538930286629) (lf 8412724206189379584058) (lf 33538930286629) (lf 33538930286629)) (node (lf 12765696389844703002698) (lf 5534662810227242549260) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2072701) (lf 972859988790181910) (lf 2072701) (lf 2072701))) (node (node (lf 14563942553) (lf 1080958476085542956) (lf 14563942553) (lf 14563942553)) (node (lf 34638576148527) (lf 9371981940512506298464) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101272273) (lf 936825693676208140) (lf 15101272273) (lf 15101272273)) (node (lf 3326245) (lf 8560036935707285307424) (lf 3326245) (lf 3326245))) (node (node (lf 12013854883) (lf 1080966172666970158) (lf 12013854883) (lf 12013854883)) (node (lf 14564270277) (lf 1022418280415428628) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 990883187016384526) (lf 909355) (lf 909355)) (node (lf 3375461) (lf 1044926379994873894) (lf 3375461) (lf 3375461)))) (node (node (node (lf 581639) (lf 98964099989509) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 1026922976333217846) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098999269854691524) (lf 1022439173015715888) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2056419) (lf 999920073488187412) (lf 2056419) (lf 2056419))) (node (node (lf 11879587985) (lf 1135033558995271782) (lf 11879587985) (lf 11879587985)) (node (lf 1098977826827436180) (lf 9372026955618059157562) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16980353243) (lf 7010429357724455305228) (lf 16980353243) (lf 16980353243)) (node (lf 17114718431) (lf 8191327228716233981974) (lf 17114718431) (lf 17114718431))) (node (node (lf 2214813717) (lf 8855401020266358947884) (lf 2214813717) (lf 2214813717)) (node (lf 1564849) (lf 1080990362460094566) (lf 1564849) (lf 1564849)) (node (lf 130307766132901) (lf 5903624714399380570126) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424567) (lf 936836688792485920) (lf 3424567) (lf 3424567))) (node (node (lf 125906229502117) (lf 1135026961187029038) (lf 125906229502117) (lf 125906229502117)) (node (lf 15906611341) (lf 1022425977131155478) (lf 15906611341) (lf 15906611341)) (node (lf 8389533805) (lf 1044913185855340558) (lf 8389533805) (lf 8389533805)) (node (lf 3424627) (lf 1044931877553012784) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1384581) (lf 8926462006) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122169870) (lf 1026943867054456886) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804653084887) (lf 16846127164) (lf 135804653084887) (lf 135804653084887)) (node (lf 16980549813) (lf 6493974572352735019030) (lf 16980549813) (lf 16980549813))) (node (node (lf 10182836929063844724740) (lf 138546787581957) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11511308765289750265880) (lf 8855464093750886432854) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123710025195735) (lf 7010456379322219577356) (lf 123710025195735) (lf 123710025195735)) (node (lf 3416479) (lf 747682204565684250) (lf 3416479) (lf 3416479))) (node (node (lf 2214780943) (lf 1026915281094344748) (lf 2214780943) (lf 2214780943)) (node (lf 1614019) (lf 1022408384273760268) (lf 1614019) (lf 1614019)) (node (lf 135805324288167) (lf 7969669057857863204878) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178821) (lf 990910676015448096) (lf 3178821) (lf 3178821))) (node (node (lf 127004935774371) (lf 1144040757645852718) (lf 127004935774371) (lf 127004935774371)) (node (lf 122059750949006) (lf 1022431474957811738) (lf 122059750949006) (lf 122059750949006)) (node (lf 7584211047) (lf 6789077440436839301140) (lf 7584211047) (lf 7584211047)) (node (lf 3539325) (lf 7969930289725995352120) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135001673023848492) (lf 8191327250706466537534) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 9371783757939645825076) (lf 15637749927) (lf 15637749927)) (node (lf 6107619411) (lf 138003474546720) (lf 6107619411) (lf 6107619411)) (node (lf 16175194321) (lf 7969714097152671875092) (lf 16175194321) (lf 16175194321))) (node (node (lf 95117487743115) (lf 1135024762902249558) (lf 95117487743115) (lf 95117487743115)) (node (lf 3691421747) (lf 8043744288718243676218) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882073) (lf 138003474939984) (lf 66526426882073) (lf 66526426882073)) (node (lf 13872496543863466164312) (lf 792716001816215574) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972893717) (lf 8264952087519248678956) (lf 5972893717) (lf 5972893717)) (node (lf 33539064504365) (lf 9298239996915272777818) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025212065) (lf 7010510422517748121612) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162391) (lf 8191327230915257237530) (lf 3162391) (lf 3162391))) (node (node (lf 10551960982613441822734) (lf 117653515976750) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 7047028807) (lf 124804099702798) (lf 7047028807) (lf 7047028807)) (node (lf 132506789388489) (lf 720654009731645454) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342681) (lf 6789194543922755797030) (lf 3342681) (lf 3342681)))) (node (node (node (lf 106501) (lf 138547391594542) (lf 106501) (lf 106501)) (node (lf 12550758539) (lf 1026919679140855860) (lf 12550758539) (lf 12550758539)) (node (lf 14832787605) (lf 124805710315558) (lf 14832787605) (lf 14832787605)) (node (lf 974931) (lf 8560117993903508357140) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 125353252028516) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025198314593337380) (lf 9298167921729048674362) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 104576584825607806998102042) (lf 6493893502061884063756) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1711436586065690684) (lf 7674701301061115166742) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 483355) (lf 7896044227642150830124) (lf 483355) (lf 483355)) (node (lf 69823216705583) (lf 1135030259722158176) (lf 69823216705583) (lf 69823216705583)) (node (lf 8302034753247350751392) (lf 1044912086343712780) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326247) (lf 7674638256163890004000) (lf 3326247) (lf 3326247))) (node (node (lf 29139809902627) (lf 1008923970718318638) (lf 29139809902627) (lf 29139809902627)) (node (lf 15638143177) (lf 1130511268542185492) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 7674638246268285353998) (lf 1958125) (lf 1958125)) (node (lf 3359079) (lf 1044956070969933862) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1630343) (lf 1135006071070359604) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 1135009369000722486) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269451923604) (lf 1022435875017654328) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1859763) (lf 6493947550754970746902) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 1144040758250029158) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 8265123247394833252438) (lf 31339772698647) (lf 31339772698647)) (node (lf 2072797) (lf 8559955859918876213260) (lf 2072797) (lf 2072797)) (node (lf 140204310257855) (lf 6125039693076896153626) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 4093861909) (lf 8412697176895033917484) (lf 4093861909) (lf 4093861909)) (node (lf 1515681) (lf 1144040757646000230) (lf 1515681) (lf 1515681)) (node (lf 9003074085041039229092) (lf 990873291411587086) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227961) (lf 1044923081459990560) (lf 3227961) (lf 3227961))) (node (node (lf 8412526040113556504708) (lf 1080987063388209198) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129757137731724) (lf 1022439171270885398) (lf 129757137731724) (lf 129757137731724)) (node (lf 8389500973) (lf 8191210130727875624974) (lf 8389500973) (lf 8389500973)) (node (lf 3408249) (lf 7969876242132420296752) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1646737) (lf 1026922978548154426) (lf 1646737) (lf 1646737)) (node (lf 62125695688745) (lf 1135030259721961526) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804250415255) (lf 124809335259198) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 7231844335302459260950) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 139646433427463) (lf 1237015) (lf 1237015)) (node (lf 101716906541208) (lf 9298194958719975735382) (lf 101716906541208) (lf 101716906541208)) (node (lf 17114603743) (lf 8559982881516640485388) (lf 17114603743) (lf 17114603743)) (node (lf 3178761) (lf 792718200839471130) (lf 3178761) (lf 3178761))) (node (node (lf 6375612431) (lf 9371981911925203976236) (lf 6375612431) (lf 6375612431)) (node (lf 1876165) (lf 137998105018380) (lf 1876165) (lf 1876165)) (node (lf 9076870068535266394278) (lf 5903651735997144842254) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162439) (lf 8560289137286418513952) (lf 3162439) (lf 3162439))) (node (node (lf 126455112851590) (lf 138546787581998) (lf 126455112851590) (lf 126455112851590)) (node (lf 1712209) (lf 124809334964250) (lf 1712209) (lf 1712209)) (node (lf 7449927727) (lf 8191029990041315360788) (lf 7449927727) (lf 7449927727)) (node (lf 3441023) (lf 936853181466918972) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597573) (lf 102263507337262) (lf 8560262135479863541828) (lf 1597573)) (node (lf 12416589993) (lf 9298122882434240004148) (lf 12416589993) (lf 12416589993)) (node (lf 1761491) (lf 1022408385884373028) (lf 1761491) (lf 1761491)) (node (lf 132507057856721) (lf 738671706776043540) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 774698310208405636) (lf 1035951068658057312) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3691405331) (lf 963872582892437562) (lf 3691405331) (lf 3691405331)) (node (lf 12691900403601495359512) (lf 1022439175700070488) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1024123) (lf 828744798835245078) (lf 1024123) (lf 1024123))) (node (node (lf 10268893333) (lf 9297969755648862617644) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860077) (lf 8486529217773582450784) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101321425) (lf 7674638245168773726220) (lf 15101321425) (lf 15101321425)) (node (lf 3359007) (lf 738678303845810208) (lf 3359007) (lf 3359007))) (node (node (lf 15100813457) (lf 131948911968302) (lf 15100813457) (lf 15100813457)) (node (lf 5973352521) (lf 1022435872199081998) (lf 5973352521) (lf 5973352521)) (node (lf 8855486620552901755048) (lf 7674566188674247294990) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490139) (lf 8560081975002093977638) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1155205) (lf 139647037456430) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 9371981916323250487348) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832836757) (lf 1044959919260631078) (lf 14832836757) (lf 14832836757)) (node (lf 2023669) (lf 120956211658772) (lf 2023669) (lf 2023669))) (node (node (lf 5436219409) (lf 1144039658134208517) (lf 5436219409) (lf 5436219409)) (node (lf 99517816152213) (lf 1026922977675739194) (lf 99517816152213) (lf 99517816152213)) (node (lf 1126021967399051474) (lf 8190993956846249820172) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 14093884496544902529118) (lf 7674728322658879438870) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 120409073868947) (lf 8855274919476792344620) (lf 120409073868947) (lf 120409073868947)) (node (lf 8523341879) (lf 9298194966416557129828) (lf 8523341879) (lf 8523341879)) (node (lf 1892579) (lf 8560172032700990390284) (lf 1892579) (lf 1892579)) (node (lf 3440943) (lf 8560081971703559094304) (lf 3440943) (lf 3440943))) (node (node (lf 88255274378863047984037892) (lf 117655797940270) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15906513093) (lf 1044959918052671508) (lf 15906513093) (lf 15906513093)) (node (lf 1958115) (lf 828740400788733966) (lf 1958115) (lf 1958115)) (node (lf 3309929) (lf 8560118009296671146032) (lf 3309929) (lf 3309929)))) (node (node (node (lf 598057) (lf 117656670355510) (lf 598057) (lf 598057)) (node (lf 1062946280693907596) (lf 1026938369496236086) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232775720983) (lf 124807320944700) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389599349) (lf 7231817313704694988822) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161191059) (lf 131950456012912) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 9371927891819419615318) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510338139) (lf 6789077436038792790028) (lf 6510338139) (lf 6510338139)) (node (lf 2089185) (lf 7010483408616565243930) (lf 2089185) (lf 2089185))) (node (node (lf 4093911053) (lf 8412724198492798189612) (lf 4093911053) (lf 4093911053)) (node (lf 4765294659) (lf 9372081028500401651824) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 6124994650483552600078) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 8560172043696106668064) (lf 3391803) (lf 3391803))) (node (node (lf 30239724216359) (lf 1035953265466703918) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027382927) (lf 1130491477735243802) (lf 14027382927) (lf 14027382927)) (node (lf 16175177901) (lf 8191291195521168441358) (lf 16175177901) (lf 16175177901)) (node (lf 3187075) (lf 990910677089189936) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7379454317793767374980) (lf 1144016568860000314) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11215841098488869093392) (lf 125352379449398) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609976533143) (lf 1022425980218163268) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147447) (lf 990879889018322966) (lf 8121147447) (lf 8121147447))) (node (node (lf 118207768879251) (lf 837764092583591980) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124558541550665754) (lf 1135024762164019286) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17114587351) (lf 720652910220017676) (lf 17114587351) (lf 17114587351)) (node (lf 3293449) (lf 855768595756974106) (lf 3293449) (lf 3293449))) (node (node (lf 6375563287) (lf 1135001672419835948) (lf 6375563287) (lf 6375563287)) (node (lf 98531217821732469624815622) (lf 1022435872064864268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243941) (lf 693632411967373326) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178833) (lf 990888686051000356) (lf 3178833) (lf 3178833))) (node (node (lf 3288670247) (lf 963869282075590708) (lf 3288670247) (lf 3288670247)) (node (lf 1513271052884049936) (lf 1022407286104293408) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 1974511) (lf 7010456383720266088468) (lf 1974511) (lf 1974511)) (node (lf 9060139013) (lf 1044939574134423612) (lf 9060139013) (lf 9060139013))))) (node (node (node (node (lf 1597575) (lf 125353251864622) (lf 8560262142076933308496) (lf 1597575)) (node (lf 1400875) (lf 981883682867068980) (lf 1400875) (lf 1400875)) (node (lf 14698602707) (lf 1022421580024102948) (lf 14698602707) (lf 14698602707)) (node (lf 16175145169) (lf 8560027921910960783380) (lf 16175145169) (lf 16175145169))) (node (node (lf 9961448974183116652550) (lf 123154362990688) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12550824099) (lf 8855419042361449857082) (lf 12550824099) (lf 12550824099)) (node (lf 14564384969) (lf 138003609256030) (lf 14564384969) (lf 14564384969)) (node (lf 2072827) (lf 990893083158052886) (lf 2072827) (lf 2072827))) (node (node (lf 10805780629) (lf 981879282806997036) (lf 10805780629) (lf 10805780629)) (node (lf 8389107765) (lf 9371972933313251541088) (lf 8389107765) (lf 8389107765)) (node (lf 123709890961569) (lf 828739301277106188) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178789) (lf 747685503100567584) (lf 3178789) (lf 3178789))) (node (node (lf 11208532131) (lf 963872580610506798) (lf 11208532131) (lf 11208532131)) (node (lf 14027399367) (lf 1022401787740766228) (lf 14027399367) (lf 14027399367)) (node (lf 909421) (lf 8560009904213916385294) (lf 909421) (lf 909421)) (node (lf 3408225) (lf 8560118003799113007142) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1105927) (lf 981883683739484212) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 1135006070466347060) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16443482309) (lf 1022425978875985968) (lf 16443482309) (lf 16443482309)) (node (lf 2056439) (lf 8191210134026410508308) (lf 2056439) (lf 2056439))) (node (node (lf 14026940559) (lf 1080990363332509798) (lf 14026940559) (lf 14026940559)) (node (lf 828761849185206420) (lf 9298194943326812946490) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1126021967331868826) (lf 6124985642184786214924) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 115457101795695841518534718) (lf 7969930271034297679894) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 119859250946194) (lf 8043744281021662281772) (lf 119859250946194) (lf 119859250946194)) (node (lf 12819308721) (lf 9372026978707803340900) (lf 12819308721) (lf 12819308721)) (node (lf 57731139018789) (lf 999920072951316492) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244337) (lf 990893083829141536) (lf 3244337) (lf 3244337))) (node (node (lf 99517413499043) (lf 1026940568519524398) (lf 99517413499043) (lf 99517413499043)) (node (lf 15906513037) (lf 1022408384944848918) (lf 15906513037) (lf 15906513037)) (node (lf 2056363) (lf 855761998687207438) (lf 2056363) (lf 2056363)) (node (lf 3441009) (lf 936845484885508144) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1384583) (lf 125353251864630) (lf 1384583) (lf 1384583)) (node (lf 26941189316623) (lf 1008926169741606966) (lf 26941189316623) (lf 26941189316623)) (node (lf 103367511432038939215052822) (lf 138002668585020) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389566517) (lf 990876590483390486) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013756563) (lf 1135039056553410672) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136309) (lf 1008923972329013334) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825364451415) (lf 8191029985643268849676) (lf 69825364451415) (lf 69825364451415)) (node (lf 139654890127584) (lf 7969714100451206758426) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 2214813719) (lf 9298167914032467279916) (lf 2214813719) (lf 2214813719)) (node (lf 1613893) (lf 1022399588180606988) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 7010438366023221690382) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522875) (lf 7969930276531855818784) (lf 3522875) (lf 3522875))) (node (node (lf 88858040197222780681601030) (lf 1144039658134208558) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966907023) (lf 137999044542490) (lf 14966907023) (lf 14966907023)) (node (lf 2072813) (lf 1044956069359321102) (lf 2072813) (lf 2072813)) (node (lf 3416479) (lf 999900278654730296) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11476770955) (lf 1035945570965700694) (lf 11476770955) (lf 11476770955)) (node (lf 132503030833321) (lf 126451891093558) (lf 132503030833321) (lf 132503030833321)) (node (lf 8191327264458147414166) (lf 1022439174357893188) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 738672806287671318) (lf 7986798647) (lf 7986798647))) (node (node (lf 117657878806662) (lf 1026915279751725100) (lf 117657878806662) (lf 117657878806662)) (node (lf 105015911276699) (lf 8486511200076538052698) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690018337) (lf 990879888347234316) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162383) (lf 999883785980313626) (lf 3162383) (lf 3162383))) (node (node (lf 4228046863) (lf 837768490630152238) (lf 4228046863) (lf 4228046863)) (node (lf 15503777987) (lf 1022398488803180558) (lf 15503777987) (lf 15503777987)) (node (lf 66527500755017) (lf 7674539167076483022862) (lf 66527500755017) (lf 66527500755017)) (node (lf 3293521) (lf 7010591500505180471332) (lf 3293521) (lf 3293521))) (node (node (lf 3825541157) (lf 1144013269854765108) (lf 3825541157) (lf 3825541157)) (node (lf 1974481) (lf 124805307662368) (lf 1974481) (lf 1974481)) (node (lf 1974385) (lf 8559982885914686996500) (lf 1974385) (lf 1974385)) (node (lf 837764097616855084) (lf 972891874627551292) (lf 837764097616855084) (lf 837764097616855084)))))) (node (node (node (node (node (lf 548875) (lf 1080958477495304236) (lf 1044953867785797692) (lf 548875)) (node (lf 11342766245) (lf 8855274923874838855732) (lf 11342766245) (lf 11342766245)) (node (lf 16175079633) (lf 1022431475360464928) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488510795824) (lf 720657308266528788) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1155085) (lf 117656670634070) (lf 1155085) (lf 1155085)) (node (lf 16174686353) (lf 138546787582006) (lf 16174686353) (lf 16174686353)) (node (lf 1777753) (lf 1044959921408114758) (lf 1777753) (lf 1777753)) (node (lf 139654554501334) (lf 7010510428015306260502) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 5972893719) (lf 6862999537914772619308) (lf 5972893719) (lf 5972893719)) (node (lf 1126004372998013082) (lf 8855464095949909688410) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1585320401457250336) (lf 7010501415318493364236) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277077) (lf 990896381961420826) (lf 3277077) (lf 3277077))) (node (node (lf 10551960982613844508694) (lf 1135006070465789998) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 4899528773) (lf 1022408384407977998) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404901) (lf 6125039686479826386958) (lf 132506789404901) (lf 132506789404901)) (node (lf 3227993) (lf 120957285400612) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1597587) (lf 8926461998) (lf 8560289168072744091736) (lf 1597587)) (node (lf 12550774955) (lf 9371954894725486215220) (lf 12550774955) (lf 12550774955)) (node (lf 14832836819) (lf 1044959919126413348) (lf 14832836819) (lf 14832836819)) (node (lf 974965) (lf 828743699323617300) (lf 974965) (lf 974965))) (node (node (lf 3288473615) (lf 1080989263820882020) (lf 3288473615) (lf 3288473615)) (node (lf 33538930286613) (lf 8486511182484352008250) (lf 33538930286613) (lf 33538930286613)) (node (lf 12765696389844703002650) (lf 5903597691702104670220) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1711436586065756268) (lf 120956345876502) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14564139161) (lf 94566053494828) (lf 14564139161) (lf 14564139161)) (node (lf 4228341815) (lf 1080987063925211232) (lf 4228341815) (lf 4228341815)) (node (lf 123709622460577) (lf 972854491232043020) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162407) (lf 6789194540624220913696) (lf 3162407) (lf 3162407))) (node (node (lf 12013887651) (lf 102262634922030) (lf 12013887651) (lf 12013887651)) (node (lf 15638012101) (lf 124804502355988) (lf 15638012101) (lf 15638012101)) (node (lf 811083) (lf 8191102044336818536462) (lf 811083) (lf 811083)) (node (lf 3391845) (lf 990896382766727206) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1171591) (lf 98964972961844) (lf 1171591) (lf 1171591)) (node (lf 97318390243469) (lf 1035930175722176566) (lf 97318390243469) (lf 97318390243469)) (node (lf 990910679371776148) (lf 1044959919931719728) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2056403) (lf 1044956069761974292) (lf 2056403) (lf 2056403))) (node (node (lf 14027071633) (lf 1144040757645852677) (lf 14027071633) (lf 14027071633)) (node (lf 1098979476296204436) (lf 1135009369001230394) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16980353243) (lf 7674512144379207122956) (lf 16980353243) (lf 16980353243)) (node (lf 17114718399) (lf 999920073622405142) (lf 17114718399) (lf 17114718399))) (node (node (lf 2214813709) (lf 963864886311043116) (lf 2214813709) (lf 2214813709)) (node (lf 1564833) (lf 9298240003512342544486) (lf 1564833) (lf 1564833)) (node (lf 134705812644005) (lf 6124985643284297842702) (lf 134705812644005) (lf 134705812644005)) (node (lf 3473719) (lf 972865486348320800) (lf 3473719) (lf 3473719))) (node (node (lf 6641602578041397330052) (lf 1144034160575987758) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 129757137731780) (lf 1022435872735952918) (lf 129757137731780) (lf 129757137731780)) (node (lf 7584194605) (lf 7674701296663068655630) (lf 7584194605) (lf 7584194605)) (node (lf 3506547) (lf 990896383437815856) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1646725) (lf 138547391594550) (lf 1646725) (lf 1646725)) (node (lf 91277957943849737030778894) (lf 1035951066443415606) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122610110881943) (lf 124809468690492) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007269) (lf 6789122477532624715798) (lf 2007269) (lf 2007269))) (node (node (lf 12147925139) (lf 138547391594616) (lf 12147925139) (lf 12147925139)) (node (lf 11511308765289616048152) (lf 1026938370838528086) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101321435) (lf 7969687071156861091852) (lf 15101321435) (lf 15101321435)) (node (lf 3514795) (lf 7010510430214329516058) (lf 3514795) (lf 3514795))) (node (node (lf 4228128791) (lf 9298185928430976794668) (lf 4228128791) (lf 4228128791)) (node (lf 15369543875) (lf 1022413881831981068) (lf 15369543875) (lf 15369543875)) (node (lf 128108608413863) (lf 990874390923231246) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195205) (lf 8191327234213792120864) (lf 3195205) (lf 3195205))) (node (node (lf 92370185240710) (lf 131949449314350) (lf 92370185240710) (lf 92370185240710)) (node (lf 130855843971214) (lf 1130517866014703642) (lf 130855843971214) (lf 130855843971214)) (node (lf 8523751535) (lf 675621311992741908) (lf 8523751535) (lf 8523751535)) (node (lf 3359103) (lf 8191291218610912624696) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138821) (lf 1144008872278605868) (lf 999920076306759742) (lf 1138821)) (node (lf 11879653541) (lf 8265105214304626065460) (lf 11879653541) (lf 11879653541)) (node (lf 5839151171) (lf 1022439171941974048) (lf 5839151171) (lf 5839151171)) (node (lf 16175194289) (lf 990879888884105236) (lf 16175194289) (lf 16175194289))) (node (node (lf 9731940491) (lf 1080983766396960858) (lf 9731940491) (lf 9731940491)) (node (lf 3959857203) (lf 8265105217603160948794) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769417) (lf 1022439175163199568) (lf 66526963769417) (lf 66526963769417)) (node (lf 13872496543863466164280) (lf 7010555464011580047382) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3825475609) (lf 8412526040109193527340) (lf 3825475609) (lf 3825475609)) (node (lf 4094124085) (lf 9372026973210245202010) (lf 4094124085) (lf 4094124085)) (node (lf 123710025179345) (lf 6789194529629104635916) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211543) (lf 999920073890840602) (lf 3211543) (lf 3211543))) (node (node (lf 1318945) (lf 119852807667758) (lf 1318945) (lf 1318945)) (node (lf 5436416069) (lf 1022421578547707918) (lf 5436416069) (lf 5436416069)) (node (lf 132506789388457) (lf 7010483402019495477262) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359067) (lf 792724797909237798) (lf 3359067) (lf 3359067)))) (node (node (node (lf 172037) (lf 138546786975751) (lf 172037) (lf 172037)) (node (lf 837764100167843978) (lf 9371972909123995729972) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14161584277) (lf 1022421580158320678) (lf 14161584277) (lf 14161584277)) (node (lf 974899) (lf 855765297222090772) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 125353386246244) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025196665124454420) (lf 9371954898024021098554) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610379350171) (lf 639588116927201292) (lf 122610379350171) (lf 122610379350171)) (node (lf 14020088513050675347516) (lf 7969849206241004863510) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 745499) (lf 8264979109117012951084) (lf 745499) (lf 745499)) (node (lf 8523341883) (lf 1144037459111116896) (lf 8523341883) (lf 8523341883)) (node (lf 827491) (lf 990896381021896716) (lf 827491) (lf 827491)) (node (lf 3375405) (lf 7969786161343779700768) (lf 3375405) (lf 3375405))) (node (node (lf 29140078338083) (lf 1026938369496236078) (lf 29140078338083) (lf 29140078338083)) (node (lf 6107521091) (lf 1130517865612050452) (lf 6107521091) (lf 6107521091)) (node (lf 1941731) (lf 990888684574605326) (lf 1941731) (lf 1941731)) (node (lf 3424615) (lf 828759092486406192) (lf 3424615) (lf 3424615)))) (node (node (node (lf 335889) (lf 1144013270325116980) (lf 335889) (lf 335889)) (node (lf 792728653582860428) (lf 1144016568389681206) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1098999269854576788) (lf 124809335210040) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1728691) (lf 6789095455934860443670) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 131949449314309) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 8855419057754612645974) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 5682272791614206427148) (lf 1826911) (lf 1826911)) (node (lf 9408965512754617893054) (lf 6493974574551758274586) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 4093861901) (lf 8855419034664868462636) (lf 4093861901) (lf 4093861901)) (node (lf 1450145) (lf 9372081023002843512934) (lf 1450145) (lf 1450145)) (node (lf 8707908163813707907236) (lf 8191020979543525720078) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277113) (lf 990896382364074016) (lf 3277113) (lf 3277113))) (node (node (lf 8412526040113757855876) (lf 123153356161070) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 129757137633420) (lf 1130525562327777302) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175177957) (lf 8560172033800502018062) (lf 16175177957) (lf 16175177957)) (node (lf 3424633) (lf 7969930285327948841008) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1384601) (lf 1080966174076698682) (lf 1384601) (lf 1384601)) (node (lf 62125695688721) (lf 1144037459110920246) (lf 62125695688721) (lf 62125695688721)) (node (lf 122609976631495) (lf 1022439173955239998) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523817079) (lf 7305631311597431685142) (lf 8523817079) (lf 8523817079))) (node (node (lf 3691192343) (lf 1144052852743716988) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 1080981566367072342) (lf 1531963) (lf 1531963)) (node (lf 14967070935) (lf 6125039685380314759180) (lf 14967070935) (lf 14967070935)) (node (lf 3211529) (lf 7010555466210603302938) (lf 3211529) (lf 3211529))) (node (node (lf 6375858209) (lf 1080958476622889004) (lf 6375858209) (lf 6375858209)) (node (lf 1630279) (lf 1022424876948422668) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 6125012664882062114830) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211591) (lf 6789194542823244169252) (lf 3211591) (lf 3211591))) (node (node (lf 126455045701766) (lf 139646433427502) (lf 126455045701766) (lf 126455045701766)) (node (lf 62128917192777) (lf 138003474497562) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523735087) (lf 5903651739295679725588) (lf 8523735087) (lf 8523735087)) (node (lf 3473791) (lf 972881979022753852) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1138823) (lf 117656670355502) (lf 1044956073117417542) (lf 1138823)) (node (lf 15637815465) (lf 9371909858729212428340) (lf 15637815465) (lf 15637815465)) (node (lf 1794259) (lf 1022413883442593828) (lf 1794259) (lf 1794259)) (node (lf 16175177937) (lf 7010501419716539875348) (lf 16175177937) (lf 16175177937))) (node (node (lf 1171471) (lf 123153356161029) (lf 1171471) (lf 1171471)) (node (lf 12550840499) (lf 9298122885732774887482) (lf 12550840499) (lf 12550840499)) (node (lf 103972048137830297584074776) (lf 1130525566756962392) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1040507) (lf 7010591492808599076886) (lf 1040507) (lf 1040507))) (node (node (lf 10805780631) (lf 9371756731943835041836) (lf 10805780631) (lf 10805780631)) (node (lf 8389107771) (lf 8855464099248444571744) (lf 8389107771) (lf 8389107771)) (node (lf 123710025113761) (lf 990888684440387596) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408159) (lf 8191093047033168429088) (lf 3408159) (lf 3408159))) (node (node (lf 123156108083344) (lf 8053506094) (lf 123156108083344) (lf 123156108083344)) (node (lf 7047094345) (lf 124809334865934) (lf 7047094345) (lf 7047094345)) (node (lf 1049465172316979368) (lf 7969714093854136991758) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3539291) (lf 828753594928267302) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1220741) (lf 98964972421172) (lf 1220741) (lf 1220741)) (node (lf 33538393350157) (lf 1080962874669400116) (lf 33538393350157) (lf 33538393350157)) (node (lf 16443449541) (lf 124806381404208) (lf 16443449541) (lf 16443449541)) (node (lf 2007267) (lf 999880487445430292) (lf 2007267) (lf 2007267))) (node (node (lf 9731956877) (lf 1144039658604183652) (lf 9731956877) (lf 9731956877)) (node (lf 101716973625493) (lf 9371972912422530613306) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029675162) (lf 5682263784414951669772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093884496544902529086) (lf 8191237156723686408214) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 120409073868939) (lf 837764096744439852) (lf 120409073868939) (lf 120409073868939)) (node (lf 8523341871) (lf 9371981942711529554020) (lf 8523341871) (lf 8523341871)) (node (lf 1859779) (lf 990906276626694156) (lf 1859779) (lf 1859779)) (node (lf 3457327) (lf 828750296393383968) (lf 3457327) (lf 3457327))) (node (node (lf 88255274414891845003001860) (lf 1135024762163740718) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027366541) (lf 1130488178931875862) (lf 14027366541) (lf 14027366541)) (node (lf 2056431) (lf 7010591488410552565774) (lf 2056431) (lf 2056431)) (node (lf 3285391) (lf 855780690384879664) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79791760605869320014184452) (lf 119855693643830) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1062944631225090188) (lf 1080981565829988406) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106488855) (lf 124807723647036) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131109) (lf 7305604289999667413014) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403111059) (lf 1135039055815114757) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730988573316399126) (lf 8412724221582542372950) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 69825498701911) (lf 675616913946230796) (lf 69825498701911) (lf 69825498701911)) (node (lf 2072817) (lf 7231844337501482516506) (lf 2072817) (lf 2072817))) (node (node (lf 4093812749) (lf 8486511174787770613804) (lf 4093812749) (lf 4093812749)) (node (lf 13356277955) (lf 1144052852273938552) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 6493929531958414721038) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440955) (lf 990900780410650656) (lf 3440955) (lf 3440955))) (node (node (lf 56628003282983) (lf 1080989262411497518) (lf 56628003282983) (lf 56628003282983)) (node (lf 16040845521) (lf 1022413882771505178) (lf 16040845521) (lf 16040845521)) (node (lf 16980484325) (lf 990910674807488526) (lf 16980484325) (lf 16980484325)) (node (lf 3219847) (lf 8191327243009885143088) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006739467) (lf 1008923973335646294) (lf 1006739467) (lf 1006739467)) (node (lf 11216124826914795094032) (lf 1135032458745249846) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804653068439) (lf 1022431477776384068) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800679) (lf 8191075027137100775446) (lf 8523800679) (lf 8523800679))) (node (node (lf 83573018345606) (lf 963864884029014060) (lf 83573018345606) (lf 83573018345606)) (node (lf 94905178124558541550600218) (lf 1144031961552978006) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1144037465621479638) (lf 7010483400919983849484) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3326217) (lf 936833390257602586) (lf 3326217) (lf 3326217))) (node (node (lf 4228079631) (lf 1144008871808794668) (lf 4228079631) (lf 4228079631)) (node (lf 12027736550504451858438) (lf 124809334849548) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 66527500755045) (lf 7010456380421731205134) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211601) (lf 8191147092427720228900) (lf 3211601) (lf 3211601))) (node (node (lf 3825541159) (lf 1026919677798301748) (lf 3825541159) (lf 3825541159)) (node (lf 12396716473473078722576) (lf 1022408385615937568) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17114718439) (lf 7674539170375017906196) (lf 17114718439) (lf 17114718439)) (node (lf 94566925844524) (lf 1044942872669356092) (lf 94566925844524) (lf 94566925844524))))) (node (node (node (node (lf 1204363) (lf 125353386082350) (lf 999920077514719312) (lf 1204363)) (node (lf 3154485291) (lf 9298140896832749518900) (lf 3154485291) (lf 3154485291)) (node (lf 14430134467) (lf 1022424878559035428) (lf 14430134467) (lf 14430134467)) (node (lf 16175145137) (lf 7010510426915794632724) (lf 16175145137) (lf 16175145137))) (node (node (lf 79174434898054) (lf 1135030260460388448) (lf 79174434898054) (lf 79174434898054)) (node (lf 12550824083) (lf 981886981401952314) (lf 12550824083) (lf 12550824083)) (node (lf 14564384921) (lf 127558584336488) (lf 14564384921) (lf 14564384921)) (node (lf 2089211) (lf 8191183113528157863958) (lf 2089211) (lf 2089211))) (node (node (lf 12416393365) (lf 1008900880973873196) (lf 12416393365) (lf 12416393365)) (node (lf 8389107757) (lf 8855473106447699329120) (lf 8389107757) (lf 8389107757)) (node (lf 15101305041) (lf 7231952416195958210572) (lf 15101305041) (lf 15101305041)) (node (lf 3195173) (lf 7010510433512864399392) (lf 3195173) (lf 3195173))) (node (node (lf 11476967587) (lf 981886979388424238) (lf 11476967587) (lf 11476967587)) (node (lf 14564270279) (lf 1022405086275698708) (lf 14564270279) (lf 14564270279)) (node (lf 893003) (lf 6493992582353198022670) (lf 893003) (lf 893003)) (node (lf 3440993) (lf 855775192826740774) (lf 3440993) (lf 3440993)))) (node (node (node (lf 122887) (lf 1008905281503756340) (lf 122887) (lf 122887)) (node (lf 90673421238059478307651596) (lf 1144013269855305780) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14832672917) (lf 1022431476434206768) (lf 14832672917) (lf 14832672917)) (node (lf 2023651) (lf 990906277163565076) (lf 2023651) (lf 2023651))) (node (node (lf 10805715085) (lf 126452763656294) (lf 10805715085) (lf 10805715085)) (node (lf 1098979476296319140) (lf 9371981919621785370682) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101305051) (lf 6493920523659648335884) (lf 15101305051) (lf 15101305051)) (node (lf 17114783983) (lf 990906277297782806) (lf 17114783983) (lf 17114783983))) (node (node (lf 119859250946186) (lf 8265105209906579554348) (lf 119859250946186) (lf 119859250946186)) (node (lf 12819308705) (lf 1135032458745413732) (lf 12819308705) (lf 12819308705)) (node (lf 107598678076773038304280644) (lf 1044956069225103372) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309873) (lf 8191183119025716002848) (lf 3309873) (lf 3309873))) (node (node (lf 125905692565667) (lf 1035947767908483118) (lf 125905692565667) (lf 125905692565667)) (node (lf 15906611397) (lf 1022413882503069718) (lf 15906611397) (lf 15906611397)) (node (lf 1126030764565872810) (lf 936826793187835918) (lf 1126030764565872810) (lf 1126030764565872810)) (node (lf 3457393) (lf 972874282441343024) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1646727) (lf 125351036895239) (lf 1646727) (lf 1646727)) (node (lf 34637904994319) (lf 1026940568519524406) (lf 34637904994319) (lf 34637904994319)) (node (lf 103367511432038389123694614) (lf 124809065988156) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852564533) (lf 8191048005539336503318) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161240211) (lf 1144046255204073477) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136297) (lf 9298167937122211463254) (lf 66524279136297) (lf 66524279136297)) (node (lf 6376087639) (lf 5903651734897633214476) (lf 6376087639) (lf 6376087639)) (node (lf 3162371) (lf 990879889286758426) (lf 3162371) (lf 3162371))) (node (node (lf 2214813711) (lf 9371954890327439704108) (lf 2214813711) (lf 2214813711)) (node (lf 1459205866317692932) (lf 1022401787203895308) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 135805726957799) (lf 7231799294908138962958) (lf 135805726957799) (lf 135805726957799)) (node (lf 3244349) (lf 990906277968871456) (lf 3244349) (lf 3244349))) (node (node (lf 88859811084653856798556166) (lf 1080990361923141678) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040648847) (lf 1130507970409906202) (lf 16040648847) (lf 16040648847)) (node (lf 16980484269) (lf 8560289127390813863950) (lf 16980484269) (lf 16980484269)) (node (lf 3441021) (lf 1044936275599523896) (lf 3441021) (lf 3441021)))) (node (node (node (lf 10403045515) (lf 1035945571099918422) (lf 10403045515) (lf 10403045515)) (node (lf 11879686289) (lf 1144040757645852726) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061571222) (lf 1044959921273897028) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 7010501420816051503126) (lf 7986667575) (lf 7986667575))) (node (node (lf 1253401) (lf 1080958476085477420) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 8855446081551400173658) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332689952801) (lf 8191075021639542636556) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293455) (lf 1044919782925107226) (lf 3293455) (lf 3293455))) (node (node (lf 6375530511) (lf 981883680853491758) (lf 6375530511) (lf 6375530511)) (node (lf 127008023044291) (lf 1130485979371716622) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642341) (lf 7969687072256372719630) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408215) (lf 7231952429390097743908) (lf 3408215) (lf 3408215))) (node (node (lf 7046766629) (lf 7896044232040197341236) (lf 7046766629) (lf 7046766629)) (node (lf 1712273) (lf 137999447195680) (lf 1712273) (lf 1712273)) (node (lf 62129722499121) (lf 6051252713483388846100) (lf 62129722499121) (lf 62129722499121)) (node (lf 1008900880973791237) (lf 120960238354492) (lf 1008900880973791237) (lf 1008900880973791237)))))) (node (node (node (node (node (lf 548883) (lf 1080958476085460999) (lf 122060555403324) (lf 548883)) (node (lf 11879653543) (lf 837768494790950964) (lf 11879653543) (lf 11879653543)) (node (lf 16174948497) (lf 1022435873407041568) (lf 16174948497) (lf 16174948497)) (node (lf 16175194345) (lf 7010483405318030360596) (lf 16175194345) (lf 16175194345))) (node (node (lf 3020038157) (lf 117656804851798) (lf 3020038157) (lf 3020038157)) (node (lf 1080961228892078224) (lf 139646433427510) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526963769431) (lf 1022435876628267088) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528305946681) (lf 990883187553255446) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 2214797333) (lf 7896017206044386557996) (lf 2214797333) (lf 2214797333)) (node (lf 1126002723126591642) (lf 8855473103149164445786) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585320401054597152) (lf 7231862344203410636812) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293461) (lf 8191210137324945391642) (lf 3293461) (lf 3293461))) (node (node (lf 10551960982613844508686) (lf 1144013269854748718) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 5436416071) (lf 1022413881966198798) (lf 5436416071) (lf 5436416071)) (node (lf 128108608659657) (lf 6493974567954688507918) (lf 128108608659657) (lf 128108608659657)) (node (lf 3277145) (lf 999889283538452516) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597603) (lf 9060679726) (lf 1597603) (lf 1597603)) (node (lf 11611234443) (lf 8486529193584326639668) (lf 11611234443) (lf 11611234443)) (node (lf 14564352197) (lf 1022413883576811558) (lf 14564352197) (lf 14564352197)) (node (lf 958547) (lf 7010591491709087449108) (lf 958547) (lf 958547))) (node (node (lf 5435957263) (lf 1080989263955099748) (lf 5435957263) (lf 5435957263)) (node (lf 31339638464533) (lf 8855446063959214129210) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696389844702937114) (lf 6051171644292049518604) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14020088513050675347516) (lf 999881586957058070) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7969822190145161576596) (lf 1135001672419295276) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823216705591) (lf 9298240000213807661152) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272225) (lf 120955674787852) (lf 15101272225) (lf 15101272225)) (node (lf 3211559) (lf 792721499374354464) (lf 3211559) (lf 3211559))) (node (node (lf 8338730055520019054755) (lf 1135009369000722478) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335817) (lf 1022421578950361108) (lf 14564335817) (lf 14564335817)) (node (lf 811051) (lf 792711603769704462) (lf 811051) (lf 811051)) (node (lf 3424613) (lf 8191210143922015158310) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1237127) (lf 98964099989511) (lf 1237127) (lf 1237127)) (node (lf 130304007577765) (lf 1080966172666970166) (lf 130304007577765) (lf 130304007577765)) (node (lf 1098999269854691476) (lf 124806918275128) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2056371) (lf 5903651740395191353366) (lf 2056371) (lf 2056371))) (node (node (lf 14027202705) (lf 1144040758115811430) (lf 14027202705) (lf 14027202705)) (node (lf 34638441930791) (lf 1144016568390189114) (lf 34638441930791) (lf 34638441930791)) (node (lf 1843421) (lf 990873291277369356) (lf 1843421) (lf 1843421)) (node (lf 17114587327) (lf 1044956069896192022) (lf 17114587327) (lf 17114587327))) (node (node (lf 4093911067) (lf 9298122878036193493036) (lf 4093911067) (lf 4093911067)) (node (lf 12416589985) (lf 9372026979807314968678) (lf 12416589985) (lf 12416589985)) (node (lf 128108474179749) (lf 666610814203101198) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522871) (lf 120957016965152) (lf 3522871) (lf 3522871))) (node (node (lf 8412490009117514285188) (lf 1026943867054456878) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 120960239304844) (lf 124809334931478) (lf 120960239304844) (lf 120960239304844)) (node (lf 8389501029) (lf 7969849201842958352398) (lf 8389501029) (lf 8389501029)) (node (lf 3252619) (lf 8191210149419573297200) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1253521) (lf 139646903238710) (lf 1253521) (lf 1253521)) (node (lf 1450033) (lf 1080987063388209206) (lf 1450033) (lf 1450033)) (node (lf 135804250415303) (lf 138003608223804) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547829) (lf 720658407778156566) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147957909) (lf 139646433427461) (lf 12147957909) (lf 12147957909)) (node (lf 12416622761) (lf 8855473100950141190230) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862875) (lf 990876589812301836) (lf 140202833862875) (lf 140202833862875)) (node (lf 3547567) (lf 8191102050933888303130) (lf 3547567) (lf 3547567))) (node (node (lf 6375612439) (lf 9371972904725949218860) (lf 6375612439) (lf 6375612439)) (node (lf 15369543875) (lf 1022418279878557708) (lf 15369543875) (lf 15369543875)) (node (lf 131407143297191) (lf 8191029986742780477454) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260741) (lf 999920074293493792) (lf 3260741) (lf 3260741))) (node (node (lf 1035920284480454790) (lf 1135039055815114798) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130856783577230) (lf 1022435873004388378) (lf 130856783577230) (lf 130856783577230)) (node (lf 7584210991) (lf 7010438369321756573716) (lf 7584210991) (lf 7584210991)) (node (lf 3383707) (lf 8191327247407931654200) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 98964972404782) (lf 7969930296323065118788) (lf 1204357)) (node (lf 12416524453) (lf 8855401024664405458996) (lf 12416524453) (lf 12416524453)) (node (lf 6107586627) (lf 1130525562998865952) (lf 6107586627) (lf 6107586627)) (node (lf 132507191877809) (lf 8191075026037589147668) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11610988683) (lf 119855693889626) (lf 11610988683) (lf 11610988683)) (node (lf 3959873587) (lf 8486466146488078221370) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769369) (lf 1130525566220091472) (lf 66526963769369) (lf 66526963769369)) (node (lf 13872496543863466033208) (lf 990888685111476246) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5972959257) (lf 8855247897879028072492) (lf 5972959257) (lf 5972959257)) (node (lf 68723570860085) (lf 1135026961187274842) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101321433) (lf 792710504258076684) (lf 15101321433) (lf 15101321433)) (node (lf 3277079) (lf 8560289133987883630618) (lf 3277079) (lf 3277079))) (node (node (lf 270361) (lf 123151745204270) (lf 270361) (lf 270361)) (node (lf 5973286981) (lf 1022424877082640398) (lf 5973286981) (lf 5973286981)) (node (lf 1080992019110461640) (lf 7231844330904412749838) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3391835) (lf 990888686185218086) (lf 3391835) (lf 3391835)))) (node (node (node (lf 303109) (lf 138547525812270) (lf 303109) (lf 303109)) (node (lf 1417261) (lf 8855473082258443518004) (lf 1417261) (lf 1417261)) (node (lf 14832836805) (lf 1022425978204897318) (lf 14832836805) (lf 14832836805)) (node (lf 679987) (lf 936830091722719252) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 1135032459349426276) (lf 3288604689) (lf 3288604689)) (node (lf 101716973740197) (lf 8486529196882861523002) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510733439131) (lf 7010402336126691033100) (lf 121510733439131) (lf 121510733439131)) (node (lf 1139548161054703836) (lf 990896381692985366) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6107389979) (lf 8412553061706957799468) (lf 6107389979) (lf 6107389979)) (node (lf 4228309039) (lf 9372081019704308629600) (lf 4228309039) (lf 4228309039)) (node (lf 843875) (lf 8191210129628363997196) (lf 843875) (lf 843875)) (node (lf 3457325) (lf 990888685782564896) (lf 3457325) (lf 3457325))) (node (node (lf 55528894341157) (lf 1035945568885194798) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107521035) (lf 124809334915092) (lf 6107521035) (lf 6107521035)) (node (lf 2056429) (lf 8191147080333092323342) (lf 2056429) (lf 2056429)) (node (lf 3457383) (lf 7231952435987167510576) (lf 3457383) (lf 3457383)))) (node (node (node (lf 598033) (lf 102263507337270) (lf 598033) (lf 598033)) (node (lf 1062946280693907620) (lf 981902372551442486) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1761367) (lf 1022439173552586808) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 693636810013884438) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403094675) (lf 131950321795184) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 981902374564741206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332690034775) (lf 5903633720499123699724) (lf 53332690034775) (lf 53332690034775)) (node (lf 2089213) (lf 6789122479731647971354) (lf 2089213) (lf 2089213))) (node (node (lf 2214764557) (lf 981879284820557868) (lf 2214764557) (lf 2214764557)) (node (lf 104465954111648) (lf 1135039055815180400) (lf 104465954111648) (lf 104465954111648)) (node (lf 9003056068993060733092) (lf 5682272792713718054926) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309881) (lf 8191210140623480274976) (lf 3309881) (lf 3309881))) (node (node (lf 1368103) (lf 1135030259721961518) (lf 1368103) (lf 1368103)) (node (lf 14966988999) (lf 1044959918186889238) (lf 14966988999) (lf 14966988999)) (node (lf 16980517101) (lf 7969930266636251168782) (lf 16980517101) (lf 16980517101)) (node (lf 3449251) (lf 990906279042613296) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1646745) (lf 102263507845178) (lf 1646745) (lf 1646745)) (node (lf 62125695672361) (lf 1035953265466703926) (lf 62125695672361) (lf 62125695672361)) (node (lf 118211661586583) (lf 1130525565012131902) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147495) (lf 7674566193072293806102) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838921751) (lf 810742494416715820) (lf 5838921751) (lf 5838921751)) (node (lf 34638710399003) (lf 9298239994716249522262) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202699612375) (lf 6493974566855176880140) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227913) (lf 8191147086930162090010) (lf 3227913) (lf 3227913))) (node (node (lf 1812127759) (lf 9298239971626505338924) (lf 1812127759) (lf 1812127759)) (node (lf 12027664485213765386246) (lf 1022425976460066828) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9076870067985174806694) (lf 6493947546356924235790) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260743) (lf 792723698397610020) (lf 3260743) (lf 3260743))) (node (node (lf 1384489) (lf 1144052852273938478) (lf 1384489) (lf 1384489)) (node (lf 62128917192721) (lf 1130525562596212762) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194343) (lf 6789095454835348815892) (lf 16175194343) (lf 16175194343)) (node (lf 3506559) (lf 120959030247484) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204359) (lf 119855693643822) (lf 990910679236673616) (lf 1204359)) (node (lf 15637881001) (lf 8265123228703135580212) (lf 15637881001) (lf 15637881001)) (node (lf 1728707) (lf 1022418281489170468) (lf 1728707) (lf 1728707)) (node (lf 16175177905) (lf 7231862348601457147924) (lf 16175177905) (lf 16175177905))) (node (node (lf 3154255887) (lf 123154228772960) (lf 3154255887) (lf 3154255887)) (node (lf 12148170915) (lf 8265123232001670463546) (lf 12148170915) (lf 12148170915)) (node (lf 12691900407449987383320) (lf 1044959922616074328) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1007707) (lf 7674674279463350894614) (lf 1007707) (lf 1007707))) (node (node (lf 12416393367) (lf 837764092583657516) (lf 12416393367) (lf 12416393367)) (node (lf 4094074925) (lf 1026943868396666976) (lf 4094074925) (lf 4094074925)) (node (lf 15101321377) (lf 8191147079233580695564) (lf 15101321377) (lf 15101321377)) (node (lf 3490079) (lf 6494001599448057430048) (lf 3490079) (lf 3490079))) (node (node (lf 1335331) (lf 138546787041326) (lf 1335331) (lf 1335331)) (node (lf 7047159881) (lf 1130525561790906382) (lf 7047159881) (lf 7047159881)) (node (lf 1080992019110232232) (lf 990879888481452046) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3318163) (lf 7010591501604692099110) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1351813) (lf 837768495663366196) (lf 1351813) (lf 1351813)) (node (lf 59927477755949) (lf 9298239976024551850036) (lf 59927477755949) (lf 59927477755949)) (node (lf 14564237461) (lf 138000520937520) (lf 14564237461) (lf 14564237461)) (node (lf 2007251) (lf 1044916484390223892) (lf 2007251) (lf 2007251))) (node (node (lf 10805715087) (lf 1144039658134208519) (lf 10805715087) (lf 10805715087)) (node (lf 134702591025317) (lf 8855473085556978401338) (lf 134702591025317) (lf 134702591025317)) (node (lf 1126021967399051418) (lf 5903624713299868942348) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 14093884496544902398014) (lf 8560172038198548529174) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 102264984453258) (lf 9297996777246626889772) (lf 102264984453258) (lf 102264984453258)) (node (lf 17114325179) (lf 1080989262948466788) (lf 17114325179) (lf 17114325179)) (node (lf 1859747) (lf 8560226075896518934540) (lf 1859747) (lf 1859747)) (node (lf 3522863) (lf 7674674284960909033504) (lf 3522863) (lf 3522863))) (node (node (lf 88255274414894044227608580) (lf 1144031961552699438) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15906611409) (lf 1022405086409916438) (lf 15906611409) (lf 15906611409)) (node (lf 1958059) (lf 7674674275065304383502) (lf 1958059) (lf 1958059)) (node (lf 3375473) (lf 882802288551755824) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1187975) (lf 123154362794038) (lf 1187975) (lf 1187975)) (node (lf 1062946280693858444) (lf 117655797940278) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232641372183) (lf 124807857881148) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131061) (lf 7674539171474529533974) (lf 8121131061) (lf 8121131061))) (node (node (lf 12013723795) (lf 1135039056419192944) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 8486511197877514797142) (lf 1515577) (lf 1515577)) (node (lf 6510338135) (lf 7010438364923710062604) (lf 6510338135) (lf 6510338135)) (node (lf 2072801) (lf 7305631313796454940698) (lf 2072801) (lf 2072801))) (node (node (lf 1279055281669750804) (lf 8855446056262632734764) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 14161600707) (lf 1022395190134030348) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 6789077437138304417806) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473723) (lf 8191246169420499304480) (lf 3473723) (lf 3473723))) (node (node (lf 30239724199971) (lf 125352379449390) (lf 30239724199971) (lf 30239724199971)) (node (lf 14966988943) (lf 1022418280818081818) (lf 14966988943) (lf 14966988943)) (node (lf 1941733) (lf 8191327224318187470862) (lf 1941733) (lf 1941733)) (node (lf 3375485) (lf 855785088431390776) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9597722763) (lf 1026938371710943318) (lf 9597722763) (lf 9597722763)) (node (lf 11216124826914660876304) (lf 1144039658134208566) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804116066455) (lf 1022435875822960708) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800663) (lf 8560009908611962896406) (lf 8523800663) (lf 8523800663))) (node (node (lf 963853893275631750) (lf 981879282806931500) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178115550791936065562) (lf 9372081014206750490710) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1843297) (lf 7674566187574735667212) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 972862187813437466) (lf 3195149) (lf 3195149))) (node (node (lf 6375563279) (lf 9372080991117006307372) (lf 6375563279) (lf 6375563279)) (node (lf 14430052551) (lf 1022439170599796748) (lf 14430052551) (lf 14430052551)) (node (lf 57731273498697) (lf 7231817309306648477710) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244369) (lf 8560081973902582349860) (lf 3244369) (lf 3244369))) (node (node (lf 7046766631) (lf 1080962874132054068) (lf 7046766631) (lf 7046766631)) (node (lf 12396716473473078722576) (lf 1022413883174158368) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1958119) (lf 990876590349172756) (lf 1958119) (lf 1958119)) (node (lf 810742499852582956) (lf 120959567183932) (lf 810742499852582956) (lf 810742499852582956))))) (node (node (node (node (lf 1335435) (lf 126452763508782) (lf 1044956073788506192) (lf 1335435)) (node (lf 3959791659) (lf 8855446060660679245876) (lf 3959791659) (lf 3959791659)) (node (lf 14430134419) (lf 1022425978070679588) (lf 14430134419) (lf 14430134419)) (node (lf 132506789224625) (lf 792714902304587796) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1187857) (lf 1144037459715145824) (lf 1187857) (lf 1187857)) (node (lf 837768498751226002) (lf 9298140900131284402234) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1008925627905540248) (lf 1044959923018727518) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056411) (lf 855766396733718550) (lf 2056411) (lf 2056411))) (node (node (lf 14563877013) (lf 1026915279751790636) (lf 14563877013) (lf 14563877013)) (node (lf 11658900734477227950124) (lf 1035951067651424352) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 123709890896033) (lf 7674674273965792755724) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227941) (lf 990883188224344096) (lf 3227941) (lf 3227941))) (node (node (lf 12013838499) (lf 1008908577555300398) (lf 12013838499) (lf 12013838499)) (node (lf 15638012103) (lf 1022407285298987028) (lf 15638012103) (lf 15638012103)) (node (lf 892971) (lf 738668408241160206) (lf 892971) (lf 892971)) (node (lf 3490145) (lf 120957419618342) (lf 3490145) (lf 3490145)))) (node (node (node (lf 188423) (lf 1026919680013271092) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 9372080995515052818484) (lf 97318390292645) (lf 97318390292645)) (node (lf 16443482261) (lf 1022435874480783408) (lf 16443482261) (lf 16443482261)) (node (lf 2023635) (lf 8191291198819703324692) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 126452897874022) (lf 11879456909) (lf 11879456909)) (node (lf 1098979476296319124) (lf 1080966173204283450) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101305051) (lf 6789068428839538032652) (lf 15101305051) (lf 15101305051)) (node (lf 17114783967) (lf 8191291199919214952470) (lf 17114783967) (lf 17114783967))) (node (node (lf 981886983751221386) (lf 8412679162496524402732) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564857) (lf 1144039658134372452) (lf 1564857) (lf 1564857)) (node (lf 107598678076773038304280612) (lf 5534689832924518449166) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424565) (lf 855771894291857440) (lf 3424565) (lf 3424565))) (node (node (lf 125906229436579) (lf 1080983764853276718) (lf 125906229436579) (lf 125906229436579)) (node (lf 14832672909) (lf 124804636573718) (lf 14832672909) (lf 14832672909)) (node (lf 1941613) (lf 120955809005582) (lf 1941613) (lf 1941613)) (node (lf 3482023) (lf 120958090706992) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1187973) (lf 125353386082358) (lf 1187973) (lf 1187973)) (node (lf 34637770711055) (lf 1080983764853276726) (lf 34637770711055) (lf 34637770711055)) (node (lf 122610110882003) (lf 138003205521468) (lf 122610110882003) (lf 122610110882003)) (node (lf 16980549861) (lf 8559982887014198624278) (lf 16980549861) (lf 16980549861))) (node (node (lf 7748434236364146507923) (lf 1144046255673950320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279119897) (lf 9371954913417183887446) (lf 66524279119897) (lf 66524279119897)) (node (lf 8523604059) (lf 6789095450437302304780) (lf 8523604059) (lf 8523604059)) (node (lf 3227907) (lf 8191075029336124031002) (lf 3227907) (lf 3227907))) (node (node (lf 4228128795) (lf 8486529189186280128556) (lf 4228128795) (lf 4228128795)) (node (lf 11953940559313576148996) (lf 1022405085738827788) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407277777095) (lf 7305586271203111387150) (lf 131407277777095) (lf 131407277777095)) (node (lf 3350935) (lf 8191291205416773091360) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120682653817520134) (lf 126451891093550) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040845455) (lf 1022424877887946778) (lf 16040845455) (lf 16040845455)) (node (lf 1941677) (lf 5682272796012252938260) (lf 1941677) (lf 1941677)) (node (lf 3473789) (lf 990896383974686776) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11476787339) (lf 1080981565829988357) (lf 11476787339) (lf 11476787339)) (node (lf 16174686381) (lf 131949449314358) (lf 16174686381) (lf 16174686381)) (node (lf 9076770979996205891734) (lf 1022435875957178438) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783975) (lf 990882088041611286) (lf 17114783975) (lf 17114783975))) (node (node (lf 1677910037) (lf 94566053429292) (lf 1677910037) (lf 1677910037)) (node (lf 102816351084699) (lf 1008926171352268890) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287299617) (lf 8560009903114404757516) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178773) (lf 7231979445490303877146) (lf 3178773) (lf 3178773))) (node (node (lf 6375858199) (lf 1026919677798285358) (lf 6375858199) (lf 6375858199)) (node (lf 15503909063) (lf 1130488178395004942) (lf 15503909063) (lf 15503909063)) (node (lf 66527500738633) (lf 990876589946519566) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424599) (lf 990893084097576996) (lf 3424599) (lf 3424599))) (node (node (lf 3825606697) (lf 8043618184630142189620) (lf 3825606697) (lf 3825606697)) (node (lf 16174948553) (lf 1130507970812559392) (lf 16174948553) (lf 16174948553)) (node (lf 62129454063665) (lf 6125039689778361270292) (lf 62129454063665) (lf 62129454063665)) (node (lf 1008900880973791239) (lf 999913472794427452) (lf 1008900880973791239) (lf 1008900880973791239)))))))
set_option maxRecDepth 524288 in
private def p30993 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x132c0f1505d8d4204d482e8c6ca1e31a5435c4c6d8d4208ac09a8306908f01ac0378194908728840c884811ece442c1a2900c8f3f44344fc41e3a216078c5108a3b0d2612044238843066e0d0c1a2833f147a27e488687e50dd21e640c88f3122123cf20f1c1e309021a8418283030b6e19043668a3d21e240320f1c481147604a43cf8a1b2176078c8858c6d0d263fc418e891121ae17842fc86b91479443633c86b6a1771a4c3f287e90dd21b8c3eb878f220d1e7e51d81e3221642ea372c6e50f3d442e4c1832f13f142ee5108191026604d409484810d4221244228847108640347a784af069a0d2c7f88fc71fc20c7448882250602190414d802913f244243cc86e90e26061407782cb14223e9c85d837d219944260ff85050a0602cc1c981112153015485482e483c70c840948a3b0d2628842408337147a0d0c1a289830bda1ae43f287ef0dd21b943cc87170322078a883c4a7094a167431386a483c73cc4282818704b60fac04a8f2103c60f9a882c0d50271440e06a80faa20307647d350ff8d621b6a87ec6cf147543ee0a68d2ea1e3260c1128911090227e41988ff109960c7451d4417882e10640144e8581de0cbc0ec8e84890343ec50890f1147a135c24050fba1e228f42fc90f1147a1a0426690f98d420cdc36650f7812a0f9a240c6d3144111ee240863f08f543d62f686950cf20cc435a50f38be616f2878c4df09b2286c8348a20a1df1a5435290b121db1a5433a85e90d69156e297855aa1d714cc2fb837f0d0615ba874c5f321ad439e10582050a95079e299853703cd1e4e3728792a1cb1f6c3c7505fa0be1e3a871c025027143862b98558a1bf18ac35950dd8a6a14dc01450db8bb6175c51d90db1455431686385e50d2a431435a50db8cb21a9a86cc6030fb21f6c3dc50d78bbe423a86ac5e521a71a5435a50d18bae16f2866c1a303d9432e29885d9211d078e2fc8a3d03c6431e4c18737866227e20f1c5ab218e078c51d85b70e6e172c86850b1a15a1f9239bc5ab0b66431c105820503c628ec39b85f9147a431434982070bc216dc35a87e50dd21f5c353824f0f5b0c7448847378ca219642a58a2a8dcf1b9c39b41e383c621242fb81ec83c7078c36a8a3483c7068c863898313f2432c0f18a310cf6081410590b1145614b42f081cf219a434c2ac87338e661f3c3d650cb86420c8c86550d3a18e17842db85ab039e433c868d0991221433e10e826904c1432e8658a06a19b15c42b990b11455432e2db85b5060143261f58604a18f21242fb81eaa18b19e44fc50c38d7642ac13050c18d2e128c31386a8a17f0a3c17850bd84420a3c17c50bb909211e424190b9823203d285bc5c3216b1a4c35250b18b6616ac85846b38d2a1aca859c7d70d4942c632f854aa15f1e34856c7e70fad1cd63df8734a1571cd43df87ec83cb01240f250a98e9a1bc63da86f0858b00dc102819b03910aee15d86390589034e06980d10c9d429e14a830088c71904326847888bf117c231864ea14b00d408e8072a147199c15f50a18336071a84fc2bf0576199c1088594a13b19a415f509ba11e16f434f8140a133081c102824ea12f300c1c38c04a12b424c1c083cf06aa0f12849c39907360f12848c1370d42421a847c6a1044a16f2846c5f70b79422e06780e8a11307fc1705087826e0bf42de5085819e0474074446d88e211b4327508380960e7c0395081806641ea83fc0dd082a04e283ec5330d3a19fc327507b819e0ad40745079812641de2ef824e812700cc049471d8faa1c7283ac2050ed541ce19e83471f691dae024819b03d11d4e3e9876a8e2b0be40c587530fb61c52838c69320de129c179878d0c521ab637487d70d5941be34987510eb21ba437287d70f26129425386270b3a1ab2836c6950cf20ccc35d506b875201ca834c415097a419e34f84e5096541963f38750a0c71a54147867905f240f435a50618fce1e6282fc6e30fd1417632684baa04f409c25d505b8d42089418250598d2a1d4c3ac86e30dca1fa43c986b30b42129a82bc5dd04a5415614a82c28a9314c42a450538d3e12e2828c695065a04ac188821f05e9413e09882f8a09b40c43cc496992d22d0a825c0ef030941260e08072a08f1a7c20d84ed0965411634f841b09da12ea821c1c3208314c41b58550a07f196c2e583190d4d2cc634a8b310dd21f5c35486250c521adc179903d8fd240d63ed875296631a543a887e505e618b435b4a79851a0bc24b4d03d168a25a432a8b310baa194453c4969968e40fc81e8b4512d228bc33185db207a2d1453cc69b206925a65a384d90cda1a5435b87e50dd21f2481e8b4512d21a3c16d8a7892d31f9437487a30d3612142438ae70cc2104c26586af088616fc2ea85dd06b62cc44b4852d035e150281ecb470cda136434a903d0fae1ba43f286b7207f0ccc53c503d8ca62d1c34a86a50d5216fc2e385cb166225a481e8315156d40f63508225207e40f4183503f844a40fc17d831b145e199c0e1833b849e0cec15e503f8d420c0481ec295063628ba81dc6950f1a1e3c37486e30fae1fa4352859b0d6540e60988221094a18bc17c502f8bb640ba81bc1910a0540d626586aea0671a5c09882f4a0631f9c3f2502f899640b633086aea05712e43268306a05312e4813c421084600a22c8c4c30965163e2c780710b21) (ReplayFast.packedGroup 6 0x3de02380f681f7011c07d40f9808e03e204ec045013903d602380f48a9714c42a5454f8a62153a2b6c5330ad915ae299856a8ad314cc2b441c5806e07120e6c0370399072601b81c8839700dc0e543018d420c02181c6a106050c163508304860f1a84183503f8d2640fa2a6c5310a99154629885508d5f1a6c35744b98d3e12e200cc0370031079e02481e6a2fb056c281517b866a13848b346dd8dba002a8bcc09d00fe16f28bbc4ad027545d61c0853506ae193a8b9c5b9045608a43279171883a107c014516f8b72020c86e516d9f1a3eb41658e8aa2d717a42ac50aba15609928b4c5c9035e08ea8b3c5eb0cea1aea8b2c5ed0bd227828b1c413089145861ce83a306b1457e0a1814f19cd3b562f983e69cd73c5470782a71e79006602d80190391363e6c78e6b02de3b528aecedd1ce605bc6cb515b802a005c09c46ad8d261ab28acd0310f45455629785eb0cf64562863c32b22a9141e28387d9a18e1f628acc1d90ab1455e13f8256a2ab17b435ac6930d691cce3998260a2a719642e386a78d261a9a3a1c0ef0f9e1d0c168472f8f7e1cba8a8c14917a11aa634986a894f3088453c50ad8816136c25246b58d4e42b435a4fe99fe614ec7f4514f89b61aca670c75119e6052476847518286053c67046ad8d5a1d428a6c69904420c8c178514b8e6a1d5a8a4c1af1831451e0f88c32a28b17bc2b547a98f7e1ea2377c7c70dde01521fac3f5224f449c02a513180aa44c40d851438f4e1f3c3ee4b7da2862e5c5bf847302b62df28a1c16302ba2ed42398bee9773303c5e98b8308e605bc5dc470b8fa61c2a380c7d50e011bf639e87970df944de5259137151145063e787428f871f3c3e186308f0b1f1c3c246fb8fa61bea89fc6a50ead44f61918a888def1f5437b513b8246030c0395139864e44de1958996a26b0c4c18787f6a267031403951318e3a1bb2897d0350e8144ae24b86f180aa1bc43c35127a24e1bba894c785224f1f1c3bb471f8f8e1c7a45cc8b5117201ca883c0bb00e504f60928072827704f400e813aa1fb0a141418072a1b7040c0888458889b0bd442484aa888b111431b844ca18b1a7c2fc86cd0c7e12ca85fc1910a09418634b828f0262413c25288498eb61d843ca48438d320c9c886478da0c21e323f2c67d10911dfe3e7877e8b2310542c847af818e01ca35cc7610eb51a963df87ae8b9f1a6419390be83c7078c51e86b9140e210c50d87e5146a174c2e7891114760c4c10f86a50fae1f9c3a8832d20651f960f18a3d0d72281c34a85bf218a1f943f387d721b543160f190c51479436e2ef85db21b624441898a3a9087176c0f18a3d0d72281c2d78a3b0d4a441c48885d3146a1b6c2f290fd1422106c2718842a20f078c51e86b9140e1a943eb87e7220d1ad63f287510d2a1ad431682f0a20f1d440f18a3d0d72414450350fd8fae1f9c3f281e3147a1eb633b84e10d65078e87e87ad143613c40f18a070f5a286c18a89f9051e0c9420a86990b5e12ec09486a505e6423e83287d68f5b078c50386cf14761a943eb87e70f1a1d443ee87cf0f861a642ef89110626087c2eb8a2b0a5a19643d6908f099a13cc508813108161292847c6990b5e16ac366866b0d0227e4508828f081618c23d6c32120651a9634c85bf0d4a1aac32c83131456176448844818d3204c426984a683c7423c50d812d0b62423c50d81e309e62844205910714761a4c24085bf094a1e343f387d70d4a1aac32c8a2b0bb21eb2883c6b9147a078c2ed86a10d8e1b0c2de864b0601437e86e85bca18f1f6c3cd508f83c61ae42788a3c8f3f431c3cf502f8cea17a4359479f8d2a1e7a424c0ef05a91cde85d90de8dc718e414d844306c600a235cc983224e1b8c88386b91436078c25687d90e6e44ac51d912f0cb2175c5154737a20e1ae450d8133026a078c2568737109217cc84786d51475212688386b9143604cc09a81e3095a1cdc42486a1211e40ba848ce3902a23d32424d1070d72286c51a81e3095a1a84424902fa25228ea424d1070e6e078c35c8a1b095a40bc84882fb108a2124099813521ba12c435886950d42170c35286510c9e17dc3425091942221244fc910301de3aba847c84510924374847909112220c747f7512f8d2a16fc352502f89da078a35cc6a10d7240bc51d51278e6e17b434a8481224d44b61fd83e48d73441c09487370bda120434a90bb0d71449e3f486b8a24b0e940395107a24a286c39b85ed0d2a120435c87e90dc6449c8838a3aa24f449c895c6a12253176c8165127a24e132c51d512789021cdc2f686950d721fa437191251436441e0969106a24b212442284c12055448e2f990ca8973105426084b8a0571a84814902aa2431bc402a50298d4208a411590288e971f1c3a5511f8422165a3c4c7890e9f1e5c3a7511d88161162887c499221d446e2b28594a167179485951198bca1aca88bc5d321e544562108028908712f425941e39086286c83481e2a1831b8c3ec4843825a210a374c6970fca1fa437486e30fae1e3c860859d0d55444e3698a3ca2230dac1e250b38d2e42ec85990dea21f104c23e510b8c72193422348438d2e078c2408843147642ec36986d9147a28d486f85c30bca42ce3c686b30dd2189485951098fce1e3286fc697094e12942d090dea20f1a5c3c787d9220d210e36b81e39086)) (q (ReplayFast.packedGroup 6 0x483e90789e71582088453c840b242313cc577520f862a2afc27991cd1521483638c87948eeb02f41e44773835a28dc1868ac0835b0c6c18a8a048307064409686530d521f743eb87e10e7e1c4c88487110dca1294253815702b242fc281862f0822103c1d7802d072602b424783f30eee1dcc3ba87030df61bdc071809b01120b6c0c182ab007e06b436e5207841207aa8eac06900da0652487c90f06360c5c4b7490f946e0c7448749f783b23e724c9c121032a01a4175459193ee264c2c850df826a04cc17e90de93271b3c36b8a8309b2299a2c8c9f71326164452f920713ee1b5c5338993032204b47b38f0d068a04ec803902d0b6217748ea5207899627de4fb86d31506481c26f906914bd481e4fb9069240e297a905c343060148261b18442a40f2a044fb8a7f0ca61b4c541866d23a527de4c9920722ce27da903c4c113ed481609582f2a4070254190818693ef27dc36d5201852a0afa4fbca6714be2a044c984d314fe194c09689f724021aa419087d72212129420585f914aa1a04366520189a6064409689f70d521f5c3f0871322121b940c284a50a0603ac204840b090a2954340847ca3ff0d0c36651fd9d86058c6eb51fb822a03d28f3c1c3148f17642a849f7862a0c7418d8a47124627dc8f2c33723c5264e8f284e514ce47948f38a7f150619b4266819109da295424385030f3240c44c951e7a3ce1a8c8f291f989e21b6a371c4150972130409a86e2a3ef089418051f5852a193a893d12707e5479652f91e50da62a0c53f84cd09d2295420591e90dae2a028f4c66d0ca647228f2d1e523d247ce54091f18bb647be265902ca3db171c8f5c659216947a635186daa3cf1b3c54051e594ce297c2668a7f09e629548e6c40b239945f622c917d0949478e11290a6a3c308a48efc22b082d477603d8092a3b706ec12749938d6e0cd44c951d98e2205628ebc37f07c147568538923062e27da8e4d03b094616742d091c8a3a740ec8e8c12d0e6d473e2438502a39b121c3c651cb8f361e648609031216a166c35951c98d66471e3f491c5a18242d28e1c5d706d6461c28683c4a383121434551bfa1621a9a886c4c1082a461c886836b0756127c08f844aa37b1a9c84782f2a37717d433f839d075615a28dcc5f50cfe15bc2b4820b0b3146de2098442a36b082c0f251b38fc242d28d8c31b0d4d46be1ae875f00a946b65dc83e4a3571de43e451a985ae0af2318c7930c61469e03e809ca34b43043e551a381aa468608b80f4a33f19542ba868ca33b085c2cb519b8efe1e428ccc73d0dd9465e08e80e8a32b0cb43ad878ea3270a34179510d8bae44328c8c53106d611248c7c0d301d109d6376873d04e946360e182bca31742bc35351898b961a9a8c3c41509820dac221478d832204b43c65185898e0dac20984990cca110a888c3f90bae131c88851838bae44428bdc0d5026d45e61fc83e0a2d713048b3c41509651e36252878d0a05455e2eb8665221b0dac2a450cf818a0652861c461093d12fe25f84b2a17b08542c9427984fa09e403950ad81aa03d284ac6ed0e7a09da83dc4870d15418e11082f8a0c308542cb504f86aa0e02371c29d0dc5113634c844ca0731a5486147158d321c52813c32920712ee6022917896fb2df45dc4a79864a41823f3c69f204d1f6e02590948fab1a6482747d3864e418a3e7c69522f514be297916a8f9b1a548b3475182a21d423e3c69914f11f162e991568f831a5485647bf8bce433a3dec22521311ed619190bc8f671a5488647ab823a41ea3d2c07920fd0bd634c82f48a7b14b429e45578a5e155a0d9c02f036506d601781b4836300bc0d8435d80620d721afc03106bd0226015808881e300fc07840e3805a038a04dc03d0135077602081dc83bf01040ef41db8082076a1b0c03106c106de01781b683c301040f0437180860dc21b9c04306e50dbe021836e86eb010c1ba46b78d2a1ada2acc52f0ab11e863ed87a48de71f9c37947798fce1eaa389c7e70e251d9e3da87668e431ed4390476f8f6a1de23b0c7b50edd1b7e3e386de8e531f1c39447038f8e1c0a3a3c7610e8d1cc63b087308e331d8438c47818f421e0238bc7a10e2d1c463d087108f4f1efc3de47978f9e1f3239fc7cf0e7d1da63e787a68ebf1d7c3b4478b8ebe1e2a3b8c75f0ee11d963cb87b28e7b1e5c39e47258faa1d9236ec7d30db91bd63e987248c631f1431846f38f8218c202ac6f500a91bb637980548dd71bb402a46e18dd60152005c6e100151b7e36f800a8eb71d6c3b087f10d7543862f1852f21c11e3e26f832d02620bcc317869505ea16a431685a30d761fa43ed878f09550bc634c82f085f31a6417c42f38d320bca17bc69905ed1aae34986aa8d771a5435d44a78d2e129a255c6970955128e34b84a2894b1a5c25244a98d2e12a229fc52d0a7d15062968540a2c314d48b050b9808e42e28a2c533228946061fd8ed4a18b13c486250cd809243328bfc20503c940b634d902ca1cf14c48735103808e440a853c6a1214d428610290a0a10b00d4842508b806a422a840c11d210107a602481e883db01240f6438180960e02366c69d0d9907ae02481ea838f00dc0e344b78d3e12da25ac69f09690c26350830889771a7c25d44b38d3e12ca2c8c69f0b21069e29b81a686b314d41ac40e9806a03a22b7c5330add) (ReplayFast.packedGroup 6 0x4ab62aa81dca55717642a552a98eee0fc2953c55503ba0dd43b8872aa54b00ac05686e0a54715842338380a54316c41e546098c2618242de529f8cce154294ec35306b93ae6021803f1d714a6e2fa86cca533165c94bc06d093d4a56033849ea52717e41f352918b560f2a947c123093d4a3606a90b8a1b3170c86c46638cc61aba1ddc3bb0b794a2e08580cb08aa03c2213c427086a193a944c29905d54a1e06d864e8803100424f5285833e0722941c2b301d10ae6108802301a60ae4940c545039149fe2a38598a4fb15842ca527b9c0e055479f5279810204e238dc6f50e3549de0d0806d03c9026e03a809aa4eb434c939d03d05e149c610681c8a1b3436485a4a1f89a2287a892c0392249001e89080550e1e1dc4078800706dd2eae0168031175547a63cb868ca007136c8f44ffba0063fec27e8f44a4df19a420b84488f931954336868d0fa21f243d490310a7a166c869526da28614f2935c0a501463caa7e9c0b1014e361a7e5c393071a3f2a7e7cf2f1fa613fc7e75269a2e211f2933c6410c9a11f2827c399209d499611185bca4c71e5c3f55261833206c292fc245038d413632c90ee830743c4826850481db03b426181830a121b6a92ec31d24b7172c35550b1a162489a92cc06b0329495e08a80f881db132c076525580f204e2929c07d0271060e3678182a4a305bc6c6418389e2060a927c6530d51493633686b6a4970a24183524981aa03da923c28b05a14916336922ea48719a432752418cf2164281cc5ed207148fe0d4853ea47b17dc341837f0ad148ee0d7865d0a7d48e619987b2a46f16a417c5235866a1ada916c335245948ce18787c6a45b17b4878522b818606528e6c32904421e5435c87d4a31b04c417b41d18b8e172c4b041ad851e0c940e840ed835a060c585918d16a6131c076518d866e1b4c5a78b27239a48ac57740ed81da06b60c181ad231a48b2918c1d90fc948b654d813b062a04ac77d52298e761d2c172518d835a060c2c8922d161a19e419986b70fd243049138a19052a2c2432990b50d52171c2e59229160a253419f8667231948be85a90b10d6d48b619b9229245a0cbc4df522d866e3fc2914c31d063625348f18a18a2e745cc18341ad835a488626386daa4230fe48ebc5f723ad18c63338548835b060c3189211025a04ec0d68efaa42316440c18337245e483c36986310bf21b3431e867f21ae48843299211245a42d43ee91412462102c9145231941e26c4573828b05b60cbc0ec82cea44316449108b2501f2440c0968191022a3b7a917c183066e48ae34091018bf21b32318c5910da648ac880920f0d2618c2880d22b03061a742c886810cd2104c91786cd0b6617d4327829703da4404192813102763c1a880c9a3156e0cbc880522f8da60d14917813102760c5477d522f954e04b409d81911dbd48ae0c186d30b220cdc14a90a7060616dc11281290d9a19ac34092232442194c90884a5081626c44a1832f063a3fc2908c7910f261dfc3f09211244b172c85a522195da2794077832f1d6148464a18957244225b243fc67b0ce62d0a318c87f244a1a4c91487950d72484491581310f6a18c432989e4a4572a9c2438abea44b1a4c912922910ff189c2058ad91522484443f86b90fc642d2914c12d094948963c887950efe1ae453c9210a363196c8d8521d852a0894333833b83860cec1805219862a41bc3c741838a12060a90bc28f2439484654889b102621ed2907c67d0ce62bb2906d03b0e6d236608980f491ab0a5418341d18f2a1e4c35c87ef0faa168c83640ed8b2219e41998b271616235446c812d03222d3c3d987eb0fd21fbc8a090e50e2e1b9425284a7030e061428285030c5e104420783af014e03b40e850438386152a0c1c1830db50b7614a830283a30e4c1f987770dde1b7c16e81d1059d40de0968a1fa1761ada4c0c5a9094d060e0c1859091fb08ac182448f8ae215aa0c1c18316162c9c5a791cd2421060e363818315fa123c54d813b064a0c540958ef2891f2c2432981910d86123c3f086e50a06121c2798acc891f489485a41838d8e4834329848f030623f4553812d064a0a3c18a921691fb23f43eb90652212260409684a5081648624c0c325051e04c417c85a9090123f635490b50b7e171c2e5887f156224cc3b988838cca410a43fc59d0b3e0c94147813105f2212424041838ca623f43eb9109030604b4441418383060c7418d887e91fb42d42e5922710ff2604853822511f9123e363832f091e04ec096920f1de5123e363920d0ca6123c096887f0fae4424441c4a5081613cc56c487f8d52489c18e8a1f23c6255a247c6c7065e194c33984f3206e121c247848d10fe220c096819124561f743eb87e122821c4c88486e5245148ae3549227063a283c8f18942a06f194c915922d216a1f843729036a45b167409684a6a45744243cc9036a45342fc25281870c5e025c1f987770dde0b740e982cea41b2c940968191241a2792913c31b0cb61aa2906c32f09e62bb4077840b030a483425252258b8e172c58290cb129918c6098828f0c61488e07d910301ae0c0a379c6f30fad488607784872239487e1aa8448a43b0a2c5024a7981de4472318ca79094a169c318521b81de19f488e521989e62a4290bd06f05e5485608c80f8a4270cbc19289a2a41f483c5938315154d))) (q (q (ReplayFast.packedGroup 6 0x4f52028c2a1019a387c029805103de032461a8c37277e4ad4333929d0b294efe06680d51dd6035c31982bf277e4f661a58f26a77f045c0b093bf08ea3f0294ec39f074a3ee47db80e30e0a1d9c94e53d781b2008c95a82af25014f560f48f8ca7a7369c9e8c16302ba3a2c06a8eeaa79f1a249e553cd8d0213cc88053cb86963eb29e4c38706dd4f1e10b8072a78b105482953c39f7e10bc7db53c19f760f4c6d353bf82b603e474553b9a772143c7e053bd82c64eee9598da6a773149c793849927454ede1089082a74705840b38e8b27463baa9dac07920f14ece007801700e50a7e0cf829e856f003400a8072855f0adc157864ea7234ad49c853b180860d4c8d753af855e07229d6c2170b294eae2fb856aa75301ec2de478988ca4e8a172c4970f120b929d3c06d01f14e961a9855506e101d603a8088a747046492453a1816a024a9cfc033017a01ca9cec3d90b791db61c2835306de0d74392876ca737194c353539987ba16f29cbc3830ec64a729cac02706f607a293fc3a524fd4e4e28581948a8b151416253918232119407b474f8dda0b863a782e0a71f07a400f809c836b07c40cc81b480071d84890800306dd41ae063906a996b00c41c791208ea31d4465a814719812f665ec8153028e2d725f1cbe3028e4df264bcc9709f6327a9c6c07d21b92f8e5f384ff17c54e2e634814717e1305e2dc938a973f2e7c60b8c4705522e8a5c8c0a3172132461dc8c90a71709549c38252a6ef17fc60253758a6214cc5138a2b0af228a2648d37518fa0e346485147a6ee451c612461d8c3a163a5eccbd9028a2da2954c6ef255142a60a98b7916da2dcc5ab8397040642a25b3cc4702a62d9a9c4c03700660952854c0310d1200f405190a8a70316e432585310a6e18d4129824f26624e023a6d1210d121d341724c57988e051c5eb4be198ae051c5f053878a6214dc93851ef8bba47ba9c2c14d17a14d869b08bd0a70702cc0528b90a7030afc0e4535b817a4d6608d8194974b14c4299868926b528c69ac8a30973f4e045d282a3173d4e0615282a718314dfe61582a517414df662c84ff18b94dee299853126f31b542c7537783fa07dc6094c1d806200bc60e5375872a0e4463a5131833244c29b9d37302a2051c5cd5373974a050c5ec5371815202c45b8536f97f62d7c0aa8b9ca6db00b40188ba896b32d645b4814f17492d660a88b58a6d716cc1f05369856a2c729b3cc9109fe325a9b2c041007a2e129b1cbfb26c3052c5ce4b5982a62d6296bd2d70c054d061ce9340a6bf16cc95983e6a6bb01dc04e4c8d991a301c60684f9180932369ae8c8709f632329aec4ff09fa324a9adca3114564d662b98a34a6af28a42ba8a2ea66f422c02c9330a237044c88d4b1d8a6214dc99b4b15962a2c4c2be8b1c962b15d42bc8b14a6ab14ec60053538ece1c3a9a8c043007e2f0a9a7c01d01d14d3631e864908fe0f3c23e534b8b5212a29a4c5310a6e4d1e10881c8a68b133c20584a4a6871d9437653418a6614d42308380a67f0b2c5db5331806a4cc299ec0550ebe0d8299dc7e9206a0bca99cd19904e54cde10781c8a66b197429d82aaa6672fe45f982a71739320e6418c9308aa2f2a998c0cf00f24372997c06f00da164a996c65f0d5d4cae2f2866d21a5410e333904288ef0e7c23b46f18de21242994c6ed0e9e4222993c5d90a91446e06680e888ef082c88d446f88de11dc3275325841207a2991c0cd022603da990c0bf01254c7e12f8f8ca63b196c32c897ea637072416282110ad54c6614d822906014c5e2b791b50ad14c562a882110a911b8e37184b89dc33b8468181491c251b8e26086e2a627177c12a5311826a23f2371c013052a193431c86e306c6112c987c11f21154b2e32a92ca9f0f34a47c382331f811dd60628774a61b174420380bd07954c2e05b91a68c1f186430785bca22b08a488a84b2a613193425d5307845208ac3f353058cf2434a8ebc3fb23ad4c0e2b8923ca603171c2ba91a8a5ff14cc3419242a5fb11241df8446a487104c92152fb8cee102c8e446b3a37e1aca97cc17b1b154bde338848725eb42d48d2d1a50d154bce2ab868b06da121423c52f186fe48f497284830ade42e410592ef80460792976c36d07d60f82975c11701f14ba63bc87d6a5cf019c07a50f98bf243e2972c37f0d0611e28a7c677229d4b8e2ec8252a5c315f434552df898640b2846c53321194b7635c87f121a541063329040a5b703bc74f44e389c612fa963d2c70d154b6634692d78f2e1eea96ac21f05e14b4e2b882670c05477e32692af23be0c1a8f5c3f90789220e2ef88828677170c8f5833aa0970ccc82551a98fda1fac3d487970a7e1a340d491a886770cec2e192c9062a42d432989a4a5a3190415e52c98b861aaa95fd2bf0fd90cee2e186ab216a0c74328865306764b22967c1c30bb2093a19dc29511fe275c11285d906751e863d087b8a59b47a43f552cb8afa14f2964c6530cb6260a963c7a10f9548fe3d4923ea58b095c12981bb044e00a2961c3150d554b062b9853ca57f1e9c30152bd8cb60c3c35352bb8b8646c2934c36b0895410e2ec904292d325a458e4747a2aa07643d8874705a903ce011801d01e649a295cd08d07014ade07b92b581b2035c32752b380ee02d404e40cb8196038a958c3c30b794abe14d8229060d) (ReplayFast.packedGroup 6 0x21c28d8f26810f00b4028814f0a22343c7df8fbb010e13fc378451b9d16387c28d8eeb029205bc2a1451b9d160d147da817b0a35184e74586131f820f6c6d393d102de05ec7938eeb1f6a3efc28584ad22ee0cdc27a461382ce05cc0be8f271dd6146e9858da686df0f3c1ed82af9f76029c6d340cb81963c9c1578fb927a63c9c1ed8fc102ce3a2c23493a2855f032c79382af1f760e9c1b78e8b02324ecc05d93d286df032c79382af06de3eea288c14f1a1e0ee47df436f82ce4f449f18fc0855f032c79393c3008601440048fc307160d7470f802d01621b843a9802303ca4e947c640cb802e003c091851b1d16032c7e08511055e01cc05b8da702f60d147da42af82464962065c6131f72146c745803f00123f0c1578fbb072a048c1ae8e1f005a014422b80cb07463edc1a9836f0ea61c8637092a50dff029c2a140cb802e003c03980b70195184e28d8e8b0246005c007839d00e602dc6d3861302fa3f02309c39d02461184288849e8a37387c06a8eeb0a360524687451b824602f47df84678a360652157c3a7055d0d7670f81091f5a041c9ec4257822a04848b641e1875217643098598836311a494e40cb82fa369a004ce1f0dfe1c04745800926a5021e05883b91f75002670f86ff0e023a2c07f81e11ede00b40288c35186e032c77580dd01b63efc00493b3013e03147dd80871f7a146c24f8431085e193c7db8467071a4ec47dc4087818a3eec04f80ff007e00b402880c90726448438280e3054e4f2a004ce1f03c21bfc3808e8b06ba343c7df80ff007e3dbc01680510192008c09181211f7a3eb415380e30e0a1c8404381b124c200247c6825727c23ee212bc3892515021e0288087224232d41c98fb707623eea126c24d0b62095a1aec0ff1ede0144064801d002e008c9cf80bd012604841178fad054e038c382872124c24f7a065c7011d1603fc028801d002e05246878fbf273e02f404983b90a8a048c090822f1f763edc7d68fcb054e032c38287210ece06c4004835c8e03005c06a8eeb028605247938d0f022a4e7a37fc383073e0ea41d583a51f723eec7de8fb702161bfc2008e8a8dff0eac7de83a51f6e0e7c7dc835307523eec22a93eb0ea64f22200c02d00a2035477581491a1e4acc3b08da683c3387c0168051002e078474580d51dd6100437f8f27022a1c040a48d0f1f7e4e7c95983b90a8a0e7c6d38fbb1f6e3ee43b0c0a727611c0661a8c37021604247de8fad27ae11ac9dc46ff83c23a2c06a8eeb0286387a2a1d3bb1a1d10060f08e8b186a30dc1c187611f7249f47db838f071a3ef47dd811908d210049d941e1986a30dc3808fb924fa3edc0f0838f1f7a0e347dd83cf1f820e7c9f282af824603149d941e18e023ee41cf8e1f01fe00fc0168051002e008c01281e12546150c033809f0dde1be415793db1e4e4e7c05b8d0f1b4e01d411781c5038e0a6485142af803a005c0078023186a30dc9dc9171055e0baa2a1c00f2106048c9ed8f2683c330dc61a87011f7249f47db8e1f00463ef40f086ff038a4fbc7d685430a720e7c07f803f005a01440648025186a30dc1b087630e4a1d7c38587830dd61c2406593c104864ae422780f105b6124a9e0cd0f015a02849e053ef8a7203fc01f802d00a24fbc99e509f80ce0baa37fc1e10a72387c61b8c350e023ee493e8fb701fe0a8406587050ece0d820f0c7011f720e7c70f80ff007e03ac01680510192008c0e482a10532032c37f87050e161bd489093ef213e154c2b28f8d22da03c40f08453012e4f769ee8fc0a7df003c04f908302423c9c05880a3278149be00e8017001e008c937527d873e007400b800f0046151c20b81c9053219a493e864e8e03387c07f803f005a0144064801d002e003c01187610e023ef49f68fb70a8e105c0e482a10cd2038c22392fd0e0a0ec46879121015a3eea9f6c45501fe008c1a9928b01960a840e4853906be1c343b1528b88aa1bfc386c75306dd1c063b087011c3e008c1d5870d1f6e4fbc9f6928b03914fbe0758017001e008c04f8073024a07948b653ed8a720d4c07f803f005a01449dec0550ebe0d7a9a9d3bd1e4d1d861c483851f7a1c347db47019c3e03fc01f802d00a21c047de83ab0e1a3edc1a9876108ae3f049f680550ebe4d4c29c835ea6a7008c9a981c8a7db005c007809f00e6048c79380b101463eec9f1c3d71b4d1d861a980c901e21c3c3b0836ea6a7387c3808fbd25170a641d58c370cd20afc9dc92ff0b291c36011854703920a649f1909c8e0303fc064802325161c3438093531f6e151c0e482a101c54d4e945870d0e0203fc9a980cb0a720a840e453eb874a4e5c7db535386a64a2c9a9835e80a301447d681ef03ea4bbc7c653e982464e7a9f1c3a5186e04949dc843527c64a2416192ff27cf151c2ca53e582ce3c9a028c0511d160d2c7938165067e3ed29f1c12505d54f862b281e8a7b74f6c1ed93d2a7bf07947c653dd87b6369a9dec14f277a343a9edc1671f814f561a9836ea77f0e7c1c053b9824a0eac94ed3b9093d158e0e29327039115160a483bf1a1d01460f785451f5a045c028454584063f0c0f7802303ea3e340f481fb1ede30d461b8563256a19a42a2405185d6045c02880d9186a30dc94e8f8d03e23dbc157868301f14a760f792ee80a702f4049405183de008c0288fc303ee)) (q (ReplayFast.packedGroup 6 0x4b56146830b25a94b7616d86730d190b9608882e4800300fc00051738d4245ca8c8c6652321437e35090dea4fb170c93e52618b864982170c1fb05c14b2e1c293b0a22b08ac88a52a78b5a4e021c5c38b254d45d60259174a04f1a64813528b8cf24a2a001c1110005081633682048a3f138428f504b89c2412a079c06101e5236606688d8a5330eac94c47478cf61d1a8e1c4c723854436332910ca32b137c8ca52c18bca4c12841c39721053ee61d58fb88ec7011c3b14075814e01d2956c1f7255903b626680eca54b136491c41ad89be06b28cfc66f233d03c610880f0a25f0844897528184224a02937c0e524dd4a8e10793aea4ff084493f529d8b824b2a60bc5ad182d026e050809aa4bf083492f526b814e49aa7e9c0b31fa507462e181d0a30f19948c3452f8cea14ba3dac6990f691eae01a87aaa53701dc9d052958cfe4a6a8f3c66723cd428601b90a0a5170c9c96e85cea50f058c0b38db8a4fb471c9824cb5853232d2930d1bf260949660a78e24a3eb1ae43f186a8a2ff04bc2535133894e417e82f86ba8e1f166c2cf9274827b084c09e442d842a1662171c6650a9d03c61d293e6800f10b4220864e80071a241714001800e000c000870f01e11bbe01f81050ddd18c60e28631038d06ce0fb853b033206ca897c5470391428e2e98622a10704443448496a0e702fc10c506b8172469a820c16b1ab13f2e733815d1ab13ef68dc858e9f7716ac2db824e9f73186c2cc4fb7842a41aa7c6c0810b79031e06382150c3e0a1a65ac297005130de0cd917e8f1717cc2e885bc8f071f9c3b3c13300511d8e08a91328ec30a3c16a912f05e11c9635091f48e1b02e45dc46f3a3620a2c3794709888a110c334908a8dd701ac94a46b38bce098a2a2c5d52659150e1a291008a3f412c38c87f120d9014602883c486df13841b744938fbe1ea42a044018b824b021b7d23920961c5c3f7435d8c66190415f42af869a188a12bc0bd043301e404942058ca61aca0d8c08f0107089c04140d984421f4a028c5df01260f1a004c00900a2113c1ae93a71d150146386835d1d16033470f802d0012014406484011f720abc06c8fc30416084410b81b11f1a3dbc7d68fbd00820a9c07187050e1244843c5836f09223f0427c8fbb1f7e0ee468783d30142369a06cc0d91f6e0d7474580cd1c3e035477581490a85036606c835d1d1615147de80cd1c3e10047dc82af0e1a00b406a8eeb0012014410782051f5a3e34344804104ad03661ae8e8b186e10047dc80d7186a036423785451f7a033470f80091ede14ec10c82091f5a0aec34482a70cca28aa12bc4930286147c3c38f271b4e44843758256843315c4004821901b210047dc835d1d1611cc7e080d51dd605840bc90731e4d03662a2835d1d1603341ad857108023ee406c800900e2009439287010c661122392c5451f7a0d7474580cd1c3e002410482051f5a3dbc15d8689054e28422a2c40103623ee2157c02506ba3a2c06c80d7055e3eec0668e1f01aa3bac0d88fbd02920e3c68783b51f6d06c61ae8e8b001201b403881b088030d74745800900da01c461a8c3708020e241c28fbd1f6e10d494e846b25691006386835d1d16033470f80d51dd605247df8d0f0a8a0ee47db84011f751c860b08eea8e1b0d7474580cd1c3e0354775800900da01a4038801d02163ef494e84651f8202740bb8da68e174d0c2c04701a7560e0237fc0dd250d1bc62eb90408dd714a48ea80088c27175c2a54495848616f21aec4951e4e002403680690a3e369c0be835c8a3f0024034851b803a027224ac00900d2056c77593d1234e369a065c19903b5002600480cf019a3bac74580cb02b63c9a1b0c39d00e50abe1c18395070e3f0c7dc8c35186e0e341c98fb706c23ef2065c0090236032c15793b286c310d4951864e855f033c77580cd1d1602dc0b78da68197032c7de806b0012046c2938194819700240668e8b019e3bac06582af1f710d767e081950a163efa157c17302de4f72065c009019a3a2c1c180cb1f76008c22a82af1f6e0e947e186f1055e3edc0668e8b020a0e0c01f8051254a150a157c0cd1d1611541c183530e1a00c40668e8b020a00fc02887208197002408d80c51f7e147c0ca4087816e4eca004c2af010e035477580091f86032c7de839706ba387c01680510192008c0a48d0f1f7e4acc1df8da71f6e00f489086eb0e0a1c941b080e2855f021c70f8701092a01bc1578fb900123f0c0658fbd072e008c1d08fb706a64e5c3a9851b0c260dca28dc0cb1f7a0abc7dc809f08a23f041eb8da701463c9c288c5150329125628d8fba855f021c06a8eeb1c3e05243808d0f25660e6c1574257814e3eea043ce8b007e00247e180cb1f7a0e5c1ae8e1f005a014401185111f7211540438f27092a3edc12b809f0dc21bc63a983750c2715549ef449581963ef422a80091f860e5c1ae8e1f06a64fb47b7853b06be1c943c193cf0925095e12b8fbb07623efa12bc0091f86032c7de835d1c3e125412b85439a1e0efc7df425780123f0c0658fbd007e0e5c1ae80510192008c952870b01e2079412b4495807e0e5c01680511f7e0efc68780ad22421e1c0ca84f7279e1252043cfc31f7a0e5c043436186c20a8429c853b03923dba28dc0ad0dfd1446745803f00123f0c0658fbd072e0d7470f8613089e) (q (ReplayFast.packedGroup 6 0x5446f454dd8ca649f282cc70f20b1536e1278253037600a403c9052a9b3174420183690c460eac2225237a46e12aa82cd1f129b22c9c8f8906920b22c2aa6cd1f10db252cc4e751c3a38645aa387c3150e1d4b7632b92dca2674cac3f490350ce60a3c09784df22654c163f49035064e4c1282cc3270ce60a3c09784df20b1535e932946ea9ab04bc2689059a0b244caa69d29d25c20d6c2428442a9973d340a98d2ca5c3195497043a38746112a899c2f90b4616a489954c9851e0be43da821f120148460778946a07b039c0394ad186b6112a280c4870a0111363c7903d08991fc62708ad08d771ae43f887590f26102c26d86bb0b4212aa387c6730ca60a3c193870f0d4e5324a65509f861a2612123c069213d08fe11f82470b7903662f680d8a2e313a4908437da2e20df401454cd8bae53340145077844a41da971c22525c5534607594cf8d0611f2a66c3650789491e16d9246a9971c3c9a954c98fae168c83285cea787099c9e1824ea8db1fa49a5d0c123d91a5e2eb908c8b4f1a0ca3645a5851e1a5c09885a70b4a4d2aa63c0d701f51ab635682f08f4315f43d052618bca4982533c6d114cd53161979438a98713c494a54c180ce0a1a333c3490ccd52fe350878aa97b0de41ac54bb853a04cc18154b982420652a5bcd2d02aa38e2a5ac33128bd4eee13f93baa96708842f694b182561f4aa4fc327051e12cc82984cd0252527c35b54af843e4a2aa56c1d90eaa450416754ab804604da972c41b09da4b9482254a986462742a53d2b501f544fe3da913f22a9529618a94a3825646f2a3fc31528fe1f5c8329204a38b47143e554a186324d4a93ec5e524f94d2e9a582f8a58f15f4963929ca33703bc26e812d223a466c252549fa07a0be2972c68306fe4b949468482a93b07642ac45a7864a0a3c09885a6a93715e42ab54998cda44628a7c5e5229d525e7c6813ea92b09a46225493866a434aa31c5db28c549d619585ed044249d2a48cf8d026d4cee095832d2676434aa47c269257d1dbe3b783f0a91b41943d1548b82d636eaa44c5b704a5521e2e68548935713844d5437d86fa52161b283588a5f15d429754838ba6094aa40c5e90ab5431e189821f0b96431a855d0ab21a52c4e2be8b12a65307fc994547f862a1aa29edc24d0bb207228fac30f23e94f5e0e293d727b551f619492bca8f7081c14341d183a242d2a3cc6350a62428415e5477833e193aa3ac6810c9d51ce01b8035058551c62789100a8df0dfc34185f7262d51b61bf9316a8d70db41f454698bda4d4aa33c6410d9945ce341917295971384565546583b2156aa31c4c50d5d51862f983fb0c45517e2f690d2a8bb17942e19352a3eb47d43e3545b8ba200e40199452a8633e34a1854598b0a188aa2bc5d107f60f2aa2acdc91d5e058c7a6545387f60f22a0dcf8d283551460aa8cdca89f0df498b478d89a61e322b4c5f50ad1513601c80370aa1512e3408478a89302dc5dc5447a5360f92a22c3f90a55510e2eb83c8a88314ec1af543f829233eaa1ec9670ae625aaa1dc049009615ba9ffc5e327fd50e60ec87be8ab3178c2bc866f0ab150de2bc866f0d1950d61909294a867139425b54318dfe04daa17cfbb0c4550b620d864ea857009c1b293d0a85312a4a13c5a905e94f3e037806d0b311e8694e87a10c0116963aa84a90b4a1f0a9d1c56b279e15ba96bc5c10afa4b5c9d1448f8e6a1e9c1308603039e123aa12c5f50cfe15aa3c8c5f92611169e34c87910f2a1f0c35c85a705f1508e7b58d9b02fa39daa10c03700660932a0fc021004a04daa0ec3f9079505060128140a8371bfc0a054199e5e505e6d681631d1d199e15d82bf041a199c0e34e219c423bb40a48d10a82b38cc693814f1e8d3656738817d1b29504e6c58e6702fa3d22a08c1551e8d503e6cb8e7302fa3d9aa06d40b20823a9aa05c16702c63702943d2871e7a39940be8d88a50f4a1c74e816b1aad5026a028155280f3784707817d1a85501667e8ca502fa333aa01c22511a950060b58d54a7a707649e953ff8af2180a984c3f907cd4c1e9839309060d1c863908fc0a7fb2d3c59c857516894fee2be8b48a7f30f042de53f782a2054c66553f582a2054c65f53f389c604e29f8c5c10afa4a749f7c7a10c054fb62d583c4a7d7179c30153e79b7e3d1c0b18ea4a7cb4f9479350e38042438a9f2cd0f028a3baa385c3950e150df6025837d00514f8e0608218a7c31de43db51ad8b6e16e48d653df8af22cd29eec0790795118e23190b909054f6e2cb854aa7b34c542cb8548a7af4f4403883a5038a152a9e9c66f0bc615e42ac91ab0d194f462a89315038948fe2be86550b824afc99582670fda48fc12753cf873e16623a2c221051e076416782610e6a1d12968c63325a1476e11191daa79715c430153c9a5d603e408982bea78706a49e0c5c70cb214fa210c4210965474626f91d0a777174c9dcc225049d4ec69d092aea75f4b34995473383b21ccc99653a7842e166295fc5e50b824cac2be92bea74b15d48aa444d89be04c487886b70b461684315844ca74719742be92dc89c7106c27152718bbe4c4c9388252a743007c0118138a5b34b6430153978afa4e0619892dd24c64caa8b4c319043a09a481f91690e631cc43f15353a37e434a95ed2bd211e48ca996c57322a94c16146830d2409) (ReplayFast.packedGroup 6 0x256451081cb063206bc7c151c9835e306a891c6f3219a1fa487281290e6e47c459550cd8f6629a2826d10923a11bce8668a6889b7102c26d91c88c57548c3158a21063629a432d86f3162e14c48268b25219a498459685f921ad433619789cca09b1bcc8918b169f47177c84646f38c56288432e822523e22cac2e3831b1f462cb453486790de60c04190946913991bce7d18b2d14d219e43158a2123e22cac2e386930a7214b4112889b112e193414d829d24e2023c014801b06c62bfc1ac86f308160de456d4fa38c5628848f88b2b063629a429c833723ee192c36890d7164a17d44e690cd163e163c2b981d91f4518ae4418b1723e24b3c57f904d1656177c592940302520894350865923da1f7c3eb862b0f52442425485a1211a2c7c2b993c321b14b3e8f1904d16562c942e183212806089444d8897026a04cc86e90d7066e17845348b2d25821fb43f487a721824b3c8f68b16a1ab177496f462b8fae40c43ef86a5209a2c948f18321052a19a4204862b21aa2cb483e8a69139a4cb458f504da3c6413419b8b2ca09b4134a91d1ef165541368f1832121d214cc2988b1f162e171c826552184420c543b0551f8cf229a2a16c69f28594b36a8f86a68adf15bc966856aaa3f423c17b551d866e4f32a8dc3150d594636098918d2a3318bc2525517a11e454aa8ac1a928f141ee338907a8aaf17ac2ab5513843a04ac18894fea5e719bc97954418b8e510429e551186920aeaa87c6d10b2154362be85e704d243628e7c191239d467e19a832d134d14be3ef87dd0d4a1e5c29782c7233d542e81890f4aa1307ec9e04a819582100c5405507936a45c44f0550586f20f82a81c311124d4b862ef83c4a4c719b4a4c926325c1403680681691bb1540626c922ca9ff0ca417a4f9f9f7e36fc12d8f9ea9fb265419389a4a6a7134c76f4fe99fd23e0a316c31502564d4c31691bca9f70c9c53454f9866a279293ec33324f953ce2f290f0a9e309a435954938fb242fa9d1c0ef0e294bd61bd9316a5e313c425d5027a212419481352e98cda4b6e2f69492a59b0e7c1088598a41b17dc97851d3986e07049d1505fa2064b6a825c6a50aad2aee33785c30af24bd22acc5c30ab24ba485a47c189b6417c3e04ab78cda4b34a4c4aaf8af215cc59e4aa5a06248d254cc5f907c1291603e917a8f5b17943d64931873a0e023edd4f3154a291455d87db156e06444988a99098245ac8e984cd0fd21fbc86086e523da140c5578485230d1f6e4988a99098224c454c916b0ba2411ca2b83fb0be61f6c55ed2b307c92a3e03e8136948b1b54a798931153212e4094916b156e130c5528191208e474c2788a8f0fde2af438b904b1489474e4988a99082a53cc552904709662a3c27894f7157946ce1ea85bc957309fca414a038ca6474a498d4f3154a134c0968ab912622af433691f11576194c9064931957204b4a798aa50322128409d84d323661e4c3f094f10ca6489c8f69225140624c455751b3894a102c547868109e6150c76f4a1fa1761cdc50f90f10f2618942cd91b2a9e71b5c55d86d9156e170c55c86530da62af4a7991c7293153ce3698abd09be53ca9e3c3a9278d53de26a8677223153d620a84bea39319dc8e454f3a0d22a62498c883126153c63678aba827f007c011813ea9df081ca76c1a103c944c60f89130a9d7193c37f84af027d53a608d908aa9cf0a7418454e587f60f12a71d16b0a62443422f9186a9c318349d4548186f61a12a3cd3c12883450c8f6444d865a1132a15c64b28f150461c89440a5f7053ca0846e38bae50aa001c2030005006e00d86e2a387134497d40f380b203ca886d1c3221940f62e6903ca38719948e154538cea5202951c5d128a548ee2e4923a833f067c95153018cb24c02854c10d215146a632a91a88de7196c37954d780d21662816c5dd205953562c29156a99315d459d54ad851e52b48a654b5804608b22b4c67f0ad152ce1fd83e089cf139c25f549f89e212caa2cc1a103d928a62bc85751451511636d8663898a176c331532b862a481217cc32505f117562ea944ca64f16142a65305864a528a969d08f229948fe3eb9065240b0a3c1929204a47b0c8c4c35237a3da4ba49d246e78dce09922d2c3250b494536147914ca3af13a4a22516584420bc282cd03521ca48da387c665264d1a662f983e488071c3c82c91f1064e19cc201932b21a6210ca5a9165099a13544f391d71369100e193870f23e2100c3f4903502565322201c70f20b247c41938673051e4c14387905923e20c9c339869f08064cac8698843296a17848b284d513ce14cc4da85d329ad100e34c828f0fd648f432a86730a5a1f0c20485df0fd240d43f687a90e1e47c419384b9098204a4a4f80d905e6086c2cf882b105e0c3491f92d313ce09fc129824f012206a40e0853f080615d42f789e0a47b48f438791f129662762982d4b329aa270a91ed23d260a1c3c8f8888325a752cc4c2523d8e1e41648f883270ce64cac8698843296a279c8b284d50b0a48f44da503d8bde5162201c6690a7e15042b8835b2146112c201903ca38319948ab836b0ae247042215133824a0d3a82cd1f10d6241642fd91330db50dc63b88370a59f410c96992cea9bb19a4221844706d240f2899d4dd20b20c9c89954dd864e4164a6e812b23e2036483489c2a9bf))))) (q (q (q (ReplayFast.packedGroup 6 0xa445a185e920da1fa481a89810fa90a468b8800a83a7225400584bd1612137c4f285a300aa2bb427481d3274251bc5a181ed03b2002c25e8b09112a137c2638fa883a74abc4f2946f168607b40ec8ee680ab2794077800b097a2c2420588950cf20ccc26f88d1119a17b491a87eb0fd21fbc3bf90e50e2e29e422e8389052207640e985a30a3e12ac0c580a3021e0eb41b880548523225400584bd1612234446685a3066603bc33c84df246a1fac8a082d505260a44205877f05a6436c22e8a7907121fbc38b87e921ca17b428f84ab0316028c2d483ad075e40e436e81ff0dc1225644a800a912f440c75845a3801612f42d141d78bd6075a206c5ed08191aee33b86ba8e5b084c14344bd897a1cb244ac6d316a11efea7c8b508ecb0cb409587648e5b139436994330dae2d443968b4f0f7e28d4a7c90b10b9d1efe39694f90cd204a421088d3119e173c3f490c10eca2afc09a8133222a0a5401490a7067e0af40dd81bf12da2cdc18e91528ecb0c54598472d89c2411c576462b8d5618ac354470b8da6002a379c14f1a411ad604e91a711f91a560ae8dca8cc70cbc07795208cbb17e41f4462b8cb628d432c8b370b96220c4b645cf8f6629fa2e4c20d050d168e0968b088b07129420582d9a79a2bb2005c00b164a0b642d1400b8b062cb42f2800b15521724a588a688b93002c55482211399160e16c85828b030e6c1c042d980162aa418a82d90b021aaa2a4c315025615242b642d985b2170c3688b248b471b5459545838d9e2caa2c0c7d720ca4814534456d844253fa172c5330a62165216cc2d90b8e2c5c2e58959110628844e6800b15520c3c14682d90b8e2c5c1728b25165a49d433a94d5163d0b660058aa9062a2cb40058aa929f62cb40058aa905b2168c53485cf0a931ae43f186aa85b32cb416c87d72062547c869440d8d6a10343149272881b434c31286b485cb2cb453485e50b86002c55483270cf2434c3f490c105b3002c9618aa884c7170c35342618626172c10f87590fc204bc353862905ed075e191914d03b2452c130400b9136225c31589590de6198c95789cd14d2002c59683370d9e0c0c595829524c22884855831913ed002e31589590cc6273410e8a690de617b40058b1f03b2075c14a83070b6e1cb43f687350d4a09943df9453012a2c941b6912c83af198c5348a21051627340058b1f03b24abc0f686790bda18ac4ac821d0de6098c8a082d50e5a1fb439a82650f7e05bc59281d71dc5098e4e685ed0fd61cb20ebc6d506322caa04cc21705d5002e33192af001602640eb8a21052a0c1c2db826305ca0b642b642e58cd230dc0f2820905790b6633182950cd218ac95782cf067e0af2167c211038d098e3318a6903ae288414a8897113619a48b98adb01de13849e489cd0bda1cb43f5877f228219e4379836d08b61174317840b0fca0b4457f81d305ae4c1c81582e524020f3c1c78393087a3aca0ebc663139a17b439687e921821fb43d487eb0c5625640058b170b9214b453486790d2a0a2c32e923b0f8615c40eb93ab0c821a0c1838adb0b62102c57f92df23622caa0ebc00b162e197431589590b92198c4e685ed0e5a1fb43d481af0a8248ec1c88a6905161fac8a087350aa619e495786f3113222540e781e520be1efc16a82cf03de025c2c18103268502660058b170cc64abc379862b12b20c0c1828641052a16dc98d8a21035e0c5c7c1400b8a72154c3318a690cf227342f6862b12b2087495786f31136225c44c88950e5a1fb43f587350f4e1dfc16c8a210cd20a548b9830715b64f242db822b09c203bc2a48b250b8a09a43df86050c06098c0e781d703a60e542b88581013215b41bd876506da00a422e80c9081a002a2a4c663052a0c1c11585b70b62225c44d8669255e16142a58549186e45142b6863f06aa00a42d3c0e501bd0b664e685ed0e5a1fa4860862b12b20b6436a903f16550b663318a69051627342f6872d0fd645043f687a70e6a14e42a986790c56256410e92af0de6226444a8b250b8a09a43df826303a6025c2fb85a715b603bc16882d90c0a1c2c30150aba55e0c0c18286390c820a742d885b704564f4498b83550051417e5348679139a17b43158959043a1bcc0e790aa954b0a6c11483088e5b198c534906d09c2137c56d904515fd198e86681a920be0bf48918aff112e226c099813521ba18ac4ac86a1066e2cb453489cd0cf20874331878b164a1714134823b22d61cb42668aa4a37f13b48b546638c562564891866315fd433682f82fb22462bfc44b889b026604d486e86f30c56256435091bf144219a4a3194e3082a45ac5958b170c9e13342e5831d0cb21b2c8668b2ca37f417c17e912315fe225c44d8133026a437435092cf20be18ac4ac83170de22c5c0d789cd04d20d0c7b74663863a0c5c59586631441417e8df91f120be1b6c44d889722462bfc0998135263200a427683790be652ca967c78b164946fe534905f165a448c57f86f315b6440c27080ef1d6212b4757505fa79a29a431589590d9e2cac18e86f320be2b6a73ec2331cf9448e8918b2d0d9e2cac3158959063a0cdc379889b112e4c648df92cf052a429c53489cd23c241f44fbcb1f03da27da967d1bf263218ac93085d706d64f428dfc6690cca4982891c4df224543368df90cca4c32c5c98c86f30c56) (ReplayFast.packedGroup 6 0xafc0e589150462304a464d33100ae086245bc64b0b720c1c61585ad04a605445d088d926622eec0228163170922ce150933726fd15ee2bb83ff0a6614dc0f682ef0b72192c29885ad0a6a232c59a88c70fb62d342bf857b11660d1418391ed0fba1cfc45b824f04a64a9c0d480790382124c0148a3301aa0a2c18d9335118b2efc1658c2a916f14cc4b5831d186a2fec5348191168e1b6459148b38a6614c459a85b90c9614dc85391f7146625ac0e591c88aff16e4325920a8af715dc2998b4d0a6614c459a82ef0b72192c2d6863528f247b40d487df049e0af43d4896b247628ca2bbc5330a6e07b429891ef0daa41242c78c3318e207641a1896b292a2d1a1ffc2ef0c9614c4299863507fe15dc2bf91ef0daa25ac2bd8b470b1e0af41348a2d188915de17685330a6e07b40ec85768aff0a3c2998531166a2d3418a951722c915ee2988533166a25ac7598a328aef0ce461643ff8a6614dc0f682ef0a62412451a86d507fe30a4616820306860d146138bf5185602bc086857f0af6239c59f88eb16aa15dc4c0457b8aea15ec45988b713022d022bfca350a6214cc46288c9166a2d2c5a6857f13030c4c84a43ff84420a3c298853303b2417c59a8b4d0caa171ca8d42ef8a6214cc801833f05de434c4e689e30646314c61683ff05d2047458e8981174e0aa460d49e385de14c429989e313b615d44f649cd85de192c2dc833f060214c42998ab50fb615d456343ffa1a6192c2dc833f060214cc7c290cd18a60bbc824833f0a6616cc1a485b90c960c047c290d303b22f3c43489cd0b5a188c36a8b4d06260c3c4b58a33166e0ffc57650d385de14c42998a7714fa15d454350cd86462f3a7c2c2ef0a6214cc4f189db0aea417a5e7c7db03b226a2177c64b0b720cfc180834920060d2c4e68533186631a46228c1118e221a412c89a9133220c417782cd17e22f3c06a90dd00f23e12534c26914d141c6298853313c627a42b989daa0bf2d2c54381d913d94146274911b221d40e681c8c02a09328d4298853300aa53245a3503997ea155460844938b8e196424991eca00714cc29b93249f5314cc29a84ed07010a062d685b9271216cc039828121462bb4127486990d2232c0ec88329f0b054c5bc4c218a763082773cabb1821316691e8a0a983b2a244fd830f149927362998537042e07a42dc864b0a62163c2ca89cd166201bc1c183ab05d61b541a5833f0602307436a86490a6214cc31a8449056a2cdc7734c1d8a6614c42c785fb0a6e08bc1678c1d18b22aa2773c97712ea259c4b58903246e24a260ecc1d127331644bb831512713166188831d1591307660e8bfb18ba316460c8c2b021e02c402081f107e93ace91d948d25a92e6e05f8b51856e024a592cb25029e05145cd4b4f842a0b92516c5310a6e28b25a1cbf704622fea59bc5b90b5a09fc1274b318a6214cc10b83a50b292cb65af8bf704662fca595c25b03112c968a88b9c963f081c0f34aff8b5a16e41278aff18892c5e035806905c92c261ad844895ff18d432582bd18a2309463482a304622452045c0370c9618d415f80cd01152bb601b85b90b5a094c0e080c100e52b6e299853508d20e02045d0dd0b5a14d4962808b20912afe18c914895774d545f94aa9a6fa2fea53fc5e70bc6278a53cc20b03cd28d62998a3494d314c4299943c946b28d42be8573169528d6298853327be2cfa516c20d038d2886608937717ed27de06a938c93cb0a941538f84939b0ea41724407898212e42e883c5079a101c10c4981947a28b42ba8a3292db0e9c8834959a3d21f7247ec5ab07cd234e18b884a91a315c430948cf8816400a466d1670275226e3298aba913317cc02580452259225e2fa867f287522561ce83a707c121fe7b585551ead210e01b93b68f7f08240f247b5986e093238ac0bb0d691b76023804b0905118e32084628cc7177c8f5462ba1ba1a7c33484150c9d173e266916a895718fc88043ad875a12aa1b0c04b06c1168e05b845d848e0d3a16cc3632979036619983351329015602a819101b20a4c8b58b0881b30a4c58484f116a2036455f80ed05b204a41498b0913ca29fc2f6851f09da2bb216cc8cf05262c2446980d920562afa169d4b71fdd036616c8b5105a60a4c5849045025203621b8c3b70b790b4e1b88b4f05a61fa481a829316120b645a892df0bba41444b6437185a61fa4860845c85a70b645a8805515da135416940d993ca036453f42d985b204a41b8458389e212f216cc293161213c416c455b851e4e8a16cc9e50bf20b649e6832114fe0a4c58482210f6a1d5c39a86a525ca2d0c43f85eb03b209942ad809528d50b66576837100aa160c16c8a7e8b07015457684d713ca0ca41b882210d9e0d0c53f9103169e0a3c90780ef0cc61c5412d8e9086e30dc41498b09097b105425d4371852613c458442d9864a135c077889685270a4c3678293169e0b6419b8371157d0b665a78371157e0b643c987e10c56489c18e8a3523c625b222ec3150c550b66149805506e22afc19b845d099e0b6222ec29306e22afc19b812d0b060a4a1b8c315025e015453f89e5229a134c83742d3908629fa149c29323e22d3a149c7bf16a2015426885cf05231fa487291d083a7045c92441ada84e41c202aca7f112a0ccc00584bd1612137c02a8aed0b46074c55f81ad051e)) (q (ReplayFast.packedGroup 6 0x31428883e881e700e431e85ad0a66012c827916f07960fe41fe83cf032a048c079477b812a044c2d98533017a0ed43bd904f07ce13a49a083bf032a28b601c864900da01644e6d4dd0c9218d41b4844702364ecc074477b82260ed4516450d812a044c2d9877b0a1a273456a83b507cd2bfe1a286cc95ab19242d6863515fe111c1e585258a4a2b5257fc095022616cc1d883e695f71964a204aed99061146576845108a62f0a576cc7f08ae2f1256bc115249129f61d88c088a1b1dec08986490c6a29f41d884471812143456ac0c5156b048c0ca4a7d8226273451683991f5204ec2dc864b146b0d141804a2d812a278e2d983e4939b044c4e6842f181127363bd8b9d0c9218d497e88cb96be05545fd48c98c9218d497e477b822610f43bd88cb1812033c21e85ad0236422c1e593dd119204dc1a291e29303236423f48cb887a32642898a8318111dee089843d18121dec08d80c507f206523bdc4cd012a14f62d983e684ef0e7456d411398f2044c516827717be044c28489cd18f509de089850913c5044e4c08ba90a7a300408d811304ee16cc3bd453d93022ea429e88ca941702f40ca48e7823e22ce1d3849e8ef7065442380c5016e3ea41f2453d93022ea40ad816317be124c5c7427793022ea429e8ab504ee0644005453d95f631dc29e8c7504ee14c4299800b00aa163c27f8c7d180217fc505427784ee14c4299877b0da2163a3bdcc7d15f631dc3448c490ef631e41a58ad518011dee63e8afb18ee09dc63a86d10d1231241fb84ff11cd14f6368827687ef14c42998b1484ef2b5c13b86db0a6614c42c78c7d18f229f451a8c7718021a241a58c4884ef31e44c08ba90b5a10cc63b83fb18ea2bb44c08ba907f616b41e48aff0a7a14c4299827718924eb402e9331025a2f7a13bc981175231e42198c7707f631d41c985ad07922bfc2fd85b30a6614d408888b3187202cc0ff83f70eee1dec3c2873d092209dc227822f277e511a57fcaff18f12c66590857516312bfe4c08ba9086631f456b85b30b5a31dc3448c4907f60d243114ad795ae002c4c08ba90b5a31e42198c7707f631d4576c4ff15da300256bc53d0a6214cc149858f18fa1b6c63c8a3518022b5c1a680c5187217fc63a4afb93022ea42198c788a7b26045d48c79086631dc57f8c010a7a13fc63a8ad587722b545b64abf8c36163a29ecabf0a6214cc57c8afb160219642e3853d23d92bfe4c08ba90b5a2bb608d877503292b5e4c08ba902364e4c0894a35a3de26045d48ad516da232451a4ad582a6315255fc4cb18f128d65ef814718a91abe31a86ae822731e463d8981175228d4089843318ee13ec55acc011507046c867457b85924ca2249c0450af5044e53e86490c7a31ec51a849308f20f4c5c786dd13022ea401a847d06ee044c1fe807302d64754600449398ee14c453f8c7308a22b542658add07722a0c49e8ab50352124a55ac5b90b5a0952541c53115aa171c32c853315ae489429ec7df0f5214f42ba800a94ff14cc29a858094fb26042198ba8946b26045d485b3146a300408d8195016e0f9a534c0b7032903360668035008e43742d9807707cd28d663d89cd02c22f7a4e6c981175200d40b3816b17822e3c02389f6930327344c0852118f126064c08b6d017a03843248635032a28ce0918448945b14846004a0b869a30e24f1c16118f52736600815118a926060aa8c5492d7007407a48e786963002465c8d9178122de3258635057e4e1a459c5310a6618721ffc5750ae60152177c3ff05de22cc192832f135122ce1ff83210b72192c180430b98a20b1c61942ef85de192c31a88b3119647bc4948a2d0afe0af445b8a4d061627ea465ca89116615fc52688cb150609fc4948a2d062622da465c8b30afe14cc53e89990bd614c453b8a890b8e099c177864b0c6a15cc30187bb0f721da486093c122a606a415e8c1c916f14c453b82ef0c9618d415e896a916714cc53e853114ee232c5448a870aea22dc4598c4507fe30cc12c8998916f41d445b48cb916647bc36a8929150641246228269133122ce298853311664de454448b38ae2239a1ffc53107fe29dc4658a890a6629f4543857511661874473c8e7116f14c453b82ef0b72192c2d68635116d25ae8a489fa91cf14c4a8a8a76916714cc1ff8a7d0a6229dc2ba88cb1512545445948cb87fe0bbc32585310b5a14cc31a91ef0daa1b5c49490490b1e29b46388343068a1abc4658c69188a304415f823508662de41dc9366916f093c15e8929157e27ea419c8b717f115ee01a85370a6a01f4067802887ff0ffc41982ef188e15ec16d89ec8af70bbc4c3864b188e14cc31a82bd057e41d42bd483390660ffc46588e691d723ac51f8315141523ae18d830d1591239e4f7831b130d22ce17788b291970bbc29885330a6e47bc36a81cb0b1e4124459cc7106862bfa419c3ff106622cc481831d118b47c44f748b38c6a0bbc32582bd035216e48f781c111664a9c18389ef062a26a2459d1ef0a6214cc133827f13b627bc4f490710b8e29fc45948b7a67e2fd2459d3ef278115ee46c88c48aef311c5fc815116ce4cc45d143ff87fe14cc29b81ed0a6215dc2bd81d9185a0d0c1a28bf511662ad45649237158d22ce6158c270b72192c18388b71166054c5b148b398560bbc614864b0a6214dc31a88b31192) (ReplayFast.packedGroup 6 0x112a447c64d089120ee76992511cd1201e706943f1db9200e6608e05028a37c238fc2390fed1be6435808910e1197e42d808910c917562e192c28b27171c2e588008acb215441d82db111d0f76432884b05b62392128c4f124a5022632f85d4800b02ac11981b30e461c7c3af86f928220014044420b808200f475c8e891ace09441ee8cdb0aca17442eb90a104163a0476485671d2208cc403880312da14ec75f83b31d69159e05c947a8acb177c12843dd84a2177c1ee420b84160e7c2b2859287bb00f494d8d6684a300f46b383dd01763afc05a8cdb01723a4403480411d123ae40f281eb186e06842b385651d02094476486230466201c4b6c96d0bfe3a421eeceb9179a00f46b38bcb07ba2ee24b6c0411d1200f46b38bcb179a3ae44b694ef273125b62fd80411d1200f46b3820701720a1c1248cdb1d4e054c1a68e7490f7096c13948338bfe0e5413a477b80d201b49a780928d5f10a421c864e8a2309048ee450b854e38da22bc4f122d504f62d686ae819304f4064852908ad119e045835b0c9218d42214457827a027c55a80c90c6a192409e808b06b62a0c22443478246119a064c0c9069a04f2064c0c9013e4d749c18b87014e30f209ec13d00ee03241dc8c08827b01dc064809f180a029c9ae8b8081930324055813d08ae4d3453f834718762ef40558c3f08aa1db4045434788ae04f49a68a7f0192028403b809f01160d6c29885330a22142c58f8347176e2e046038c112072300c22a8ae11576469c9b48b248a17115c288813d269a29fc03b8b1f0a160d345fc8533180e304481c868914f5142e58f834d1065115e22b80c8827b032409e8457815a01dc60280ab069a30f209ec08b027a032405580a1170e0f4c61d8bbd07ae310c1ccc4570ed904f61a680c90156028403b8b8117ee0f5c1e980770a222c7c81c8c11180601145db83a7013e022c1ad863d0c9214c42998c0d0906115c570887b157604f410688b7023e25b2064c0c916de01dc5af850b16ae02941cc450b80ee2d7c1e9877a81932d6c064850b13ee05f45ab49f780ee4c2c5af450b82e62d72064c0c900ee2d7c5bb8a2f13ee142c5ba4a2f81160d6c3248635146527de03b8b5f013e06523bdcb7101660e661a68b64819303245b880b316ca01dc1a68b5e819301dc5af839901920db42d984cd07d10e6603b8b5f16b6124c5ae817301932b545bb40778152028c03b937116ae03245ad83d702ce2dda064c0a900ee0e649b8851116f2028c5ab8b1f16c60f4c5b785550ef601144fb80c88ef7022c2988533006e228429d8b60819302a403b80a316ae4dc45ae83d702c22dda03bc77b00ee03223bdc0a300ee0ee45ca407780ee027c04e451187521dea1ccc0af01620e6461e83b91881044e2d987048117044c288808b077e10f45ac4a2da0060aba4e6c20103f207fc612936918a1232e10b91248a23022c2888b7502a63182464c15b178d1446288808b175e0544630451182260ed42d9851109264cc4382c04b07c914462888bea87e30e4c1f8912909211446045814718c10e6605780a916c90abe0218041185d079e0868c4a81e707bc0f39146819302c45c8408b8226032407982af016e022c29389cc8117144405b80450c7a16cc324864b0b5a14cc31a81950a52145c1a6834b07c20e64827847d088e0f2c828929b01160af215fcbe717e21a245eb42af819203cc3828113057e0ec415742bf8a420d2c1a6843d0c9618d415f88cb173e1c1c4648bb2919714c429b91d50391232663485b90b5a093c94d815516f11c1e299937514620ffc2be8a2e81e71c1406480f3022623245ca842f07622e4c5bd8b990b66192c2d68635069a0d2c5c582bf0c462e241528ba48e0b03cc08987050e0e232621e8b948e0f044c07980c90e0a1c1c1d28b4f170e2cc45c485310ae2192431a844709960d145c68a79170a0964163899715f62642383c42f17291c1608980c90b5a02dc1708705085e4d741e547058226032417087050c9218d4223852123aa044c1d282e48e0b02dc02283a5169e16e42d6811b087a44941e5929b0422093a170c5310a662afa064c0f302262e0446583a5169e2cc453e811301e62e0451688cb074a0b945fc8bf703fe30140598b9d021200b429a83a5008a00e42d68537041608445fa8bf3266601044648c07085e0f2c03b80290192038c382870722420b8484b82cb15b62eda464c04117ee02cc5ce802d090a0e4c4648b232261232e53e88cb145b10f460448cb973a28b45af88cb20d64542465cc05145a2d7c0568b9d18220e544658bf303fa00bc02280390b6616e42d68bf71442188c5968251100e2cdc4fb8bb701fe425259bcb2516bd232e6048c1111962fe453e85310a6e10bc6038689166e22dc92f849316832d7c9c28bfa966f16cc2d68a210c460152465d369173a30241df88ca966b085c8524b238a6214dc11782cf165928c62998a3126e90fde1fb800a8f4317043d04ad58a2a2a0a516c3bf1811273628881948ef714c4299861f2179143632c83ff288103ce089850d01e62f44604843d26c503ce2868095022616cc3bd80f307620f941d880390b66192432585330096413c8b783e7087a11cc06f42af8b6616b4157451180721924036805900ce048c4e640f3812a16cc07983e5018a14440918a2c8a2302542d980f307ca))) (q (q (ReplayFast.packedGroup 6 0xe40098881110a205442985e725ae436451988768027018400780f700c600440f2865f0cb6159420580130cbe06bc02a882110c20b6c3a24013802601942e190b70fbe1f5c3d391090946168486c86050ae20fac38083e48acb205c2b2874510a90f7604483dd011206bc46b80891056018400786f909e6222407b86c710ca1d1619780ef1d1a0d2474a46f98112003402f809d1056179c2fc8061001e1be4190833710ca03d4438871f118219fc2a1833f250d1c7e33d87448df31b343698a308cbf197c40780891096153442681af00c2003c008806306860cdc19f942103ca20d407a88370e3e44d48b6465f8a9a2134369883d0112212c5bd8845035e21042e193cd10724bdc2b88b87169517762a688310ae215d4a12881e835f15340d786d111d106be01980370f8a15342ee86d1101a02242a688ed063220c4030805f002200dc031806503ca219c17582db1ef23e540d781d911722dbc46345dd8a9a1b4442641d78442075a285c5dd1645022636780890a9a22d447486550daa237c2be85c11062179c03180650b3200d432f884d0df22034a1082670692180c3dd87690a7e142c55f46f980be00dc031822f04d206bc1438f768cbf02242a688b511d2195436a88df0afa170441885e7006a00dc5c582bb101a0b5c43382690ce64b622eec57d0aea22ea2a6c54d0df2197c3db88450bba4e24112886f061a2e242a686f90cbe17749c4822510de0cac04488ab157601542e085b70436508413387b7108a17b45c887c70cd619d43ab848f11791be632f880917122aec37c865f04d2015238fc84104d21fda37cc7b70cbe211432f88091576153432f86f900be018c1438037035e0c5c7b746f9811222aa32fc7b70a9a022455d8b8900c2017c019803700c6197c17586f9050e1c7c4528801107e09a416d8fad1eda08e4686471f95762e2432a871f100a09a49cb87f6900b018c03082eb006600dc4208805035e0b6c7bc82351a011c7e02f8abb00c60a1c5c490f50fd61e5c03082eb066219b495f8841100a0b6c5a746f98cbe100c5c483310f6e153456d85dd28424e24133822511ca4afc37c465f8a9a234c32f85dd1709197e2a68adb171217b43db866d00c62aec03280890b322cdc02f828716ba197c01980370caa17042be8f7725b234647e182a30e3d2d7655d8860966f2aec430826728422e2413487f891a7018c55d80650a9a02242cc866d0f6e2e2456d8035006e2394469826704d250845ae87fb0fee19542be832b17224ebc15182a51c3523963368abb171221b4472884091a71534044866d0f6e2e2456d88d30df220fc472c30d1721234e0318abb00ca153404485990cda2e242f680350caa17042be92bf0c064b6419587bb106e1da4285853e8f6f2aec5c485ed15b600d401b8b8b16ea0aec16b87b70cda234c430865f0ff219542e0857d04d24b62469cabb17122b6c198840310da1feca4786f88f6f2dd45c58b890bda2024431886f062252ba2a6cadb0a9a2dd45ca454d95b6212c5d087b71576017c01b80630a9a202c14388d31edd153656d88e50cae2aec46b8b89006e00e459b88af0bb22e342a64ba195b62aec46b8b89171f099c5c94b8d8ae24e0443247b795b62aec46b8b8900be00d401b803900c61edc14383490576212c472866d0cae2cdc45785d90a9a4e242b8822510e20cac5c882a3275d2cde32b8adb272e21923dbcadb1576235c5c48b9315b62e244728b37171a1eda59bcb8f15b62aec46b8b890bda180c5d08b36971f2b6c55d88d70b8a2e3a5d0c665173b00dc01c944d0a9e16fc9e54b9985520a9c68d4b9384d22e3ea10880a971b542c4324b4d8692508255dc6d515b62d345c7884b171a2e4c0d78abb115d2e4e56d86d5169a2e3c030803700c60bac1ee8f78969b2b6c36a8b8d006a00dc4728b93109619a482a8b4c97272b6c5c94b9590ca21c420188e497270a844694b91851a49d25c7cb89171a08742f68adb16ea21949458870969f195401b8b4f1eda14ec3464b8d95b600cc01b86d50f8a202a5c5c035006e5444a104b8995b647c4415450b8546142a5c3c03700720b8a5b3c033006e0894989440d8b860c54195840c95b72b6c5b385fb0d4643fa5c0c31d0d552d9ea2d8b67170200dc42088050de2177c45285c7170e20841988860970f208495e886d170b08949c44b6797022d9c5c2440d844210325b3c033006e1f145b387f8970b2e045b38860970300dc5c0945b10421bc44528659218e2dd44364b818b962e0433c945b1042210419885ed0cb652825c0d45b10c12dee329865b10892dbe2e68b6e96eb00d401b8b718cd241525b7c03700724c9a5b6c011110251bc45d4b678cd200d4019803716ce100c82a87fb0f8a21b25b3c033006e01543e2880896c7383c71f84ff1c812d76405808910012d6e01b80390bae15425abc66928e52d3e019803700723df468e82331f5d2d36438840310c92d2e41f857d10812cde457857d11ad2cc616d828b05552c962689498964715e445042058632081256dc035006600e426384450a460f1a55fce2b05523f7255dc0370072199453ec5cd0aa129ee11a8f749463018401a803900ca18cc5184a798da2235a519c57105c528c631f8681093e1122240c4810b524632517c17702de39d24fbcd9902e635424b6cf1105523cd2225c6330c7e) (ReplayFast.packedGroup 6 0x19a4161420b807e082a3ddc66925011ee633493008f6f19a48d447699f1a421a3b3c40b23351d162d891ac8e6719a49e447058d064832330c655258d178632d91f48a8b00c4965438b83ee0e2a200c24520e50006022804b07c613343a18705000213d41f285f30bee10044118969066a1f343f490c10a8a4b7c46d456d825615b22a2c6a323061cca200c7050002012c02283e50bee1d1420088751032224c3e787e92182151485b889c8a8b21d43e787ed0d4a17842a288908bc34cb442b44018e8a1c14025804507c61d0c2668661205e1fb43f487a9218242dc1e2835b080217848c188b08cc31c143a28001009601141f285f710fa53dc3f490c10bc242dc46145e18cc217823a2c04b008a0f942fb86510e8a1d9c2f088c28ecf19648c188a28e8b18a438280010e8a21d440c87cf066a1fac8a0923110ad1d163a28651000217844458659230621e23a2c625009601141f184cd0e0a44643f786e5099a016402b81950096011c0c88f551ce6115428145e1809601141f1800128c613d20eac15d1ac900068c1804b008a0f942fb85e10e860f141ad8899208e1c141f184cd089e00040ea8827103a0a4ea4c91592539075602e805b0b2a48b43f687a903aa228c94e88be83ab48b43f687a70d4a1ea402286750526075445642938b8215cc870860304b6376a0ead29d293a217a000c05d00b616540258049008a011c446882312d2229c14983350aea40546ed901f1f563b1c3e48387014e07640ea810300011c1644f8705032217dc02c8057009206544348f1e8e0b011438247438b560f92399c8db23da229a38fc1f3233221ea356c16902ca359a349c3a506d61652348c3f922f20f8c95992908cbf003411487668bbb035497391a6858319a41604475822e03d407c84752569164e00693c68acb211c24f454d8b82170c53a452d80560284370450b80f212b409c44a98d420a5497f43dd80d601a42cb430f84ba096c7d242bd9b5a368c12c8dc88513171410e826904750506010814080cb19a415e4063814a02ac65840618c0e15742c740398cd20a64161403780f24fca01ac7590d721e4c3f184a90b3a1aaa019c24d04a606740e44013867e47da008cd891e32096c792400d801a00441448b568023004c01986590a9a00e40088867102200d43fc950d0da2218201acb4d006d00460088035062a004a02fc5ab0b6e095201cc035006e004c01986590b8e2094431822106461ab41898b4d1011004601a80330026454c3eb906500721f743cb803705ae018c00881e50cb2453433985dd0d1900e6412914d10c500d601a801323da00ca01ac00d061e213c437867310261534439803705ae018c00881e5002600cc32c852d0d2619a401a80390fbe1f7435287970f864e9420487db284a15c43488485089100de0068035006e0aea019c30f006621bc1878033102600e4006886b23ce1fec01b929f0b9a21b413485e70cd2153c2b880130ca64362019c00d0a9a018402f80350066004401b803900c601942c983dd23ce22e4a1081e510b60aec3e2826706460b5c9d388a5284a179c38f88a087bb164c009800d006e00e42b283dd253e2004189885b229a1ae43f188ab2736004a1eec00d0cd20f745ad880087bb159400983130b26004403181e50cbe1ee42858733229a1ae43f186a70ca60f74455473390b61734430450b801a19a42a6806100be018c03285fb0bce09a43018b9d0ae222e445594250a15197e009903521824534353865310c5164e006866916b6206a2b2c013001a00dc01c85bf253e164a1eec0370072003494f85cd0026194c02a430f96ea0032044cd8704be3c5a009c0890a9a23b4006866916b6004c53c41af9b36096c7914013811220ac5c78089115e17ec03180650b32022441585e70a9a23b4006801100c62dd443881e510ca088419194250e662302007cdb11f92097c7c9400d8a9a0034418800f10e60224476865f035e1d0c46f400f8a9a06bc00688df0cbe003c0098b671019004e044854d11da170c41885e7207e45a43ef88b50f4e180c2b88b86801f1534418826704d25084406400d801e0034412400f801a0f74009826704d25084404400d87ba004c006826701122e4c415400d861e197c009826700c2003c006833728424f343fa80f7102a0c6481f87dd0e7e197c32b80610066018c175881105160b6c07782ab0466334a006c3dd001a017c04e830f0026099c13483372842197c030801100c6079417587f905b60cbc2b247438b8651f2187c3dd0026099c0448033006e0c3c4158269049a202a187c3dd0b86197c32b80130e8a0a2c3a18813061e4c123a1c5c30e8a099c019803704d21d0c12687fa8e8b2044a3e884e8e870c8c95e43dd87ba06bc02a808911ae2084009865f00c2017c006801100c602740f2886105d60a2c16d86730aca0cdc436830f246652b43aa874316d915966da825b1f2d0f760d78821065e2182009c65f035e0f7400983210aca208419b886110da485c187923303ae1d545b6914101de19f416886f985b601522b2c3dd0b86004c190865f0cb6159437c83371022204c145830f29451be62e183210cb64af42f3801100c60cdc0f2884f05b619cc9e992d90fb615c4a1245658642209495e833710dd004e3698a310bf2003402f809d22021334a3893cd0cbe0f7432d81af006e)) (q (ReplayFast.packedGroup 6 0x22461198890957f02940558ca4957705ac0b18ec8954305ac0b18dea9517058c66d474d872e1d3253dc25904ba351253cc47301f529b62e894e49117222c5368c0f09a6222c5368c0f09b21a7c34e86a10d362a84588831517f929b65368a7909fa204c0a18be494f329b434f86a1028604ec5f74a6d94da323c5d884ff192a10cc64d4a6d89f613f45368c8908662eb2536c4fd191529a619c834e9117222c6338a690236204c5f7814b176129a62da8a6891171a7c34e86450c7616d44458a6d08fa048c534c3e709ee29a2536c4f7022a29a4526c5b507cd28ce34e869f09e928c62d683c8945f33e40a68eda943f33f476f814d1e9127de33482b30c9d26264c48fb103f23dfa4c4c1fb03fe3dca0fac1f5131208040f98f9a931307d47c581f71f6507d60fa820303fe3e4a4b4c2a505523dea4b3c11906c1259610381e48f9b121c3e647519006054c3a849638d0611fa4b0d4f3293203624afcd8b1da205bc73349538296053465b480399c2200a4a5c12b025a2a2a49fce511da6058c6ba492f925e05d40af81711aa124be41d815d02b6356a45dc91f1176056c0b08d66923f247c45d89f6923f35ac723817d1dbd20364068da7195608e46ce490d86c600a22acc1d90ab1153e1b3854e91f70d8c22448ed8982460a396c0bf0e5923a62bc92f28b270484062859291cb102c26e84a491bf14c42ec85bc91b7104c24d844891af033c92a48d38486231e0ce81c4918718e43268442918316d41f248bf80960e7c59a48bd84ae033c08d908b23c6211237cc6f90b2122ee0ae8a2e917301b4a6048b59ade3b340b18e4a916337cc769814f19c507a67a68e3902863c120d1c1a303d122be48e80ef127922b6075915d02b6058c6bf41d784d2075a455c149028a381a24bc393092d22a605c8072914f04ac0968a96913f222c44f8adf09ba2c0a452cd3b1e1a052472148a38bee0f92450c15502a6383a44fc4df1595219e7c38867046208e468b486794f63422379c6f324f633d2379c6f302a2219a44ecd291c6a053c7a448938472224629d8290911b01ac0388286901b20346cf82331959222e26c84d709a62b4a444c333066a25e2442c031005e00ac683488191022ab4a548a6c910322044cf8331148122061958327131d21ee194833514991ba64d483331311140672e81631b01128e19a897a86df167431384a285230dbc4b2850112ce23ec2f6891f0dd2252c26f829120d90dbe1b786d712a51ba61b7906912a50dbe374894b09721ba44a5850112ce04a40c8887b123e0dbc276893e90f71ba48b5894a8dd314044b386e90642166c3c991f123a2259243bcf831fae0a9c71646f38de638b23bfc32d09b204c450f46e98dd247c44b246e9923e14044b386e912a61b644b189610ca649f2374c77f12961ba44b1477f8a02259c48f867912c6194c19984d9032248bc8e585bf0a0a0fac26084b90796095c7a64737852e071a374c91f0a02259c201892f09a219e432991c320761cdc49f812905ba2434913831b0fba1ba43cb902f25ba4c0c4af45018a021b4c4a945018d9e1b444b289630ca6140449781d10fae4194995891e8a030cdc28093cd127d1406280894b066e1b3c4b289630da22584243889b2986257a280c3370d9e25944b186530da207443ee87d70fc21dfc88486e509a64f3449f840b0ce2121c8be44cf899e41ec2ff850090e714143ec86aa90e3193c221835b011521be1cf859690db17aca324767890e1d9a435c22520ad21a668f81531e6d219e7038153198521966ff815319751a3e16d86730d1d218e0aa8cf08583084410b82c087470e8c223486198b20c9c198897a90bf084c107824c8923090c1dd4389820a0e2422a849090b70c1c32590f290af080ca844833840220ca3fac46526451f56320869f0fe9166e26887ef0d6e13443f794f324821b542cd47b3851e1f522cdc4d10fde49343f0859a85e718bc179459b8d6e43c43d986250b3642d4542485582221d3a429c26927d5213e07480230389213601580311a6634743448d308dc7175c35085bd21ae08ac3718028909700ac0178031005a386465c83bf1c2d211603c81369083423c13145418a8222a241fc0bf050d15b618a856c907b176490e45418b8e454c8a1802f006219642a0400d801a42aa315c00d0c550d86006836090730034a6e4837801a536a1bec00d06f920d6006944e90630034a66482b801a4c1a3b1c00d0ec5209e0068cb48f0700343c14825801a3eda411c00d2589208600691e0903f00348ef481d801a437a13cc00d04f1206e006913a903300348144817801a43f240ac00d2055105e00684168fcf00343f34029801a00a2039c00d00e5204e350869f0275204600685d325891f062f687c0901f08d484a480d846a08c4653480b84a6089c1128136901353f4198832b149120163248ad1011514be2e3865523da14bc87748018d3a51d23fdc6490c7e191431b94a68f5f00341d387ae8ab70c942ad45a38172168a2b2c1230ac91fe6052887a88c7193423147f78ca654323e0c6770f811fd633294e28ecf19f43b347458b761d1232fc0810cbd1f3e08a81948f9b137490d45598ca615623e4c38527a9103e14a806483e302e404e40cb83e2032a1d6c40f0759107620e94bc85b3107416c47c789e219723e1c66924011c9633487248587) (q (ReplayFast.packedGroup 6 0x10cc2188425085e017c37588a9020e01e426083990a66192c94c8c9101e6004c09d4107886a146445486eb0bf610c4219842500be0ee4217808f073214cc2989299192203cc1a5834926e62882079d36d0c7a16e432585310d3a42745ca9079173e0d341a18b1f0e0e4acc0799365176630446288c71020e01dc185874e87330e6421a805f07724acc9494399886a017c047851911521bac217842508621a7435f86c30c9e4ac41118399024a4a2424f836100ba2f421ccc05f04821b1c615834e80bf10d4218869d00be14cc33f8399252a1af437f83430bbe202a35ec05f086a14648dd928f0beb10cc07b43998bf610d402f8399237610c42fa8533085e1a742ef823f0792291c1e791b88a0f055467b43998d8e10d428c805f2376309a07bc7511006254ca288dec80bf10d421988b701ee0d241a18c3f0bbe03dc21a8519115210bc02f804702321ebc1e4405f916e45ac21a842f0bf6146494c870f115203dc1a18b85185610cc02f813b0ea1017e07b8343086a14644548349182e22dc8b585df085e17ec94c870f170a30ac37586cf084a10c421984850d7a017c15383c907d60e9c44a81410702141c1cc8aaf144e30e244ac3430d3a225235ec69d170e1af411f4c3fa13a19048804c3da7ee34ac0a78e3698730c545034b85844a47dc8538641250a2e1207bcc2b086a146445486eb116e10bc2fd92990e1e109421884330d3a30741268c0118721b0419b80f70c9e2e5414c85df22d6525c5dc8751123d30e6600834f024a30e261dc15102a633125f3c30d0636292a45bc435085e10c4219869d0d8630ec1a48be7057622dc11f4be78bbe0d3436186bf0d8e1a7460b90d707922f9c1eb9391107530ee21a85190bf64a6445486bf0d8e10bc387842508621a7460e824d0c9e067c5ca8299069e4a3c02e91610bbe208a454c071252d141e28383999eb23d4c73b83991ed5141e5578b130b86141c3554895977220ea32ec5d927b110d636984348923085445444358bf210d461d865d086a124433f844b076a413c54c44918bf61a742fc865d175e10d46159101066e485495985df22d64a4c44a85bd0276124424f82230de201b42cc81e5284a304c5898191123d197621a85f90cba30ee08f8c39912a127a619c15319cd2e767a38cfb029a3b7232ec4350bf21a742fd8baf0dd6177c44a83cd0b7a127c1b58363044e088c03680590b3200a49779425209e2ee432e48059ed23cbc2ff8f5c886b10d45ce86350b5a022c402835b11ce0f125cec6c7185617e434e92b30bbe16f4120834f024a2ec45ce83e4886b13c435f86c7185617e434e85df17ae0f3447383d7086a2ebc9c890d7185f04ec41d4c1ba646306c58981911ce63d340b88edc861f0c3c15e4c2d84b209746c24c2b8a4e1592614c01f039115463328531086e1abc2a84c27a51e44cc24f4c25848209242de4c1d8b5a16e412946af823e034c94186ae98373da469e81532011305671781431de9304e7b4900902a23912606cf270bfe3d0a600c5ab29112fd66008bf51c193006a0a815302a2331a5fad2fb19f52d767a58e1102aa33fa07fcb5d01fd2f9e34e943097bf06445894427884e0f1a07bc11901ed15ee081857a97af177c1e54a298bfe402224ace931fae0b347ca424b84961252513c5fb145215f45134bd18052105c1ac4b338ac619940e442a7854e37f470182a31c092abe55793fb16652f3e5e78269052215f44884bcf92fe15f44c14bc58756447a5cac563250a2e525b7cb6f178903fe07f8de10206380a5e6c3ab0b323ef40368bb083d707bc0f581f497970e0454c4a218bf614cc2c78a2096df02bc5b74bc596de02cc0558cf6978700b4017802b19712f067948f3102fe398a5b6c5ff16d92efe5df815b02c23b225dfce5f02ce3c3a596cee7165a0a425b2c08b049a2d9461a8c45112630525dec07d07cd2ede32991bc97630e748614baf8c6a201244dca6f113629ca49fc2c9059a3e6241dc93f10752db65b68d92973b0e9c5ce4bad8b620f125d4c88d1172127a5d3c1711da12e3601f8b8c974b35dc0b18e52969f05ac6a74b35815e2d3a497c5c30afa2cd241dc83b125e35ac0bd8e4697232e447044ba395be2d3a5d0c15b02ca059c7834b5d820e2d7256fc0b315bd2e769e6849e972b14dc3274b9383f6080c7bb4b919c0217fc70846fb805e14ec1c8933c8a5b14b437d809a971f0d5495c4b8d808200f46a94b87a70e0834a3b856292db00fc5c342a9971a39e41548e92854f25b415282a71e252e3615282a71cf52e2e01e8d648b4b102c2d24b8997123bb40bd8e4a971305d40b78e8c96eb13f427f8fd496472dd45914b87807a35425c2c05f0d992dee101874c96272c4c00540ff8212041c07f8e64915301144544b7596ea05740ad8d3e96eb37840b78d42927f24bc49f816902ca353a4ccc32513312dbe5b780a90162344a5b7ccef015a3caa5a5cb4b1b0e02846774b6d9cde05f47af4b6782c6059c6d74b5d821a04046f14b5b808a02d40394b57917622d25a7d26b1fa636aa589c57916251a6e34d86da969b361c731817d1e612d2e05480a319552cde1d5849e966b454c32c926c964735046f681631bbd2c0e914827295bf02946c94adb82c6395a0d1c1a320ea0b0a07bc69d01ee1b0495a449789fe125a568d01f09fe408a565c2330521) (ReplayFast.packedGroup 6 0x101c3c583630cbd32c68008f4709fe3ff2606ccb1181a13ec27e901699633d8c7b384f91eb932b60ce820d0c6132ae1118028981b407427f9020896b105460684b49953033ca484c1f8d3e445a597cb2f155518566cc817b1ce9182e30586148717096c1c546fb81161bec2a28c1e959327bc89e8ac8994f3c1c71d81491a5d328621792a298fb023c44a4b1b96362a8c2018a62965f31f45974c95992a383c67e81491dbd318e1968c629937326c60dcc1b04b209746544c1b983632ba64dca7b0292326c12c825d1ad9326e6ba825b1dc929ee53d8e1d04b6352264acc951bf205146644c95829e050c67446158c2a16f2648c17502f6396a647ce4d1ae2058c7674c8b87560e9c3114c89991205940b18dc899133abc0b48d64815f02bc0548d16990b37fc12c8e069907022c1c88385190931f62018a6a98f7011402583e294bf2a6c4df914d14bd0dbe355836f0d5131e62e8946098ef171c1484c67803e52aa631c33513453116561832913d10ade24d849d056d2e5e2e190b29713503c6228ec502c637625c1c1771b192dfe5c48c66969f16bc1e4491f8806263a451c37f11450dce3a98372917722ec6c88e6d02de3b5a45dc8bb1af2058c72a48bb82ba056c6af45019176247c2808167169d080e1018c0f17a605dc5c1420384062fbc0b58b7e840705740b08b9683fb07f410181f5058a3db25ffcc63181e2f4c0bc8bfe98eb035492a4c738bfe3742638d40d28252e8e9038ba2917704a445d4497821e125a429c5c510a51fe60f987f88f2313ac3c84b9383fe2e4a56fc0af15bd153e332854e891f179c2474c6f8386474a38fc0410e3d18b6196862c8f7319bc3dc448189a61202419c0b3106520d6341883498cf36a46aa81711add318e631816102da2f72631cc6f02be2fba62ace7d19ad312e19a832d0dd131160b3816b1ac930f68068f6688c70a642314c398bf21b6a614c2c9058e3a1a60dc25b1a1530369e284f4901319949344323901230345638323150d303640489ec97db198c94d4bcd9ed63cc42ff8f5e814702c40518dd2977f401c78681471ecd1af65df86bd1c1a051c6fb46bd977e054435e4bbf9c663d1c0a18ef8975304340808e9a974b318c0a38bec974730dc0f6829700c92d9e4228bf496af41cc5fa4b4d8b8217141484a31921a07322b9ca3104d215ca0d0c01f034241e25a5d05b23ba0c12212cb4b084a05840b38e5a96973b7473981731ecd2cd666e8ccf02e633f2591c0bb234d09e613c932095b72aac1868a228d5f1abc7b4430b8616508a55dcabb169922d645a8b4a957f2afca049412957f2afc0a981511542328255fd40b2082227255dcb6728023a422b9c2910ae62552523cdbd02c63a822ecc5d9185128c64e48573138d24c614d8028916b02bc55f48ad8292052c69347378e6e06c441344399b0610e478448079bf6055467547518bbe094a21cc25f1dd110c659a8ba283ab0754218815d15b510c66bd815b1ac10b8e1718e571af605ec78042e388620b8c6b0443182ea05bc755442980ba016424f439d9b1e2e940ae815b1ab90c3e45a830f02ba056c6aa430f9b0e05bc73141d59cde364c0b78ed881e703cc4034107820e22b40ea915c85c705c46e242bd861e0af43a88fc480bf17ec02f86d318560b8c1d3849f024a0e748b58429181a04ea214c2e3187230ac02f89310bf6017c3698c2b05c61bac61c88a90d3a10a47dc92990bae42348ee80f6885310a41a1805f0da630ac1ce82e3074e127c0928119187222a48ab890d123e2c8c9438b57148e2efc1528bce885317ec02f86d318560b8c1d3849f024a2ea21cec6d305c60e9c24f81250bf61bac61588a900be1b1c143834e85c730ac02f839d086610a41718abb17210b8e369839d023e127c8dd84330dd622a41b08b37085210e461585f900be1a7436386bf05c60f9494d8c1a873b0e7421886d30dd617e48d383e68863017c615839d157603da212cf0d02b63b121cec6d311521bac2fc805f0d3a17ec27886bf187a086409d915b2742438c21286390c96036c14a8c450dc60f945e6839d03ca1c02213c16502d23562212c427086210942178a310c9d109e5d78426987b017c6158c4b0d8e046462a8c3c98b336fc0a38d7e987b17e461e4c5587b620ea625c6d30dd622a41b08c2b0bf2017c61ec3e512634a6c07b4429886630f42148439023e17e4067908b1896438c09c829500fa41f449883e498a3178c3ed4c4b987a04ea5decbbd027131267ae8e3d029e34d2623ce7302f6365a622d25325361bfc621c5ad01160d6c1e44c3f9f7e200e4018f2e986730fc6198cbd02a6387a61fcf2719de05547004c3d882a527a55dd29b25250c2e55d830b1ad130ee21090e29867053c0a88d0e973b16c41e44b91973a2e4469381451df12e460a38c328a0f30ec2838b908d5f39140a78d3c85c710dc29886af05c52e165c28f2e9873148c4734c27827603da606c33717532ea41a74b5d987a2d725cacefd1c6e05246954b879f823c9c0b38e8a970b34540a78e22963f16b41e24a479176502c72749538b5a0f32486c737213922de6068f4a912b24345e847378e6e0aea401c1531a291d4612f8f8e8e1f088c3f346bd82963b7221ac82721390e6684e82bb0c96092a185c1671bb9041e4568e5a81e7457c6fb8145198d017e2fd84350a32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d0a5fdcbd917f5218e4318e0299ab37940a78cd49b9f05146924cb799e632dc7934b4f98862d3c069496992d238541518e269b4309746d04d239dea38bc0a48d229b932e641198ee09b6738bc6d98f428343348c77a81451e85066e0cd81a09b8f08440e24dc59c62053c6924db59b6a051c0a88df49b6b3b640a58e089b67053c69149d38af215f44e94db1a23610cc23e4dad9a8e050c6b94dab89f613e47a1413fa63204fa38fc0a50e3d34ce7788d331fad369e98f8da69a533bec71a81491a5136a69ab80549b4710fc6cd4511817e14449584d7b9af60f0c1e084449b3f05247194d7ba5fa4ea46bd80529b37046c8c74d0f9c3e343c0a48eea8067177c0194d7ba4ca105a0cec253049a067420b912f089135869fc84448d1f121c3474cbb9ffe13fc7a44c5f8da201520ebcac512e601544f58a8503ae2d2262dc5711b352ff632b868e94270c5465d44038806269a4bdccb906360c544bd4907920e284a504c9371af6282249bc317061a0c6c49b484990924d124bbc977063a0c6c48a449189220f9a5edc1431a952dae5fe8bdb18be051427f8b6b0772316a68dc01f199126f668d92591e6925f64de898d137e25f46b089c09acf15e46b34d9da5364602468c1a911a1361e33b8d869b37455c6c14d938ca642da483c31b063a241a202c405147f17441e54977947e0c5c4bb4909863a0c6c4844a1394260c5c4a34d9184fa117211ec5c504d2087411e4d8fa35650da6c3c66d0cf2295a6c1caaf27f935f689c8ac89af70c3418889129af318fc224468b8ca61a2a201c997080627aa6bbc7e921820cea6b8c31513fd35be9f093fe9373419488489b91ad304bc179c2f3285116760978d5d0b3a129a6b3d49d27c2214a6b0c57925b933262eb8cc89abf429c41087249abb1a9c3eb9109025e129c25285a90c5e4b324dcc9b9229a296a664c36b0cca4f42438c63d10e1330e32991a5249d2ec608f8bb096074dcc5fd48b183fe2c0a455c6b90fc64b22450c8b1115633d40a18cc2913b22744508cfd02a233226aacfe11d620b2c7d34a7f84ba097c7c843e98b6629fc1f44d458fc202148ec4d319a623fca565cacb1f6934f67798e2d0292348269dc4c3278934d632c84da9a6334c477e4d3382ea36ca698c1711d512e4e68d8e2502923bc20fecb9303fa3e040fc8fb29a3f326c7104c0d9da205cc7334a8b981a2a2c7a74d1d96ce3b4c0bf8e469613362c0bb8ed0840318d43248b09011507f610081fc9a333bd47f581711d413306016802b198121c631a864b0c9221c2681c20f03892e666608b991a0532466488dc91d5e05bc7824c91992235fc0b88d6482831f0c0a084349a2f345c68c8ead02de371a68cc17102ea358a68acd151a0e05c46b34acb9fd23e0c5658d20901f07fc407458d8b1a162c0394d179afa3c0c0bd8e589a2b05d46834d1382d205d476e4c0d95163032683cdcb1e0e05bc7584d01808200f46d246959a02057c34a4d019e0e05a46c04a8b95162e8472e816d1ca1337660090a2977f16c42db862296cf05cc0bc8e689517057c0ad8eb0927b05740ad8d588e1f1a7c38791168e8b2a846a6446788ce025e04b8745113d025e04b8bbf012e3d9c49e916b200e235c0a98d3a927b33748034803882e482401447fd844a2ae23c3ccfd151632ca3b7cdcb1d62058c7a74745812e459a22ac7eb0f2e1fb43d4857d0f6e1934a694389825e3be2093c57d0f6d025e8f88097024e4acc5c84127812e13d4829842301f6041a04bd103024e1d1404b83db07ae11548008f471d4a3ff47fb839301620e243b7878688ab0f6c94d906b10061ff418e893d115e11543ffc15319b11ff64ad8add14d608d40778cd8812f440c093874516ce204c26693e7188e0c8417e8d01063a25743fe87ff115e23e46b28e731d82025c0c7815319b241cc9f1878b282e3af44ab85fd072612d4135912a9a03256c56e8a6b139e03bc739815319b241cc3c5941704d22c9a644cd0106360c744854b6796ce4f9c496cc89063a0c544964c8992b60c445554b6781aa4c8c5b34745991213d468387449913440c68a8d12988f322462394549a2b341c27a4d13824e220419c945495b72b6c18a831b140134361d991b29a130d240324d07844a307c36d485f869e217c1754d0192b60c5c5114127a3e2049a67fc10519fd302e0608c0a99ff0444732410d821a040474c4cef99de3752605d1dd07752e965d28c0a981b3b7c0b88e74919729b44658c78824f303409384f499f717ec36d4cef9ba213fc6cb4c0d981a0fec36d4ceb8c7e110a670c06f05d533767b381511c85049e8f881268e8b4acc03e874499a7532c7f74127824e1b6a631c06b29ad3116908892695a3318c622499995a23da2374c9990dd12186444886113f52dee0888b7a998b040c73844079ed2376c0b18ec6824f049c87488150d3e101a65ed4e1264131de2e58c7690f70cbc43d41278d3e105409385d120a60fec1e593dd108a52d43c54cbb863a24123a2c1370b13033c5fa44b58ca6491223bc9db1322268420189d6824f09fc2e984150daa1a7c60f85f3096a507ca4880d5019e1114223835b0cca515c1fd8c7929b24acc04887450ae24efc23b858900e6049c19f8cb10cd20af465c8afb062a268265cd09f134d11567398f5508aa3d8a65bc2331e2532d60b18dce880f) (ReplayFast.packedGroup 6 0xd1408d935901d2433c05b8397126e0b7c21e8de085bf475408d86db01d2433c9ac809f016e0e5c4278847126e1b6c6f08023003a08b488d8dd1001217ec34f8433087e4bbc53e82df0c0e184417285bc85bf22142ec8acb1a66374c19188610ed60b7c13a439780461a7c12681b119ba07242c2843887070e0c2ca83968bb307fc0fc8f7888e32efc2b08698887313b434243a7819e21121a8d35b14d10d0606193588573373c5178153028e33920e6c34101ed06963198d788233105c4dc40d18bbe0ff46fd83ca816b02f4a5c4033827602d427a8a330d9e1b4435f86c30d8e04640c691d5108e15941a6834b034a03445b58033016e073412acc17049a02742ec8bb8806704ec08c834b034a02d451984f50d9e1b4435f86c7069a03445b58565108e47540c686c30066073649b8d0f1a4a28cc27a84cd040206743788599172a1a240058055169a17fc6918873079e46e46c1419d918e43440e640338aca211c8ea813b0106177c019866522ae0dac32e889703390346423811b032a433c07480b7004a0344299838113c5034608d80e923aa06c449b8009109e03440ca80b7219e211c09d8d9b1b46001c3328599159634cc2388a291ff906c60688023182e093400382b91665069608c80b50aca13d43618a3326b6069410080bd23ba4d6c9588d60834b04649ad80b50aca080408c813b016a02f43e792b309ea1b1c648822f02320d3405a84f50d8e1b0c9ad813b146602f43e792b3032a03f402c834b0aca475436886cf077e4ac41dc8d7b011e212c1258223157a199406f93cf03fa0d449ca8dd3171a2df45bf82e30bfe02cc99c91af08723adc0b78dcc823302d427a86c70d8604ec1d381a50dd610a445485f5256620ec08c89670f5e0f920d2c3a7016a13d436186bf0da21b3c519813b11962e4407b843f087a06941eb83c9169e177c45c80e8834b04ec07b8b91085610f421f81a5126e2fec45c918e834b305c2ef81b1231e034c327823f04aa0f2402c81a5079e2f42465c3a7016a13d43618a330276309495988ca984b1af41008510919702d427a86c71195238e5198c24874f02d427a86c70d8604ec47188a90dd60d3c092849f06c20e9c55e85f58bea2e425c9c68900a9238e05a84f50d8e1afc519813b069e238c5c880f7087e10f42159197023a463c5a79191163a0b845ec8c1d1659238e95980b509ea1b1c1a792eb016a13d43638c2e81bf105c01492fd0c72037a05ac4f3016a238c55a80b7017a11941a28b93194347c436d4b938276328464848e389e6238a5bec773092a16425b5ccbf1725238e8f888e2900f201c69848e3816a0d3442391d50db6238c5b587cf08e61d8c05b869896d747542098963155331e434992a292c70dfc4b14a05a54610f4a2b48e38db602d41a683fb017a1f3c9ad884723aa33842098c7908fe0dfc4dc8594919704ec45fd11b10751be619c883a816b47c405a40c1868620ea05ac0b502762e4407b843d25460302238c6f90b220c9450240b58276238c05a80c189e61b6a05ac471069204ec44c80c10d7a047463c88cb07f629b410b80b50d260dfc34c40c18276369c20983b918f20304670847f117e0ddc1bf89b9275911c609d847111c713cc23086db1afa1af421b8a6c88e313cc09d84cd0db629a4310861704fe24dc4718cb116d62aa465e40c1818202d4033806900d604ec20984cd0d3211c41bf8b7d232216526d3d11b08e6367e35e8d7d87724acc34c4ced9ae6058c7274ce18be611c455e49c78ed6369a432c86502aa33b2297c98f139e27244e8852f138d176e10b8ce10b31132626485db2839337e11291dc892b37f424a8e9f05963e7223dc4131b3e487c23d49b986d61994224495d929e09a44e041dd83e6096c3fc81dd0e521cea4adc291123a25744ad852f12a9238e440800b1afa1f5c81889b9249a2ab22a0c54111c5332e2098db0997f32fc0a681551bdd32fe65f814b19bd201e403814b029a332a6fec49505920b1c7414dfb887a0f22667cccf02a6051c6664ccf999e05347234df597ea42141a74c29a1223fba49fc93f18523a6a6f8ce291e7605447ec4deb86962fd2201c40313dd16362c691569bcb174ca174de19b7e3be40ba8fee937b0d145c84863937a4fd44314cf19bca37846784de5828e054c66f486390c63cd26f0c14d1d9d3686209847e9afb002c9278b2e8f3322043cc85048ed709646d045ef9bc22efc8519079213217bc3b54bab8d422eac9dc4ac99f3a3ed412d8dba8f331e646be83232062194c5644de3863632e26dec111021238c26d5c0a5016636f204cc11d013100167a080051e950e5e1cb838f1fe932ee7fd8dab197537860cd91b497574d24125484ba6da212c5d5824a99e700f46f040059e363c4c0028cf29afb1e6c3cc90c120621aa4564d1371afa2b2487a89a69bc3097413a427984f20d3a6efc41f053a037a5f6c3c727da2fb49844d9f8c6618dc23e4d279a4e367c77c4ddda9be3a926ecc3d308f5375627c8f2c9ba737546e9901b0722403a6dac20f2762072497181c4982b36d460a4dd587263752509cf5b0d123d82504cfbb07cd00be016802f1c2524de5048937142533fe0878cfe9b9f3d146e78ef699ab33547334dd5871a0e548094dd3871e0e5c8084dc59b8a3d126e8c03f007a3562692cef71a4a05247184c15982a)) (q (ReplayFast.packedGroup 6 0x1400790730432091c0d8834e801f43a4002400d801a192c00780050b720c1a061c0c305920b1c6688e49028a3982061c1d10596342c78e81451dc90036006800f000a030c08d80e9053a0d1418140c3801a446c0078005018620ec2d186b4818709441168004801b094400780050d420af442391d5255e264c0f283230d9e0cdc82d8303060a071406186c30c720a742d891fb28922dfc0af82d3121e0034a12854b100e2abc18d8bce801b16642cb889700190c8e1288ca08187030c14342ff9802093486581c8857b003c07b42518da2001400786a10ffa1b541288345069a0c0c18286390c8216c42db8d9b2892001400792af060a16dc1158303053a47540f281c5057a20d455442d3892a25e46e488f0857b264c423928f24ae345c0af8b7f057a1254644890712ee121c077833318aa23fa15ec9951316121c4c74251801e281407b41fd8d6a20ea0e8ce6919ae0514728415f99362dfa031cc8f00c636240b78e6480c705740ad8d56807b2d649b7400f800a003c32585b9060247c4002800f01160d6c19b92a30db5003e8f88005007a12b40fe82bd2616057c8ea884729d24e848ad8993001e030c40d8195117208948fb92710c9a26e2007c1fd23aa00f400282bd02be1b6c36182d30d7e475442384ad274233242cc800503ca509407681c529d2438c8ad81290d421334279928f15ae0e041f283eb0762094417f92791042193c328800f18b62c4c85f87d903a1003e86780fd23aa211c2cc94250646018c0078a7b02aa306a191cacb00121dac80283830645057e25693a121c6456c35085f30ba21b447c68029053a4c2c0af42bd868a07f2128c3d506e107f68f882bd20d6001401e81fd057a1b6c36182512116435c45c43519ec2054c69b43239ba23f746958dc31f1207ec296425184a2001401e81fd057a1b6c36186bf095a4e8400286a1099a13cc86b888d11723324216849f01da2d7419183010b7a18e432683bd08910c8e21690e324f253bc37f94250e02194462d8b1307ca42dc1f59492857b47c401e8005095a09441a78db50de207f436d86c30d7e4214619824d2742133407685db16ba2f3c15e87bf0ad50af62ff8b4d18b62f7c2b9831b10e50946002803d03fa08b619b8ca083fb12b49d090e322b61a842f985d11f1a00a414e80d501ba06c408e906b0da2057e27a83fb2546057c34c411d895a0d3c36892a309ea10bc1b4836b18f2258c9d6403d823a08b41a691f12616475400283450db61b0c16986bf069609448ea800526320714a7486db108e04a48858301010241fc22386650b3207f40f2803d108e47542cc9425057a4a84031cc8923aa211c0c684cd07d61d8c1e7850508fe13c43ce879b120e1e5c872934512f900f642391d5010241fc22386650b323f646de8bc31f7e40047198dbf2012018c4f2803d0e990b4e8fb824d21964a12128c6db068a211c9e6928e845b04741a6822d023a094400286d1069653a48ea87fd263207145e186d50bf64c2c19182d313120d444bb81e5072d0d467ec8fbf1b7e0d446de806319e50c8e98580050da24c6436a87fd23aa53a43c481e5064625dc1cbc2d3057a222418b831b12010946002811d045a1b4498c86d50ffa475442394e9031a13341f5876307ae0b4c19189771912079406c88890cda195c16982bd0a0a22248e58317120108b61a2811d97ea422c11683971bea047481688b8823b2fd41168397019e1b6c128811d17e90e5e11682eb8d8e3282116cbf5223600140d88df5041341ac62341b18d420bf43c541a18c0e18443b4415f887611b208ed11b188d00ce1cb815f174e399a017c22721e5001601984b923e20014019869f005e033c987917710e247e43068617292100be002834d006613c40198005004600bc08e86bd0d3e09fc26285d1126e2c0c65e402f800a00cc011869f095a41cc122824104fe0d2401784ef0d86238c46f8533173e18743838c12805f09fc86a86da804703dc2568bf4800b00bc00280b50066008c25c411d9a761b6a04ccdad1b15008e017833f000a211406a8033095a4acc6234005805e00cc34f834b070a42148cb811d1722130c21f843d000a1afc8c781b10a622c745ec8c1d042e2cb2002c02f070a42141a58b9108660ae421e8033087e465c00e80230986047419f869f0db6217c1758099126e340c104948715964f945fd8881045a068427f8004845b08b4305415f82ca057c72743979e7e3a7c0ad8ef2836306c48c7893717f50e161a58deb22ee03da028c8eb00a225ea017c03309e200ba195c6c7069d0b7e1c2838f18fd00be0178ca0812f36ec74f816f1de500be019802f09710146195919f0636128a017c6d505be211400b8a6904ae00cc8ea869f254e00bc1219116805f00cc53482df04ae211404b92b3141603f405e87cf00f212b41a283fb1bca01442b8802f06b6174c47685ef057a32e457d8476805f08bc05e8ab50bf600246e8802f1b56176484a83519ffa0e4c80042df806612b451f8a69108e47543b182df006612b436a893707ae025c1a2832385a636fc0bd8ea485bf00cc25685d3079629a401991d52616174c256818d012e13341f586d510160d1497782d30f32218415e8de2812f0b7c019869f261e12b4438908b00b253a42768096821b33fc0868cc51e710b7e0198d3b0db60d440198a6923aa) (ReplayFast.packedGroup 6 0x441a680b30022010c20085b90c9614c429b8005027e019492f80df00ee0c048bb4077887201da09fc349002102ce20080050086004432585310a6e0b0406f925f1a11010e00884010c9614c429b8005007a497c16140118802001400891ef0802010c1a5864b0a6214dc13d806480870044200814500860ee436780df00ef0f3c219863d0c9212b44c084f4808710040a28043086616b42d9862300ee02cc2d685b30c4614c46088bf9180e28845c940778b5a16cc3119369016609d2021d37b002301dc0088401069604fc2d6808b06b616e4325853704a647543188042827f0044200935b028901de0a28011080214c41a585b90c9616b429b935b04a60b3c021c065000900460a284330b5a16cc021840100ee0cac31183cf03ce17ec0d78145011600c41ad864b0a6214dc00282a100ca083c0e383b9285607bc1bb80df034e0abc2498577002242a409f407780860514298936904ea0b941e783b9145a2d944e685b90b5a093c2988b65071609d403b81a702a6043c37d8b7885cb051420085b30b5a188c059c0b305834cc462142758b7216b4127808b06b614c41c740b3a7162f8c1fb404388020b841b480b3058206bc29985310b1e17ec04580310c9614dc0028065059e08441178595254e0e7c13a82df008642540ff8c5717f10b7e5f08c0285830b8462185b9028a4da42988533275a0e7c2d6824f05c24a6c4f14145828a10048f786d50a6214cc2c78281085d05161008145080218f42d986490b5a0b04645928f05be0dfc31142dfa3aa0b92160c201028a100429885330b1e10bc1408c1d017a2ad2140c64b0a6214dc21681ca828b0b0420085b30c9614c42d68537028a42741958623085e072c107c3b9183905162008201058216cc2d68125028a322c21782df163a083c14041458db61b1c32585b9060245dc0a2442f8c9610ba21cc33722ed0b0610084010c960eac17282c100090cae19586da885f0b0c00244018a3a1002216c2df2139100629084010a1210b41e1c3c301bd10b601e84018a1216cc95993088787124c29e43bd98ca0e8e0458531193e2ddc4498c22872f08c411a8b60871f2fcc7738b4305210e2e045853116d230644488c6886ef01dc5fb80ab16bd0b7e045835b0b5a14dc1078630816701dc60280b317ed079e16f808a835f06bc0f38c0686d3022c1c6838f190d09ee8ea81c684eb30d45ea814717ed0336066863d0b661924299853508fa4efc1f041a7834e301a0d7c111021e2fe2020c041007e2eea0d3cb7302a631720a2cb0326e64d8206fcbd91681008e01180050cd2037c35088d908ea1f0a06fc023008e001406f81a1034e16bc5198ba508ca11cc1fd83bf11820514937929b23b631f20d3c0050cd2008c23a88d9213a0a6453c80df1b3e068606a884481bf037c078c8d901ed037e8bb88d917e9008e3688022802300447998b7b1e4900460fa8275035e2dec008402381be008c002866901e21a8414a9403060e4acc2db84b9181613d42368698828b191405f866904fe0a0c94d932111820adc1bb92fd01ce2e6a08ec021277d03c601192b30df2037e0028669072e1a8414a802301e2117c06f88d70962033c28591b7076a000408e9073017e09ec41c411d80460e5c06f80cf0a1601e4002866901e21a8414a845f236e0ed400084a908da235c5d1811d21020d8c44a865f034d04760028023072e037c46b866901e212a45d186d5019e142c03c86a1052a117c8db83b5000211b422784b125660d3c17e81a10ba20d8c44a9183106e065c08e89991f9e33bc0c88f1f07163d5208ec00b0a5e256c2038f9f063a2c62078c0df019e142c95985f31132051408e846681bf00145b884010f861a84959829500f219a483f8369077212b427a85f301be12a4236874301e10e5e0118079000a45dc09b941f25660e9c00b8435070b0cfc6234369888e0e8c092836881e303c431143839a86055465241b1827649e4853413f827e2dec3448540827f3fe42a28ff480472814011411d97621a62011c00501ee2fd401185d1036204fc08e827f0692183433387c3001904765fa80f703620d3c0118813070a456c08e88210f1506c60d891768703017402d82e4857f04ec00588a7057d0dfe06287cf079e2ad423f43718ac2163a1b4c45f093d0c8e51990f285a7484c2c842798b6e16ec2d88ca884a3105c22340df88be458a006c64701b6525a002c005001a037c29985ad0a62192c2dc85b3060e0c04128907304324f8c03580690b2a188c175425181be16e43258005060216cc2d6800d23de1b1c1a186db175631e206fd1f1001f003c006800504f2003c0028251001a037c36d92af0d424acc87483b909721dec1e18cc909ea17cc34c88a306ee1654288862281bf037c36d42bd817a0d145a540df84a20034007800525664abc1dc86a109721a6444c878b09ea1184239822b0972037c1bc84f484a3003c006800504a209e619b8b4b00d6015c033808d017a091c13c4251801e003400286a125661b6c3c588990be60fec5368cdf10320f94034828509ea0dfc3498c7883a30cdc41d415f88c21a620a2c6a127c608941dd400fa3e20014006800f04ae177c05e8cdf00f2051419b91f701b61b0c84d41458db60014006800f017a337ca5f400fa3e20034002800f0db60cdc36190d720e6117410c400f801a))) (q (q (ReplayFast.packedGroup 6 0x1b6436b89d91386279c2aa831109d61e444f58a9925660db41e3835b253a1e8c3bc9065058240cca1a89e08aab0bb44e189e713de04c42f2919f06221e3c8ca86bb0cea541a093c389098e101436c8126880b0fe45eb84c91201049e1c4812723e22402093d2b30f220e248889069098e198c0478363024e40b44f74127898e049c81689c2824f113419684df061a47c44c289d9105e279c41385c129e627ac3368126871310141769069098e04ec1c445458afa2bea202d069098e0fe420287910aaa4acc1898bd711ed101683489c5222226ec32c85c70aae26fc2f984c7080a4acc98484cd05da15122abc5e50c59155688890691376131c1fc879113824acc1e3840506b624bc4df454582760e243b289c487130c541c4437f844e32aa044cc2d011105760ae8e0f1a8605dc6f6415d86fe35340ae8df886ff05ac0b08d4082270dfc26f84e1159902ce545811301651506a8280288a7b086c2db90f70d6514de33992468a6b06bc77d43818826512a010d41f004100be379838111390046008802e8a670044304400f8022003a006c01100190676008819c8647004419145318022512213cc01104f1008e00880228a230044288452f8022463a296c0111abd149e008870e8a4700444fb450780223432282c01118151316008860a8987004460f44a380222e3a24ac011256d092e008824a892700443714475802211d211fc011047d11f6008880088ef00443864473802250b2237c011283511b600894ea88cb0044879445f80223e3222ec01121ad001e008800688a300443c5443980221c92217c011273910b600886fe885300443074401802211ba1fbc01124850fa600892b4877700441dd43cf80222ee2069c01101a50f0e008845e877b00442de43a38022193a1cbc3151ab90e4617c8055050304b4140438f8bca17a45a2438b862a0c7449a438386ce071a010c021004e1f9a1c0c17f19a9069e0d386f285df21ec374424f849e0bba1bfcb0d09ba2bc21bbc3150c5a1894314933a86e716c4180436986664b02195c12d02562a7a17cc4df0cda280a021c5d3044a010a177caf709ba2c42172cac5062225ca170d32b0b210b7e07791031ce90b3e33785791ade155a161cd8f058319bc10742bf91d21f6a157d27d149d0a0626f8b9684f7033c929427780221a84392918e84eb1d14a03424f89be1fc2107c5e3293508061008d9502d6059c6b14201a3fa3d920fbc7d720621eb20d3c1a7113902660b58098839736cc0e58b5c83df1ac462541e7868630cc5ae85ff0a0e36ca0e5c5ff186506be606816102ce393a059ca8b016634745d08e50834f05b40c0813e828b41841a7413f8706362a09ecc0107cd044e0b68d1c82030404089817902da06046b5411382021a5476f81751b310406080811317063b4a089c16102d635d2080c6951e9d037e1fc8bec81a304a468a40cda98e1cca064c09101a102ce0b08b6681170a3c17c40778e6e4272038c2950c55010e350885a807b2d5c35e4011808600f40918071002216cc2d68077193a0d3404590cf0c45022e021834d01660044620808b175d02ce008813c8117022c1c88043002200c431e85b30a6214cc36d8d8306960d146268c6b0d9a31849a087f5063603245e393510af501de038803d00862c5c55a4071807a149c021c011181201c40218643002221c4214844f0702012c64180470192012401d8011011600c45e38c311902327408081f706a615541b986e080e300f4021801101160d6c6048baf163e254c473933117d623242278011011609dc3b68c80808700f42918011007a30242878c9926d609dc0b38bc6807b190c4388011880200f4008805900ae065201ec011080200f41c0804b0092011c31e86490a6214cc36e842915da221c43a887910fa15d464b9038807b00f41dc801101be0106256915a807b00440228112802301041a691f100820044200863d0b6600f43108076807b00f402080110802323405986d10afe0d0c13f892d1102314a020c4cb008100f6219803c808300f420080410236433c0218c428083010c1bb803d0022022c018835b0c7a19242dc864b0c8614c42d685330a6e18d40668253027e4da431881cb214201c40f782a1086606bc46c847d008245d40a28c8308a21b843a983c307d21f2424982de828b022c0188c9f189e1d34649413f808616e42d68253019a00f400884010c7a16cc298827516ca0ef41c58397052205143668337125a10cc09f4145808616e42d682530a622d941c58397052200441de803d080214cc219813f12b6002a09fc08b192e13ec61040cd80860b846214043880200f49ad8401007a1924008863d266212ec21983b90b6616b464680430c461b6c3668337067e0afa021c011019a00f601e834d007a00442008531008647bc09f814505022d941c583970746192c8f7828105860d2c3678b9f05de13644854145a6f6010a09fc5ad23de16cc32585310a6e0ee412b834b213a072c5cf937b0c461c1c6348bb302962fc2021c03d0b7214c42d6804304a604fc1408b650716192c14082c30b7228d449b413f962e00f42008ab50401010e01e8011080218f42d985ad0772010c3118aff0db5010e01e80110b72192c29885ad0a66163c1a5909d2692010a059c63d0b6601de8ff86da807b00f400883b926bd010e1278d9c8023) (ReplayFast.packedGroup 6 0xffc7f2403b8d3a1a041fb40318ca6170c85a87df0f4e1a9433785e30af2083c976860080330a3c10f40179e6215dc7954015825e0982000c05900ae012c00b8015008a011c2de819505d600043e3813903a1000602c80570b7a06540228047003200c40008041018100c600c82eb0b72226402b805b07aa1174143401985d61a842dc805700c6337c2e0805d00b2015c02d806316a20bac2ef93b90b7a06542dc803b002e011402380010862142c1df859910760c3c0ea940300920e741c3833f01d200640f9803106a603fc29c93bc80c7016402b85bd032a005c0228047116a141c00080410b3220ec18781d5070e0cfc02480f700c607cc074843305420ae42cd82cb199e0af2020c0410b71141e02c80570b7a06542dc8899002e011402385071076456c2568bf5288a03a2283c5bd00ae16e402c8195008a011c28385990b420ec41ce84c10eda113c27a45a1937a141e2de85b905d61a8402c915b096212b417e84ed0a0e22cc38442eb80b2015c2de8195008a011c00b8015026e20ec2dc889905d5012602c80570b7a065402280470b4201240a3893c8b830f541dd45bd8b7214242de8017002a011402385c10272041a2e0c4e50b7116f628b85b98b72016402b8045008e0654280916b22b516e6834801518f6005c0228047027214a428045b382f639722d7c685087116b60b38d8c8093012402280470b4239240b18d6c8b43012402280470b4116a62f883bc8b4339846c2816f1d95166e01d87f310a916660258045008e22ea2c2c67b10d915fe06d8931026d15f620987048af719cc661457789fa37522b9c669104e0e8a111c5df04460ef2189c5df07790bc618a92d32585087e10f831311560bc2293c669044e0dfc0698434889b175c9ec439182d6351a008c5d30d3e0044293433189b240ba0f1c4d3204d003e0078a1b03c6137c3cf87e921ca47442b941e3947a1b4c2268a07066e27e44c1832f089a281c198891123ee0a7482d800f1436002c269822503c604e4002819100f23d3c1a6825286630e4402a822f089a281c350800f14361b5436c86d11476002c51e85cb09a21144114898313f219e4198922f0cb215ea1c8c5fb07223284117844d140e15dc3c987e10d9e0cdc51d931923da15ee6648a2a8aef003c50d844d140e0cdc9e68a110aeb04b447243918bf61b5c0078a1b14760e44889444d889a15ce8f88a3a889b0c540078a1b0ae611340988a3d18be003c50d800b0d4617ec96486db0fae4424832934505e6284419093cc8ae7003c50d86d3089a28f2007c1e3001e4b7c51d4557800a45aa007d0690d46003c8b5455182f205cc74f45459de205cc749453f8eae1d54352879725e507be0f782ee81371bf404d452b816e4d62275cea702b63d220aec50111b2057226dcedf1df605440a98df919d22364959850088d747ec92b868107d10a4e149846b2429132625781388947045446c80f505324272245c63319d504461c981110dd9122606a91fa88b3033c202c07d20d204e213dc4ad04f50ffe27f8fe687f313f427d8fe2815332d475d40a1815202846cc43c1843a09a4247438b8bee43ac1de90e729d90c9e19386790b361e4c8bf85a90b421d6c3d941cf839e07648758b488713058c0be8f2085cb2c9c243805485a341643be42c185a21a1c22c42bd9f96393a149c3e9217108ee2e591890e6208ea07dc3e901f509c6263852a84c30c54837821f04c20bdc3c9951884df0d0c79842518f261b943c093450a06056c88e4205a30e154440441fb8c9a10ac84e412787160b9201cc127222241a426383f90db200e4a0e83c709920d6c0fd86d3040a0944266826f137626fc4e28293138109be1c889db13d215144f64251a0d223f4128852b086e03cc2758deb1892469c83587c318c62e1498e86af0bfe0b02128c34503261ad4275420587f2131c01c86d303f6507436c812720d213a424c91d711fa0d140c986b5133a268c14089a883f70fe42638039078e0d6c26486d9222227644f38405105a20a427b86d313d627bc32a866d0afa198494e85e50f521e849f887d1072609bc138868d02224aa201cc6d9222241a41fc84f70da61b5c12892b307fe133428b803913b220a44e1882d13ce27bc4da89eb071217042f2914f0caa15f455b848909161fb43d487a70a7e180430181fb15be4aa201cc251024e1b5c36992b307fe143c28b84cd20d2444436c84eb098e0fe415e8bad00f6337c114822506c601a402b8c63082e00a40e3803911ae4c8c0834039888e304c01c8651040a0b042be89c11366136c4f642c1937e27a426d89b0857b094409386d70da64acc1ff850f20d2444427584c7057a230c22288d7060d0af6128812709ee1b5c36992b307fe143c28b906922221b6427586a1098e0fe41ad83c1211a163c16082bd15f626ea15ecf691bb6407c8118afb021e029c1f889db119e275a128c1270dae1b648889069098e0fe48b884e909320b0463d80df0a560d6c1e092b307ce16dc12889a115f6269a128c345057a4ec418093dd11ae18e412843ff898e0fe434883e711fa424c2da85b709464fb2160c2c107fe27742be89de8aab35dc1b444eb933a26844d389a91a6a266a102cc7713b6275414889d712fe1794102438993b2279c4f5926313dd0b064eb89d313a9049e8889069098e0fe41c48127043e)) (q (ReplayFast.packedGroup 6 0x47ea230c96910ed0b8e0b982e302aa107e6978caf02fa335a1fec12d02562a721fbc3f11d4e3bec0b88ff087e31544779817f1c9d0f160bf81811ab10eee1dd8315062225ba1ddc933063a2b0206bc0f501f2107c06b847c870707541fb4379a5662e441a2837907062e4405b93591e0a03a436981ee86f30de45c840bb87b202ea1bcc345070623641dd8379029a0f121edcfa5127e3abc1658fde878b05c47f743bb99b2053475240e9816e046c16e851b01d10e0e1c18d27115a053466343839bee339c070808502aa349a1bcccd919ce05c4696410f8a0a09041dd40b1821e02c41f8415f83661c6c956411d8d3a1a6a049c66506d6455c88883790706191422483ab078a4a8c1fd8d9d2536057c34c809308c204721e2d15706f219941b583830c8a11245e286f087070e0c037806722ae175c332836b262a165c95191dd08a10e0e2eb866506d64c548ab86f1071a0f241c188d31992114400f83dd01250e0e1b585d722ae199498a8383071b0ea41fe804887070dac2eb83c925360e34265911122ae0e0c1cf858b07b50e0e1b585d707921bc40df83790cca4c548888049011a04640afc5d707924a6c22686eb02be36721bcc38d0bae19941b5931522221bc4215843307064a8c1fd85f31b3a4a6c1e283e50a0e213c04681bf24de0acc014837914660e8c35f86848707175c332836b262a455c1c1838d0996175c1b5911122ae1bc41e483c507ba4a6c42183db98720f921e2c06701ce346c049438d8bae19941b5931522ae0f1453683838752165a1a0c02707050b8e71d8de702fa35220b9cff11d3e05f46dd4149829205cc0b3816b19ae4acc6ad41738ede4acc69741499e9e39a467a817d256636320a3c08519a5041646c935b1075020e0a4800501060b74066810502562a3452080ef1d3e05340a5814719ae379c9ad8e68820b3bcc08292b319c6054c0aa8ed30a5637ca082c149000a020c066866910761594082935b016a4274326910b077e1122082c149000a020c0668e511076159468b81051aea3bcc671802b02aa37cc64880e7068210f48678eed1dfe0b8c11a838d0e3e22bc3da8ee482930f6c0b9847f020247544238115025e329c0a484731be505260bb8d49029232ba23fc3db25662284043d1d5108e045404391fa82e70df423f81732566329a23fcdf3256611ce67181551de505ce0b98de702924acc66b43db91b202cc9ac80b706fb341c16cc2d902ee05cc6ad42d99aea05f472840838016098c266800523e20b64072808300461b6a041c8d904c60b74597834126b64d6405b8097125a0c54041824d038630045568aa3056606ec41a924d0f721f6a16cc0050826098c16c837d016e52e43e78ab5213a19041ed847e85b3098c16c837d8046328216cc00b000a47c416c86410696427216cc2dd04c62204334841305b211cc1d188a717b90b6613182dd165e22048ea829705b234f418a82bf03ca0d3468f42d98cd2104c42391d506fa4bf2131d3cd066e1b1c131834309de04ec45384130d9e1a0434e85f90e0a150c19f84db05b2149c49685ee8a4f0c4c293945915b63b8c775853504b617a2212c6bd11b210922f7ced10a6a05ac2f4c8d91ae614fe95980f689df13bc8b5426384c61b444e5426384c6547415f426384c61b3c4e742638a7e13bc00584cd062a170c3298d5d04c6179691f8a5a8a7f0c542e1812b0a7e4a54190898f00160a3c5db453f9392002c2f186810ca615e4209853f2656263a2edc3370925176674f83431d15170663680708b7b05ac6df459b88320a741d1457d89be15f22ccc4df09b22bf22bec4d915f10afe15f85990af90afe2cd899f057e135c4cd45998b36267c4d28599057e473c4cd45998b36267c4d286530b720afc4cd879d0f361e5c860907b23da48942b88599134116e615f899b0b72267420589a50b36267c243878c8b73155c2cdc59b0db2268a2cdc2bf0dae269c4cd859b0b4335dc3d642bf857e15f68f889a6866313cc2be42bf8072267c19889a30b8626943298413237e267485a87df0fba1f5c352879720622c944d484f3057e1c1462842bf8d0213cc38282be8b371b4c4d4433186621b644cf4599a08623ca198c3310da226a2198c9a506620be44ce4331934a19b4329841b06621fac3f48797218213048e0859886634b9419887da8b3347b44d04593826a07422c6c30d232515fe0a58f4880e7023c0394577885a21122b9c57306fe42322b9c5f725e9150611383bc8a3b289c007404180823ce479b84f91e7902be0578f31015633f228cc5b70b6202ee05d83ce8a13142428e85210a3209c200dc4b9026a006c00044558cd21152000c0010afd14e600085728a4f00042934011800200421bfc00106fd14b6000854080430004010450b8002164a08cc0010231141e000858c89270004296414180020502233c001100510d60008466882f000421a4077800201da1ffc00117a10fe6000889487ab0004249439d8002197a1c3c00110210df600093e880e30004038430f800220e2175c001106d0af6000837c84c30004418420f800220aa0eac001104d07460008782825f00049cf40c180022092039c0011045018e000882080bb000440f405b8002207202cc001102d015e00088148097000420b4029800200a2024c00100e5011e5ba8fcc808b2dd47e8404187f2) (q (ReplayFast.packedGroup 6 0x29dc539827514c617ec529848704d6290c19b929504ff29bc2c78579204909ae1398a7714e609d45318a53090e1b3c2a68a7510b22174194947d201627d41a1833f068a03347ea810d1fce3d941008ec304da09ac0ad874f1e160fb4591901884eb09cc3698a7684e747c453a82730ca629ca139d0b70fae40c44c892e914e509761f58b6309fa13e470542538c0e18441de423782a2026a0fccde902c6352a0eec1cd0051076e17482e70091074653f8da504b236ba0e6c3410c6107061eb8dd8837708ac01441b9845608a41ff419b962a002a010c439004214e20cbc2d902fe06040bc8d4e831f14548674143a6320bfa09ac225026a017405e8225276a050c03681b91416017403c8225031e438c0008a34831f065c25f414380ba02f411293b500f20d1498c91e323ee4a1431c864d053a432c0148365290a158c2af860710dd04d61a2830481b701a417f405d849a036c09a87c300fe089402e864106020c1c60081bb019e050ca41886b068a063a0a1c07d1646050c014948107c1063e36d850911b22e220a1c07d164614b206dc22500ba01fca41825310d6036c36d92210c820c1ca74930f09160ecc13841138b9e044a02ec14301b601fc112948310d64b8c126805d211601b436d82ff29ea4ec202ed2af060e01740e4863900da09da0a1c14301b60894a418c0125c6093435091e3280606ec21c819711b231bc2c78669085a04e403e83450615050e112948318024b8c1268143186e15ba0a1d2e3044a520c0a1811f280610e43508669085a036c03f886b0db6500c12681bb032e063c8f14197a0ba07442578420831f04e403e88d90a120d145c44143844a520c971886b1b06036c070807f04a616fc12681a90542196c36d831b29ea1a9c9d887dd03921cfc03682ad2116492a06dcc01044a520c0a1807f10d60d1482d91f70db6488461d80db0a52149c5de4143844a520c03f886b24422fd209ac22525c609340cf833f0601047e28e8da881fb469c591806b179501fe600833700fd02ae09c807d1711026ea038aa11a7e059c13a407fa8ce47da038d31918cd016634e85a8807b01c413f834d06861b6430686d10c4200f4011805900fe026c88d80b3019e2ef204dc34d050a01c436c86d100b210d42098283061d01fe823843480b31b641a6802304fe01c401e8343023e016499180b3019e422c61d88cd03624c642c94059893a126c02c407180e241ac1a68061230101c61a6806100e20d0c080407589b605740a1857e80e30d3403082852566027403f8451140a07345ff4061898e008a00dc01b25663364752806102aa37a2030c05700364acc66c8ea500ea054c739401b80ae0184038801b0156311a038c061069a311a030c343003601846ee809a80c301841178d651d1e029402b82fd026a0d148458e7300ce03f40c7907922d6076c0cd84f70009018603087c3067a377473940619d1e015c1a28e73026a04cc038863f107a0a841178d65014a063c2ef809108ba41dc1758c370f5607047438e9b1752096c03088b11d8e1a247608437023e0d841ac418f8ffe3a9204dc3451ce5006e02b8e8f1d4a006c11a8cd927c63af410c806700d2095c73982311cfe08dc6b282af1792377418e87ab21161e945d48523096647c4102866b099a071c85093191d0e1b2c12d8295132e27bc4ec8829247220cc3db89ea8037015c09a8ea5013639cc0c78ea500ae04d404d838500ae04d4752801b013701d4029809b1bd1006e7398e9b00ae359474780a51d4a2f246ee815319b20864035806900ce422c3d29167040a006c150866900ca148c0e390a1032e4c6474381dd0d96096c2a988b117921a142ca83c31d8e1a2476041db8f563a6c845930f00de01b4760918703920b140cb8e8703ba096c2a988b10d121654763419b8f563a6c0ff8bc90542422c987806d1d82461c0e482c5032e3a1c0ee825b0ff2154c39d87290f0a076c84182db1d8e125c99785331d79042606783a7101502ae752822f1d1e359405280751bd23abc12e81f9017a02ac2ef834b1d36042415281ff04e61cec3a5908907b6066c0f291d50f7a1b5c4bd40ab80ea37a40fc8eaf23c6507c055801d01ba105c09091e30276282c27381ee83f3026c75240ab9d4a211404dc15519b101d69858ea5069a3a3c6b2807501363a6a03ac3451d5e359412e88bd19b23a9411a80ab03fe09cc03a8ebd15aa060476240758e721bdc03a8d6481370d3474780a50f560cf473f8eaf117a07e4118825d19b2026c13942af807e2e2a127c601055e093a300c6d7113d0abe569860102262b3c32982ae8c031b6444f45f58bea137c270893a8beb254426e89488a0b14148c14205882a1a7c3ea85d70409115633684552931141628283cc8be319c424382508bdf04c4269924f0bd341bc3eb91090901020e440808289ff3e9c7e3825b1b9505be14782210bd607648aa913f0e8e1ec40b786e6816313fc058447786f231621efc3df08ed134632b8b30864f1344193446b8d3a11aa28cc5bb0a31166e350859a8b7302ac40742eb86fe0baa2cec3150b39162e19a899706362222196c32d066a16e22a8c551062a540a2a8c917063a292a239c48908e514d61978325057d0f6e49f83da8a4f47dc82d93110001141e19a832f150d132e5f389f288ff18e4447447d84ae2d2a239c303053a) (ReplayFast.packedGroup 6 0x73a093d1f1024d10868f88a80871f47c41c74403a3e225ea1f6d1f108050f668f888ea87a347c46c143c3a3e2316a1ddd1f1126d0ed68f8897683af47c40eb43b3a3e22cba1d0d1f118890e6e8f8892c871747c43b94385a3e20eea1c1d1f119110e068f88ada86eb47c44874365a3e229621b0d1f113850d7e8f889b486b347c459e4353a3e225ca1a0d1f115e50c4e8f88ac4861347c459342f7a3e22c02175d1f115290ba68f88b0e85cf47c454f42dba3e228da16cd1f114d50b3e8f88a22859b47c459042ada3e2265a151d1f115110a7e8f88aaa852347c456e4287a3e22d2213ad1f1150909be8f889ea84bf47c45aa424fa3e2273a124d1f115d509168f88aee848347c459c423fa3e2279a11cd1f116a508ce8f88ac0846347c45854215a3e22d12109d1f1143908368f8891282c347c44a3415b966a056c0b082ac82b7336c0ad8ce8840f1af42bb8bf4840b32c42568cba820304040b681791da1040679f81611de503c608092b301e202ca100c11b26b648aca4141f7820221140d341f1a3e233ea0f1d1030ff612ea0f0d28716f608020efc5091e19041e6cb81071afe23645ed41d186f2041a023c92523e2074449480471232077c49189270ca607dc85b4047806224740ef892309c6011a0efc0310db224720e8c0310da62472018c03112461b440e84031a3e2249c0e881df0bf213cc02392e5124200c44924047808e246a0e8c92909b247c40f0891b124e07443f487ef21821b9485f91ed07d623b414841d183a224640f0891b125240bc972892083c347c4493892903c61f5c8f682910efe245c0e881e11231078e8f8904d124d078635086650bae0e2c04941d1889e07420efd1f112321b44491892709ae249432991cf0fb242da0e8d1f1124e0744329892483a347c449389291232135433b91cb239e24920ddd25b249e24920ccc4c10409011e8f88927124a194c2e191c7008e24a4492866d25b623c2023d1f111e2249c369891d124a06640238337122d011e8f889270ca642dc3f084d3279a17c448c4045808a011c68882311a09011e11c82351ee101167c18fb50466348200bc017008a13ec02340d381a60a7c1d141b78bf20c4a0dac2750d79009e013801f070506ce55281bb0611066609884d303c61f5c85b86270c524734252415f825a09fa08fc00503223d2208bc3a51f79043e27084df049d03ce096918b11c903461a681348197131c74740c795022d4a01ac6a90d56189c314859f006a0bda057ca131e6d029e452851701e502967ed86c71fad028e18a88410ad902864e38ac8809f074427f404d81a20df42d98d80806f440c46c80d5006e2fd2001c0030146000c05080c70b56303c2db842f1b32029479882451e2a08bc0538f6b009e01341da8f510a7602bc0db87230ebe0d7c1a983d11ead02be7a482a306923cf2050c10f01423c8400180af1b3202947988207107d02be94d8002814302846cc80a51e6218840658c0f014e000c0508d99014a3cc408b8f1503323dac04f811f1e9e097c057839b074222347ab8f51045e057a08fc0a11b32029413740cb814236640528f310196097c1a18f4e822f0914106883f085218641da8cac819702846cc80a51e62000c04f810f019609142e440cb821e02846cc80a51e62000c0538f6b013e3c5406587270e3a045c7a8853b036606d411782a1050e1cb43bd8e6a822f0ed4001410f8142366405286211e61031e0508d99014a3cc40018c0f021d02be16381171e7a084c02440a1a566000e12080c71942029c67e80a1015a3d7c00180c703be02bca128f6b181e0f6411f81e10c664aac1a48f491e2a3cf496882a3023d07861a1910083bf33f405080ad1ebe031c1e980af014e027c8f886db040e15a49c7400399fa02b47af80a1015e029c04f83fb050e22e4446856707a6084c1068f211eae3cf478a887f0332000c1658e7512d607c2001c0a71ed6013c02681df0e561bd43b8874906ea000c227849f1ec9031e0578cfd015a18847af40a7814e078410a80c7015d08560f080a7018e078479880a52536366208bc2cd058e39d408b8f3c83c3029c60781e10142366467e80a5042a3cc2120c4c71ecd085612082490c3e0ea4846906083c3029c0f080af07723d9a0f0cc0f014e146410a81e1085d029e7af80ad19fa028e95980a31ebe029c6cc42c5824a2cda022c0451e610b0e21684c90871097665d8c1504ba05440a58edb09f23b7a156c16719990a161f385810f8d0a0e2698efa84ff06449a9427581ee0ee460a4273857e247c4e8426d9e0e43ec7f8426b871a460a128cf051a5a05347f741eb83d629c41288a5d04da29dc36c857d14c604b485d95011321094612891bf14a509461358a7504a209b453b84d50cee29cc32991cb239d09b60f586d114e109ae0f586d514e1094653181eb0db229c20f5c27314ee07ac02f833103d609cc53b86cf14ea121444d41eb932207ac1398a770d8e133453986cf14ea194c2a6827514c64f342788a5314ba19c424390b504a21f820f5c27314ee1b3c53a8a7304ea298c0f584d309ae297452992e50bf200c453741eb84e629dc53986cf14ea194c2a6827514c617ec42c885d04d609fc246838106da4f34198833706860cfc537858f14860b0c16781eb28fa09b442a427f84d609cc53b833114e617ec13f426b84e6))))) (q (q (q (ReplayFast.packedGroup 6 0x118a0bec07f004e049c52486d300160644007800505160c6c95d87dd0fae4504389817d03361a049e683310a860cfc3ed8f4703b2332c78d8c37054d05f619780ef09ae2cac3f241278b861522013c69d00fe179c189827504420ca4095828f01161d5c3aa87590e6a450438b81270da6002c0c8814703361a0401381cf066213cc2a181ed04ca0a1c1c4867b05a9051e07784d70309049e18986d3001e0c34095827500fe088404587590e2e1d5c39a83290d3a03640058005032217e40938187030a096c0778223033651bc0f68fa0824f0ca426b84d303360ba497282870cf605f203fc26f01b2099c09381cd0da6479419b800b000a003c82d807f0322489c18d81291a89049e4ca826f057e0c5445592048203220c55940d98bf6036465080d902020cdc11d410180320d4c2e188ff126a0bc402340d98da600644ba801906a60a04834895c8197036428389ec8033006406581d504d204040a381d7024d051e283821d0bce09a42e2831d04ea097c87a87ed0e6a1e9ca6294f10c0a0a1c04a83eb0bee0f9a093c5fb19420d141a18f27170e00dc3904101803207542838269019608bc0a3812703ae0402093c5e704d21714117831d024e0c5c13a800f21ea429c3f687350f4e432429e41d78bf6122a0a3c0190bf60754283825f063a122c7f741019f6a3fc41a681470201075600c81cd93da09bc2aa8994828f3ed40a390731a41032e00c85fb019613a465040cb8bf600640cd81cd04d2032c12f8a87063a0cbc0778ca10bb2142428b910311b21af2065c0190bf6066c0e6821d099a08bc4b080d90fda1cbc39a94f101960d3445c80f9012a32842848343188d032e134819b0bf632842848517187e021411e831d062e09d400780ef019a032a0e6c9ed0b4209ba00cc1cd05da00642e2822f0bf6075433f83110a92075a0eac1cd003217e419485c52a2615243ab81d504e9073600c821d04d2073436985c50bf208ec1898a490a6a2e043ef8735298a1f6c33f848e847700c411d401980320afc01881cd04931b4c11dc493046b00148804019932a0c941768018839b0c8419b83430da60d140e6800a83ab171439a83c128720a1a0e6c01904d20754189831d039907561348311039b064479341bb8cd20a4a00cc26f132a006415f41a989e212ac978417d844217ac0ec876102fa09920cdc1bb00aa066c00581d51366179c1a085c305020ddc56781a9152506ee0cd86d90015066e4d9834103361f5c832856d152640c4a808af50062176c01884f7000a43e20cdc34103762a4c194819b0bc2003a0ddc3410376489c00741bb83760d020d4d16b068241a4005800509e207340d441dd806243e20eac6d315e906a60d48af4839b1fa486081bba3da4974572883d128906a69528a5683370d0492e91ed128a220c5724161a1ca43041b740fd85320a5c0ea835507f102860f493e317e9017e8d194e7234100c636986bf066e1b4407e91d50cfe211c2cb834d037619040b0805f00620284319830126320c0c98585b104ae0d2c11a845303520e0c9eb819b1d5106a63208301045616c41819319093a4b44a5d81dc81fb0cdc0dd864102c200c40d480a10cfe02cc180945901fa31c418e891d12aa3a1447c40fd866e190418085b126321b440b08031001606a4329867f0d0219ac35a906b01fa01a41ee834f039a153c16b819b18ee256485a41bb8d02488a0d4c0310d0219fc0508641066e06a202fc031014219fc3408641066e017c0d4c2d9059a0c0491181a9049d017e320816100be011c33f803114ca002c329866b244a1f743cb868b0af2299a02fc0310016194c32081610cfe017c3e887cb0d4a4304368922512aa255ca4e88f880bf00c4005866b0d1615c48ab80310cfe1b440cd40318062017c14440318476092401880a1090e09d418e81bb0fae442416f8a610c7e1304a4f42df825a4d12144c0a109ae190434086bf0d82402c18192231d8605940bd8f652616375a124c64102c1017e340805f2a1e08ee35f83370c82058405086810606488c11d834d0696475412b930b09ae08d211dc4d703220b7a0d4d4591d09058619b91f68143058433f86810c820cdc8fb86d10142011c4a289411286156447a40a182c21b4433f86810c66497418e87df0e5e1e9c12480a115ce26bc3fb828910a6234457040a18492058492e87df0f4e190419b91f70cfe1a0433580a10af2178c42984bb012626b2050c1610492194c368925d0fba1cfc3ef86a5063a0cdc33f86810c7e19043198a55136208742c293a522aa0db4571857106be06a483a84d10476283c13382dd290a028435f80fc86bf0dcc2a5424982c21b4492e87df0d4a1cbc18e867f0d0218cc52b8ae900aa26cc8aa8289265a15c40d4861315c905863408641066e47dc0b0867f04920d941a0835f0da2359c12244bf9106024a25dd1ed15f61f7c3b6904a893f0a642d3441f89a62ca2163c17d0b5908d698c81e5058e3fc47e38d55083e08d402342c7893e12ec7538e911d123a7411a82c7008d12ee0bd8daf1b72370411a82c9008d127e66d817b1965127609d81b1019e1f0a1d5c8d9188d04961d581250091126e14a85c0892f06bc2758efa818f47c4063448ba3e24882028d1f100a110de8f88938886b47c42a8432ba3e20caa217d1f1099510a68f8858a85cb47c417241cfa3e2) (ReplayFast.packedGroup 6 0x1542b880570af61642046c413236e1124245869d0d02034a01dc08d230a1bc48ab821106d619942cb88db056600ec650408d812a1bc40df841322ae08441b585d70d064bfc2918199053226e415e82b70eea02346134095a30a047202bc095018e08e49e68056818f1ac40638ca0812b031c04a822d046502560638309012a08c409691f300ae0bb4193813b04721a0427980ed8a8609fa063c6d30472015421086d30472031c19991f2818f47cc3698239018e07543f5879722821fb4352805709d201548c284130932090407682db095208fc9d2821481db4b7429b94d107a1031e04a823109be134c11c86d30611025602b80c7012a015c26c84ef0471025602b84ed047e015c822812901da08e420d8705042a19d491a87ef0e2e1fb43528335071e1644271858506120db40c88187012a0f8c1f5818281db13bc02b40c789c60c2202bd1f3048a015c11c86d30612135c0768233018e0152076c05704721b4c184824501da13c4118840b05ca1e32076c05703ba08e202bc24500aa08fc2108057047e0ccc1188245025a1f0202bc14d0252015c076820e829b17b428f819120d20c22063c591051e0bb41228487029a031c118812b051e03bc33e814f08b60db411f82210ab602543e3414f864a1df481a9063047d053619284d708161f3409882d0828b05340a28dc102d23fc20a6cf3f1b1606047a4414b8bf20a12038c071264905160b6948a828336dc74b81631e6d040e0818c70821b0a9c5cc814f0721040e94382a501350306060849081ff0de464840bb9fde38e40a58f04813f0dfc3a84065868a0fda020d2b3092e03dc00bc8d901fe005c059834303c603fc95980170a12027c05d804100c902ee1dd8383066e06440a28a1e813f4acc60085df01920f3a032c0ff2566005c0f1850908660ae446c8065073606440ad8a1f029a13e476c83b70175019695987510bbe14646fd4041a5660a54183843d0b6202ec5ce40179646078c07f801720d601c403e84c7019e04dc0a0834f210a3284853843d07fe2efc3038222802f078c03e80ff0866033c09b809f11b24acc83582fb05fa0274033908b087a10fc16180310542131c19f810d00ca30dc5b7803f194217ec12981f51ba6005c005884d07ea0d4443480af16f6054c0b38d38802f374c00b80410206064467e8cf709f233e20f1c0ff25662e4403e80cf22ce04e204fc09f01ff14ac22c852106f1027e46c92b3199e01f4067916b0271016e959807d17ea218c284848b041617ec01e889d069e30cc0ff81e31982027459185f300d2019c04f8db3031207b43fe82fd00b6094c85685cd16ba335407f8a31072a00fc84a83f509fa32da0f6c03d14d106260c4813a83c74acc5fa807d0a12082c245803d03c641fc010838300ba0e020f1d2b317ea122c01e834f00fa1424105889d06721f0c3fe814589b20ed208bc07d0282078c10581ed022d050603e80cf04f6077409b411780fa002c83f92b30da2218c0f18dc50d122d7408b814108921994631809c82831b441d2843b074641f43608144822f11fc000835506ce045a010c14106ba0082105c005095a05020f6cb231975078e37591a68173078c35a80b9069e03c410592b300ba4c642ee81ed043a219c68182b511390876023821d046b0ccc1978902844700a4296837b06ae16ba105c0312201078e0f192b301e22c8c83591a7069e01ac0f6820b043b34bc0a98f4e841707bc368929505a646745e6816502a6336a0f6cea71fe205947a441e3948a03c2093c20b024e02dc28d91fa824f049c10592b311b23252093c1e3024e082a0f5c07d01aa4c64296910283c7082c0f1820b0bba41120ecc83b22ee311a0ead4f3249a01520e6c599083e2c320c5c4d91355040e01f802b020616e20c4c2fd08a106164af893d19d9049e03e910481b31e543f1836e819b13cc1f3407f8bbe1d448ed808f00fd01ce2ef91db00e600a203fc02901ca105a013c0d904ce01fc0138127065e06140c581f1019a4b043f587e90fde450486087172576003c0e681890c5249f2066c0d900fe009c0938185031607c42fd8267019a003c145831b25761f743eb848b22821c4c0c4813500ba401c7a392b30b79033606c8027030a049c0c581f104ce20f48f18b3f039a13a40cd80cd01de07542ff833f2a2a103a0eac4c70a263af20e6d4030bf601740e687c30f4a235c24584b2839b0a54009418b830a01fc093832f01b2009c11286a104be4b043f686a5031620f41ac932d1f460a1a0c5c12700fe0cbc0c2825f25821fbc38b87eb228203640138267001e0a2c0f881cd03120174959818b039f142403a80371711062e26f84e105d2138c0cd4189865e133427484c7033603bc3f2825b031606240948476839b145c09a4185804e061406c4127804e01fc06c8127030b1b4c8f2817d866e051e0188234824f09d40658a8705022984093800f280620f409981eb093619aca36945e824f17ec18d865b194251742718d86804f01fc0138127028e09d42068a86828f04ac11085e701161f4c35c825f0fc61752093c313158e0a0454e812720d2002a093c5fb09ee3282013c07f01b2009c093817d028e1f5c8f68100828f009c369800b032201fc0938a49065e1c4c0c2819b028e04a42c183fc830b05f403f8027024e1de4524833109e61f6c2c2803b06da)) (q (ReplayFast.packedGroup 6 0x61a02bc5fb00ad00e62fd8038801b062400641dd840200320eac3fb00190736129800c80b30164006406180c20032008c011001900f601e800c837f3b540064043808600320dcc471001906de502800c835b17ec1b841ab86460032011c023001906962fd83c2833b3674006418b99ba00320c3cbbf0019060e2fd8c6282fb1314006416f898600320b4cab9001905962fd88b882b717ec4464159a77600320a9c3870019053e2fd83dc829b40f4006414788ca00320a1c4510019049e851800c824b17ec93f411da61a003208cc7c50019044e8c0800c821f17ec2cb410b8c360032079c5f3001903b62e9800c81d7174400640e58da20032071c6d90019037e311800c81a7194c32d800e808f08d402340578062328201cc00d0072015c06984d9049d034e19d87d7206213641b4898e80af003402b803909be138c1b0833b0fae40c41b4898c807300c401c84cd13a2134c8b589c480af00c402b80d31189015e02b90690315034e006803101a6037c071865301ca26dc26b906913a10396270927d1315038e4f684e10335037e02b89c481a7137c26e89b6819b1b4c0024031866e00c2063c5c301e50226044816502d209646a940318062092201dc131007502b68f18142812b05fc16340938bf20332047c32f02dd01be34e81b680c7106424f40578d62043a02ac2170249012e0938d00807741bc17a859f035900d66008254802b0d140f3400d801a018c037804b0fae442402b80150aea2bc401a9171168e13a401d84c701be0d6c2864035802a01bc031800d00961f5c8848057025a1f8438886e50fba1cfc3ef87a911c223742508b29039a064485f83ad094e12940ab81590a060e4c05683f300760ebc313862f0822042c3bb91270e061b7c42b80e303560aaa006c06f00ae003402a924f0fae4424176808f066e1b4c0188015025a12942048439028d0036037801500ae04b40698035012a023c063800d0fae196488480f301261292069c01500de018c0258ac30fae44248328ad11ad1024e548840909e61c1404940c780de1aac02b4035802a04c40378057006a1f5c884906511ca0bcc24083210da64f3456c409580ae171c006406f80ae0c540374093857e1f6c2c8805700aa48dc006408f802a137426986d3154e547456c406f811e015c18e831b00c6024c4b8806f06e9024e031809314721b4c0be4093844a0054250807fa806478c8718343067e01fa047c015025a018c250813b1586023c3eb91090aea2a44369868109e603b4553408f80ae47b4006408d825a137c90c40638b2219e4199801509be40dc02b404b80ae454c01d400d801a2ac201dc00d167500560318ca108ae018c650805500ae018c57e865300762b342c8801500961f743cb87d720ca1a3c50c8a5f00df00c42ed401580ae023454d8031066e124c00a406380ae41a401d85910da62c340899239001a1fa49a58b04807701bca8e859100aa19cc02b80630076286418d8413161a0ccc02587dd0fae45043cb90310a6e2ff435b90ed01d6121426694cf160d00ee031806f0826015c21c84a9052a19ac3408b07137e2c3402a92db0f721fa458290c1107a00ec025406f80c62a6c037808d862a015a037c06300961f5c832806315360b8402b406389de138c650404b80ae454c0068b048093135c8e7403b863a253200ac31b14310036888800d0de2455c1088015012617dc03140158076443488880150de2455c10885d70cca06f4024806f0b2e17dc22e804b0496150408c928f184d012e32286470095012637881bd2222455c108836b0bae2cdc1c68119011e0f2200ad1570de2084400a85970bee00ec8869111001a018c22e813b0091018e08e819c8093003488d91570de2084400a85970bee4444064845d00920e2c08d8005092d012e83e8ca0802b4444006836b22ae1bc42eb866500de0ea42c383c90126422c00a811d0a5d005631d824b19420014364884701e10036378808d0096131c006842b023a148a006c0631106012c1c284c7098200ec8ab857100ae003403d929b012617dc1f384cd012a2bf4553801512ad025602b80550ca6493c3ee87d70f2e442483d8acd0b3a2a4203dc36b28850036025915707520fac26384c11106018c01d836b0bae199404985f700f6112494782c5213a00340da407b9106024c2fb804b22ae0fac260808d00c6175c332864508de07ec28581b480971bc40df915706d6175c04a8809088a191402583cd00f642345e240958de2455c10880e704d50236441836b0bae18ec04685b70a0a023431f864100c6220c1b59157070a0254263888306d6455c2eb8665194241f422683dd075247746fd40958cd615c402b81a5090a330c02a408d8c76175c1de91570aba12fa031c6a122ae175c04680950ac2157c21c80630779025601d915706d6199404a8025003a166c072926f082e112c26382c4812b175c1b5808d0d4206e4846408d852a1bc40df915704220dac2cb8bc507520e7c937944303720fe403c8306807700ec04688830952024a046c03b08261bc48ab821106d619940468449012a1904341859700de213c8458225060d02561b584130cca0234224911b0d42455c8c8859b07463684037829b089a157c1ea408d8d42104c37891570cca2f14341859b07460a6c2fb83d48077455c378866506d600ec04684850716) (q (ReplayFast.packedGroup 6 0x74203fc4c7256601fc4de905a80ff01f403f84e5276101fe02792b301b60272038c1bd04c1013e11286a1009e03b40a3404f809e500c099849b0c7e00c4051404f844a01fa00bc88913f60cbc4c34015801e03b400a8017016a0aec84e82430c8e051a00bc015001e00f407691db23aa07944238169180216ec1138531002e03143b181db082e507c0728045867207bc04b8d1f07da0c5415f401781da003c01e8c0102d216ec08c81c3044e00548ea884723b6049c1a58595082e427401286410ae50056007803d01da4754423852b023607749ad8109219e16ec08c818b01ca070c1a281ef0b2a094421581b90a450046213809a801f00541a2801500220054007930b002e00541a6800f283e319c09d8403008a47541c0805107b213640f2804e80a34a549e6814a808b003c01ad069027500be0b983c51d4e05ec6e04017802a003c244800f02760054a0f8017252a4f34985814a802f00541a5800f069a005c28491d518ce204c0f794e91fe205cc95980b7006a071402284611216136448a4017827612cc8628423151e07bc0b94015802a003ca0f813b013e00bc9e69295002e41ac0a54017801e005404f8017005e1b4c1c08191252a4f341a7908503a62f042018071190a01440aa814880a3096404492b310c900be0078015005e04ec028834f210a0264051c1f103ae419a028c00f002a027c00b83d9027641ac02880a322361dbca7a84d90701028e0fb81a701aa02160428148813f0054066800f027612b404f8c29065a0bba04fc015001e04ec25680cf151e0eaa017c0f300b600ba04dd2f91ccd00be0728015001e204c00b83bb07b203b401e845f021245ec0718381032213647a7889d2566185200bc145151e291495980cf005d005600b801480b7038c002400998260024402803b82a207e2004c009116e17fc5234017801e04ec25884ad20ce001200ac343001e204c00a801703424acc63883bb17120ee450482430496073436281d6802f00541a1800f283e319c409805b002e026c5fa889d0216142401d8dc70f76027c040800108da1b040f8403b97ea142419f8343049a0eec086803b032232dc482820d01a6028c477405b802a0d0c0078c6710262a3c03e80cf17ea0cfc284805b0d820394216809d0f76053c12683310776045a04dc0150686003c633813b1026005c5fa889d067e142404d8c7101aa45ec040809f1b8e043401d90b9040900ee01d82ce813f300412688df268d026e09e83ba802f003c633911b211631c403683bb27b6042200ac343001e319c40980d9021e0eec00b809f013630041268015211609e403688df0391026e1d381a11576026c185815116d9027e007813b013e21141dc80dd0965027e08783bb0686044c007941f019e027a089c343021e0eec126801717ea30cc2848381032204fc61b840304b6219200bc10f01b2003c40992b3002e2c8c00a410f81b20d0c007810f151e4acc0678b230395043e06c800f0276204c638911b22f6068404c80150966020419c86c5076e0ef206cc0e50671026609d88130c6e18fc2578206811b1ab430a4065812a05b40c08d50801f0194089800f092e446c06c810f011a4acc04c41079a26041a089c4cd01b1043e03280f700ca446c00781af01b3019400780d92236125c0c292b3021e2e4206cc065001e1af4284811f00ca0364095800509b5043e284800480cb0d14008800f00ca3bec7f883f702ea446c0878dc080cb003c032817703020d1477940658022003c089811500c9044e00781131ae602dc9598345032a0fc4284911b1a4d044e0078179068a0fc46dd911b256634f2087d2b31a51003e087800f0023145c002400f821e0eec00780ed01c603cc0088381025a07d42698bef0a62044a087c00f01ca003c071838107b2136400284bd025a136a007c00f02c207d408786d3070200140af410f8672003c0b0812d021e0e042638b910d7a4acc45f410f83220144769400f8972077c1c081f509a6003c09681f1108e47540028345252a043c0d28f0e83bf1b4c28b81e707b204b40fa84df03bd07d60fa8d71042507d618d830d05cd04b6095812d06560c6c4ff41e78a1212da0b0c4bd09ca001206cc03b053d024e28486bc811b06bc584911b0a7d00ee007803b011a155c50b80e50cb60a342e194a5064a296a046c00f0aae2a5a01dc03b011a196c049828d110251fa049caad216248e4520408d94021d94512403b899a45ac1c0800f152e285c2f29226801f00ec00782630702023426e8a0d151a489c3eb9065240a2942046c00f070200ec131812d01ca170c96487d7221215d42528a8d0c4e0e5a007c4d3094204ec096800f0636079a007c03b001e039426981610f3642fc1f580d90e32064409681ed25921f5c884857513fa4f349018092801f00ec09684a10276134c07285c3000a034c007815f216a0d341a287dd0fc23bbc78393cd0f2e1b942678535085d00ee096803b09be02348e890bb0f2648e43f0922713e107b626985e9259100ee1ec84a1027604b401d8aad09a6079e0028efa80770f640f38a2509a600ec19289fa83cf0f64096800503ce17bc440858d0d721f8c91341e7894204ec0968283001503260649358803300641a9418983aa00f416b833f0d1a0624853411d8046475408e8ab5061d078e0ea803d029a10542d741898ae2) (ReplayFast.packedGroup 6 0x4c2c0018157008e071412b82a902f62032017c02723aa0c8498c834b05ba478c3e1840f093a2a0c47681c6804f00e4013801326160d340719069064200c41a58135005d00e601390690642004c01c82711646003406a804a80730c84013801300ba01341a78321004e0034009804d01c6013c98c80b9264a05b40bf80391cc209645e0405d804e4a34009404b809604e2027c0e30642013c013803106960d2400180f100ba468c006405d864203c483480b9164605b40bf80390bee45c40f58e6304d217d2027c02720d20c8401880e3000601940c986b5002600be24e804f060249e406a802f008e0c5c00b404f800641a4190829d08e6009402e804e80cb0c8400180e3004e0d3c0b2815b00da01c4320806f060a0194026407181c6000c0ad81650642009c181830100de1a0c924804c80df16dc060856a80db0c841a7931912c901968d190ad00bf05941a7402781c6142428b803109d2017c88180652566009c2c4925280cb0c84623405f86f2041a02ec3b505022422025c07900fa003446c81a6804b012c0124027a0d207c2012c8c5065e0a8a00fc4e90025002617e8278800f00240678513080a002446c84c728320024263800711b2101c2ff850f067e009c0a08689015202ba003c009098e204c834813b11ae0bec1e583c70bae1d0c0d680068013131c2748bf5256601e4289850f067e002409c8845000608648819419003e304c8c3818280130cfc5fa807910264acc01280d50012105c00782fd000608640c18697029d013e202802e809b41ac006404b866a0ccc15640439d263bc42a28171014900ee09d803a80531374098840b0ce20a3c2d280ef064a41643a0877d0581006600c8031027613cc00940198032170c018819b0052010c00785750f261f848f692c30201010e0188a9d0032170c2a489c0805300640188029008624d43858131062a07b2021c0290032066c2ba90af24b900a64a7801900622a74530828f064a087a00cc03106260ba400c80290da601bc198800b0436066c13a81311092022a020c13b002500a6137803106260a1c0d2808f04e9006ea02878702ce05ac651400d80520032009c0410086004c00d850906f1010e01d8041008611cc007404380760d2c2514041868a00ee00984c70849004e026804b0086003c02080130076236429f866907d2468407d80f50826458c03689b906c601da026c63f0096010c00786690082004c46c92fd01ed012e021800f0cd2004c01d8292808700c400181f10082004c46c819d01ed01060098041068a11ca020c013022a00ec0078669008218fc2098494808312f4009803b022a021c8ea88470ec6003c0218041025e236402581ef194d012e19e84a28087010433488d9113e06ec1f1844901ea100400e80fc808319a406b403b8d421914007803b006e080c01d86a1097a0f4c0208c0f17de0644453404180760fac34e86450c7612f444f8479174a10cc0da403b8d3a16d43508013097a222c4538bef17ca227c2278a4d07c211a45f4808701622f4a01bc669219e149407384490762111a009c0370026003c01d90cf0a4a039c090909d22160ec423f403b806e0d348ea8013001e018c1a2834b003602dc29592b3156a427415d847f06c601ec0398a30806f00dc28084bd0c76191434e803b11160f4c241889f0322303a01dc013097a229c26d8bb502ce2f4a009c6a1006e004c1a280b3003602dc2958ab51bbe11ec93381b280271a84009803780821402009c031068a03c400d80130d6900b62db851907c100a603280951ab605ac734401b832e0132009c0b700ce03e40098197017a07bc13684b909e9004e03380b7185603145528303060a18e4320864d053a16dc115827700520f941aa847e801b02343b740038d42000c26680310036004c1a1805d005a00dc006801300061334018801b06860174016822502de00de95981f10a122e2488184e318e900b60098003099a0d0c02e92b3003600c40ae80e10086024c0f840138026006e00184cd01a1004e009905b0062000c266804f1b220d3c8d3803d028a00e40f88509005a0cbc00d402da0b6000c0278d91234e025401b8eae8027416c00184cd009e0894123834900be0d2c8d3805d00ca0212001c04f0026001427484c700060d0c13e834d0d6a488c623401b802e10a418d82a28027000c018803d06860d3405c81d71879000e027822f0026001409a805d256601d402b8159186e000c8b588d68007001402580750036366470780031e623c84016825b03e61fe47b3873d07723d7c01d91a3251a3cf40888f64807702343b78e75067e4a1c08182cb12f1006e00d823718e1006e8b58c748027004c09a805d2566073a009c0e3009e13a4044910300fe131c11285170a26143c00d8bf500f200ec1238013276a0a74038819e8077013ca0c8027086200c4117834f06420bb415793e71be207fc04d85fd007638347b18e73005a0a941c986ef10aa1d74077831f096a285204dce3d02a23d7200fc0270bfe050434490168037144c263801b08824b8200dc089009e422c03680cf0a1e131c00d82ff00f2119a00dc4e90112145c027801f0a1e089426384432116019c03f851322064ec404d93b5024a006ca0c8407100a058c639409b844a1d4200fc04f211601b43d2907f003e0bfa044c4e9098e089418394c70a2e)))) (q (q (ReplayFast.packedGroup 5 0x13c40f88031086a002c17393cd0ece0baa019c1f1005600c4007866908d610d409583250622394427983a08003005c007807d016e14ac00094b9213900ae0f8803b000a19a4015869d006245dc36186bf0d8e00cc07b92b30a2200e423a834e806745dc34e866911b210ac019803907464acc14b82b119e20d3c1ef89650186177c21a403b80ae07c422b803a805701040158bf5019e23640f8803102762a3c2788b888057010440992b303e200c41d381a100561afc5c44041802607c45c886bd0d8e4acc082403983b20032017c1e51fde0f6c21a402b801e19a4103401b806a004a004c00f054207c4005803d004606441a780130012204c1d380cf151e236400d896d116a2e240158433039a00e2014c6c71a31002e017804109e200bc02082630016011c16c829f052200a417b404784c604ec4538653008e2a5c54685750f261f8485b80e4808f098c18a86c71de60c945288a5b018e0392020d16b008100be00583b3005e2ab402382f9152d011e0178aad00160ecc007841522d613040cc84cd1636171c22a811c805f0ce400583b3062a020c09d8199005e545c58d403983c20c2a017c00b076615b41394025804201e403e8abe803f0d2c20b4017868a00460128031002207c401e4011804a007c013802f002e0d3c8d18011005b008c006401180224acc01680cf0de500b6853822b03aa08a42db80310046088c0164017803e005c2d191a6802f00bc012801f069e468c00b402fa6320d2c00f800304ae009c012803123aa00bc85381d5093a103c0c3839d038e151c20e81e2805f007c244801129d2016c98582e2804f015c012c0250a12007c2749103004e0d341044027803e009427491030a12009c8d38517188d009e0088193069e30a484280cf20d206c2012c509003e0094013800d11b24a34138800300220282013c509003e01f438a92b3013a168c95090a6804b007c9858193003e122483480110696000c23e82e3093a53a200fc025098e009400f8013004e00bc07481d0805f133495980a6803f009400f88d90022495c0f44027804a00441be85171075009616e804a802f00140064011805e0c8400882dd06060a7400b803d069e091c8d081fc802f0c84018802f0022416c16e8303053a0c840128047002e0c6401980f52342017a008c321005e009c01880112566469c835802500d20d3c05680470b9607c40188025048e032c32991c5064206243358492802300bc1908011215a468c1a7800302ca00f2008c031004a00bc0088003063a011a017c031004e0d2c1a691d5005e00e4025c005002500e60128017244e1f84388831b064211cc98c818d0252) (ReplayFast.packedGroup 4 0x37c93b83d7008900c600d8044805300a4005c00701c6009a001c007007a16dc2dd801b0006003c01880e30d7a03dc011800b07720e6412e812701220152018c00701c6001c00a402b817a477200dc01b0a12006c003801300c24d6c00381b68053145c0094027800e008c009401b91b207441a280fe8033038c003c0190036001c01380190a1223640e84007804e006428480cf0052440c00d800720d202aa003c019003600ac1a18006805700ac00c4029804e236400c801b09d21264138850903822e22013c0190052006e28b8345004e006a014c031003200d4018802900321424001821917e900c60498018805300640c980190a1200a45fa402b804e00d2014c0190a1202f435e806b00d2019c5ad80bf017a42b401480190a122e2400c8007002100a601a801980320d140154019805207c422b8018805300ac019834d069607c4018800f0cd20a8400593cd007211ac2b280130352010c01d8487091a03fc0fd803700520fbc4a58eeb1c9e07fc01f804105923bca020c85110a900ee77b8ea302e23fb2019c03303e200ac018800f0cd211ac01c806306964f342b2834d01fe07ec03980c911f500ce0f8802b006600e6018941f0276000427880508067004c0f88031001600cc18a831d1b261f84372804909e624aa019c1f10066)) (q (ReplayFast.packedGroup 3 0x1bcc00281ee8017000c0028a4501aa0ce40fb40058006004417e80071026050a001c00701c6009c0038003000a500c00a40038016005c00d80f70006001c1a5909d0c8e050a005c0130006005c46a86690036001c00580bd01d601640148435086e0ccc1a280bb098e0efc1a39163035500a60038003001603ac0298059003a47ec94d801711aa0d140f78096802f004c003805a800b005c00740038052004c002801b00160d2c3e1800701ca000c015803d23aa128c4868033032a063c05b814d034600c2019c00b0696006c0148013000a000c00391d5121a128c84e82bb0f860394015803d0b6e16c4091847f0a8e) (q (ReplayFast.packedGroup 2 0x1224003803d01ca003c006801d00f2054c0718345069647540f7802e801b000ca0f800f026e033c00f400b8006003c09b80dd019e0d2c010400980320014005800d067e0022006c0050006002c0678a8f11b20064003802c801700640038023000a0034005800f0006204c04c833f00490036005800d2566) (ReplayFast.packedGroup 1 0x14003800101ca0022000c003000e507c409813b001a41a40058081000205f400381be801b000ca0f8c6722ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30993 : (runProg 6 (evenMask 217) (s30993,get4 s30993 0) p30993).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h87 h91 h94 h96 h102 h103 h106 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u101 := (R u117 (R u103 (R u102 Z1900 102) 103) 117)
  have good : Claims4 f s30993 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4166,(R (R Z7759 u46 46) u94 94),(R u1 Z5 1)⟩,⟨(R u4 Z989 4),Z5333,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2065 103),Z6318,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2880 u64 64),Z7070,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z218 65),Z4606,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1224,(R Z5504 u91 91),Z1224,Z1224⟩,⟨Z2240,(R Z6638 u46 46),Z2240,Z2240⟩,⟨(R u121 Z3037 121),Z7212,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z5071 u87 87),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1495 u94 94),Z5821,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6795,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3413,Z7364,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z725 15),(R Z5204 u87 87),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1815,Z6042,Z1815,Z1815⟩,⟨Z2690,Z6929,Z2690,Z2690⟩,⟨Z3722,Z7520,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4238 u87 87),(R Z7843 u46 46),(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),(R Z5400 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2126 121),Z6382,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 Z2905 128),Z7109,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u4 Z335 4),Z4674,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1288,Z5565,Z1288,Z1288⟩,⟨Z2295,Z6713,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7251 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z5097 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1553,Z5845,Z1553,Z1553⟩,⟨(R u128 Z2496 128),(R Z6839 u94 94),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3493,Z7420,Z3493,Z3493⟩⟩,⟨⟨(R u65 Z849 65),(R Z5229 u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1857 68),Z6118,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2728 53),(R Z6961 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3763,(R Z7594 u94 94),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4298,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1105,(R Z5424 u91 91),Z1105,Z1105⟩,⟨(R u106 Z2182 106),(R Z6478 u46 46),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2938 121),Z7164,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4702,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1338,Z5582,Z1338,Z1338⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6738 u94 94),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u128 Z3244 128),(R Z7283 u46 46),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R Z651 u79 79),Z5160,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1640 96),Z5862,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2585,Z6885,Z2585,Z2585⟩,⟨Z3574,(R Z7445 u94 94),Z3574,Z3574⟩⟩,⟨⟨Z901,(R (R Z5289 u87 87) u124 124),Z901,Z901⟩,⟨(R u102 Z1969 102),Z6202,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2754 53),(R Z6998 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3833,(R Z7649 u94 94),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4354 u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1151,(R (R Z5485 u91 91) u124 124),Z1151,Z1151⟩,⟨Z2220,(R (R Z6554 u46 46) u94 94),Z2220,Z2220⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7189,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z440,Z4719,Z440,Z440⟩,⟨(R Z1415 u32 32),Z5802,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u15 Z2420 15),(R Z6769 u94 94),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3325,(R Z7310 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z709 15),Z5179,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R (R Z1738 u38 38) u42 42),Z5974,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2647,Z6911,Z2647,Z2647⟩,⟨Z3620,Z7477,Z3620,Z3620⟩⟩,⟨⟨Z942,(R Z5305 u87 87),Z942,Z942⟩,⟨(R u103 (R Z2024 u101 101) 103),Z6266,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z2806,Z7038,Z2806,Z2806⟩,⟨Z3878,Z7702,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4178 u124 124),(R (R Z7764 u46 46) u94 94),(R u1 Z17 1)⟩,⟨(R u68 Z1004 68),Z5338,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2083,(R Z6334 u46 46),Z2083,Z2083⟩,⟨Z2891,Z7076,Z2891,Z2891⟩⟩,⟨⟨(R Z251 u38 38),Z4614,(R Z251 u38 38),(R Z251 u38 38)⟩,⟨Z1235,(R Z5508 u91 91),Z1235,Z1235⟩,⟨Z2250,Z6656,Z2250,Z2250⟩,⟨Z3072,Z7224,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z560 4),Z5080,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1499,(R Z5832 u124 124),Z1499,Z1499⟩,⟨(R u128 Z2483 128),Z6803,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3420,Z7368,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5208 u87 87) u91 91),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u4 Z1827 4),Z6058,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2699,Z6935,Z2699,Z2699⟩,⟨Z3730,(R Z7529 u94 94),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4245 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),Z5404,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u106 Z2166 106),Z6406,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2918 57),(R Z7124 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4681 u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1305,(R Z5569 u124 124),Z1305,Z1305⟩,⟨(R Z2320 u46 46),Z6718,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7255 u94 94),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z599,(R Z5101 u91 91),Z599,Z599⟩,⟨(R u15 Z1567 15),Z5849,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u128 Z2500 128),(R Z6845 u94 94),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3501,Z7425,Z3501,Z3501⟩⟩,⟨⟨Z864,(R Z5234 u87 87),Z864,Z864⟩,⟨(R u68 Z1863 68),Z6138,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2735 53),Z6973,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3780,(R Z7627 u46 46),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4304 u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1118,(R (R Z5428 u91 91) u124 124),Z1118,Z1118⟩,⟨(R u106 Z2186 106),Z6502,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2942 121),Z7175,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z387,Z4707,Z387,Z387⟩,⟨Z1347,Z5586,Z1347,Z1347⟩,⟨(R u102 Z2388 102),Z6745,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3255,Z7290,Z3255,Z3255⟩⟩,⟨⟨(R u14 Z657 14),Z5164,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5866 u124 124),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2607,Z6892,Z2607,Z2607⟩,⟨Z3581,(R Z7450 u94 94),Z3581,Z3581⟩⟩,⟨⟨Z914,(R Z5293 u87 87),Z914,Z914⟩,⟨(R u102 (R Z1973 u101 101) 102),(R Z6220 u46 46),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u53 Z2760 53),(R Z7005 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3858,Z7658,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4368 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1186,(R (R Z5491 u91 91) u124 124),Z1186,Z1186⟩,⟨Z2224,(R Z6562 u94 94),Z2224,Z2224⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7193,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4726 u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1432 96),(R Z5808 u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u103 Z2432 103),Z6776,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3341,Z7330,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z713 15),Z5183,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5990 u94 94),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2660,Z6915,Z2660,Z2660⟩,⟨Z3641,(R Z7484 u46 46),Z3641,Z3641⟩⟩,⟨⟨(R Z967 u91 91),(R Z5309 u87 87),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6276,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u53 Z2817 53),(R Z7049 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3882,(R Z7733 u94 94),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4194 u87 87) u91 91),Z7806,(R u65 Z22 65)⟩,⟨(R u68 Z1012 68),(R Z5387 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u57 Z2102 57),Z6342,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u128 Z2896 128),Z7080,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u102 Z270 102),Z4652,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨(R u57 Z1250 57),Z5555,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2264 u42 42),Z6666,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3076,Z7235,Z3076,Z3076⟩⟩,⟨⟨(R u4 Z566 4),(R Z5085 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u14 Z1508 14),Z5837,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2487,Z6820,Z2487,Z2487⟩,⟨Z3456,Z7400,Z3456,Z3456⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R (R Z5216 u87 87) u91 91),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u4 Z1834 4),Z6078,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2714 u124 124),Z6939,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3737,Z7575,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4250 u87 87),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1087,(R Z5409 u124 124),Z1087,Z1087⟩,⟨(R u106 Z2174 106),(R Z6434 u46 46),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2929 57),(R Z7132 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4688,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1317,Z5573,Z1317,Z1317⟩,⟨Z2334,(R Z6727 u46 46),Z2334,Z2334⟩,⟨Z3211,Z7262,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z615 15),Z5110,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1571,Z5853,Z1571,Z1571⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6858,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3534,Z7431,Z3534,Z3534⟩⟩,⟨⟨Z885,(R Z5281 u87 87),Z885,Z885⟩,⟨(R u102 Z1961 102),Z6160,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u117 Z2741 117),Z6980,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3792,(R Z7639 u46 46),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4333 u91 91),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1125,(R Z5474 u91 91),Z1125,Z1125⟩,⟨Z2194,Z6526,Z2194,Z2194⟩,⟨Z2946,Z7179,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z421 65),(R Z4711 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1364,Z5794,Z1364,Z1364⟩,⟨Z2404,Z6751,Z2404,Z2404⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z7297 u94 94),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u14 Z664 14),Z5171,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1659,(R Z5870 u124 124),Z1659,Z1659⟩,⟨Z2611,Z6902,Z2611,Z2611⟩,⟨Z3589,Z7465,Z3589,Z3589⟩⟩,⟨⟨Z919,(R Z5297 u87 87),Z919,Z919⟩,⟨(R u103 Z2009 103),Z6234,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 (R u102 Z2782 102) 117),(R Z7023 u46 46),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩,⟨Z3862,Z7675,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4414,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1198,(R Z5495 u91 91),Z1198,Z1198⟩,⟨Z2232,Z6594,Z2232,Z2232⟩,⟨(R u57 Z3002 57),Z7197,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z517,(R (R Z5058 u87 87) u91 91),Z517,Z517⟩,⟨Z1469,Z5813,Z1469,Z1469⟩,⟨(R u103 Z2441 103),Z6782,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3355,(R Z7343 u94 94),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z717 15),Z5189,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1788 u39 39),Z6006,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2666,Z6921,Z2666,Z2666⟩,⟨Z3651,Z7503,Z3651,Z3651⟩⟩,⟨⟨(R u4 Z973 4),(R Z5313 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z2052 u38 38) u39 39),Z6286,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R u117 Z2834 117),(R Z7058 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3886,(R Z7738 u94 94),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4228 u87 87),Z7834,(R u65 Z26 65)⟩,⟨Z1018,Z5393,Z1018,Z1018⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6362 u94 94),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2901,(R Z7091 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R u15 Z295 15),(R Z4663 u124 124),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R u121 Z1271 121),Z5561,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2269 106),(R Z6690 u46 46),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7243,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z5093 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1518,Z5841,Z1518,Z1518⟩,⟨(R u128 Z2492 128),Z6827,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3467,Z7412,Z3467,Z3467⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5221 u87 87) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1848 68),Z6094,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2718 u124 124),Z6943,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3758,(R Z7584 u46 46),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4278,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1093,Z5414,Z1093,Z1093⟩,⟨(R u106 Z2178 106),Z6462,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2934 121),(R Z7141 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4692,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1334,(R Z5578 u124 124),Z1334,Z1334⟩,⟨(R Z2346 u101 101),Z6734,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨(R Z3235 u64 64),Z7275,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z5114,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),Z5858,(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2560,Z6875,Z2560,Z2560⟩,⟨Z3546,Z7439,Z3546,Z3546⟩⟩,⟨⟨Z891,(R Z5285 u87 87),Z891,Z891⟩,⟨(R u102 Z1965 102),Z6176,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u117 Z2748 117),Z6989,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3827,(R Z7645 u94 94),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4345 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1134,(R Z5479 u91 91),Z1134,Z1134⟩,⟨Z2212,(R Z6546 u94 94),Z2212,Z2212⟩,⟨(R u57 Z2951 57),Z7183,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4715,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1397,Z5798,Z1397,Z1397⟩,⟨(R u15 Z2411 15),(R Z6760 u46 46),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7301,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R Z5175 u124 124),(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R Z1706 u101 101),Z5958,(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨Z2635,(R Z6907 u94 94),Z2635,Z2635⟩,⟨Z3595,Z7472,Z3595,Z3595⟩⟩,⟨⟨Z935,(R Z5301 u87 87),Z935,Z935⟩,⟨(R u103 Z2013 103),(R Z6254 u94 94),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2786 117),(R Z7031 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3874,(R (R Z7693 u46 46) u94 94),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4600,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1219 96),(R Z5499 u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2236,(R Z6614 u46 46),Z2236,Z2236⟩,⟨(R u57 Z3012 57),Z7204,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z5066 u87 87),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1473,Z5817,Z1473,Z1473⟩,⟨Z2459,Z6788,Z2459,Z2459⟩,⟨Z3375,(R (R Z7358 u46 46) u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z5193 u87 87) u91 91),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u103 Z1802 103),Z6022,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2671,Z6925,Z2671,Z2671⟩,⟨Z3692,(R Z7512 u94 94),Z3692,Z3692⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5324 u91 91) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6306,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7065,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,⟨(R Z4130 u91 91),(R Z7752 u94 94),(R Z4130 u91 91),(R Z4130 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4167,(R Z7760 u94 94),(R u1 Z7 1)⟩,⟨(R u4 Z990 4),Z5335,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u102 Z2068 102),Z6322,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R Z2881 u64 64),Z7071,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z225 u101 101),Z4607,(R Z225 u101 101),(R Z225 u101 101)⟩,⟨(R u96 Z1226 96),(R Z5505 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2241,Z6642,Z2241,Z2241⟩,⟨(R u121 Z3039 121),(R Z7217 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z5072 u87 87),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1496 u94 94),Z5822,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6796 u94 94),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3415,Z7365,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5205 u87 87) u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1818,Z6044,Z1818,Z1818⟩,⟨Z2691,Z6930,Z2691,Z2691⟩,⟨Z3726,(R Z7522 u94 94),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4240 u87 87),(R Z7844 u46 46),(R u65 Z31 65)⟩,⟨(R u117 Z1056 117),Z5401,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2128 121),Z6390,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2908,(R Z7114 u46 46),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z339 4),Z4676,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1299,Z5566,Z1299,Z1299⟩,⟨(R Z2316 u46 46),Z6714,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3158,(R Z7252 u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z590 68),(R Z5098 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1564,Z5846,Z1564,Z1564⟩,⟨(R u128 Z2497 128),(R Z6842 u94 94),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3496,Z7421,Z3496,Z3496⟩⟩,⟨⟨(R u65 Z851 65),(R Z5231 u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1859 68),Z6126,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),(R Z6967 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3775,(R Z7595 u94 94),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4301 u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1108,(R Z5425 u91 91),Z1108,Z1108⟩,⟨(R u106 Z2183 106),Z6482,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2939 121),(R Z7167 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4704,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1339 u94 94),Z5583,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u106 Z2380 106),Z6739,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u128 Z3245 128),Z7284,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u14 Z653 14),Z5161,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5863 u124 124),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2599,Z6886,Z2599,Z2599⟩,⟨Z3575,(R Z7447 u94 94),Z3575,Z3575⟩⟩,⟨⟨Z908,(R Z5290 u87 87),Z908,Z908⟩,⟨(R u102 Z1970 102),Z6206,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u53 Z2755 53),(R Z6999 u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3837,(R Z7650 u94 94),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4358 u91 91) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1153,(R Z5488 u91 91),Z1153,Z1153⟩,⟨Z2221,(R (R Z6556 u46 46) u94 94),Z2221,Z2221⟩,⟨(R u121 Z2979 121),Z7190,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4721 u124 124),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1419 u32 32),Z5803,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2428,Z6770,Z2428,Z2428⟩,⟨Z3331,(R Z7322 u94 94),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z710 15),(R Z5180 u124 124),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5978,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2648,Z6912,Z2648,Z2648⟩,⟨Z3632,(R Z7479 u46 46),Z3632,Z3632⟩⟩,⟨⟨Z947,(R Z5306 u87 87),Z947,Z947⟩,⟨(R u103 (R Z2025 u101 101) 103),Z6270,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R u53 Z2807 53),Z7042,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3879,Z7718,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4182,Z7788,(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),Z5339,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u57 Z2095 57),(R Z6336 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z2893 128),Z7077,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z257,Z4616,Z257,Z257⟩,⟨(R u57 Z1239 57),Z5551,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2252,(R Z6660 u46 46),Z2252,Z2252⟩,⟨(R Z3073 u64 64),(R Z7228 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z5081,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1505,Z5833,Z1505,Z1505⟩,⟨Z2484,Z6809,Z2484,Z2484⟩,⟨Z3422,Z7389,Z3422,Z3422⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5213 u87 87) u91 91),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u4 Z1828 4),(R Z6062 u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2704,(R Z6936 u94 94),Z2704,Z2704⟩,⟨Z3732,Z7567,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4246 u87 87),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5405 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u106 Z2169 106),(R Z6410 u94 94),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2921 57),Z7126,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4682 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1310,Z5570,Z1310,Z1310⟩,⟨Z2321,Z6719,Z2321,Z2321⟩,⟨(R (R Z3182 u46 46) u64 64),Z7259,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z5106,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1568,(R Z5850 u124 124),Z1568,Z1568⟩,⟨Z2502,(R Z6846 u94 94),Z2502,Z2502⟩,⟨Z3506,Z7428,Z3506,Z3506⟩⟩,⟨⟨Z866,(R Z5278 u87 87),Z866,Z866⟩,⟨(R u68 Z1864 68),Z6140,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),Z6976,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3784,(R Z7628 u46 46),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4306,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1121,(R Z5429 u91 91),Z1121,Z1121⟩,⟨(R u106 Z2187 106),Z6514,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2943 121),Z7176,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4708,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1349,Z5789,Z1349,Z1349⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6746,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3256,Z7294,Z3256,Z3256⟩⟩,⟨⟨(R u14 Z658 14),Z5166,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5867 u124 124),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2608,(R Z6897 u46 46),Z2608,Z2608⟩,⟨Z3583,(R Z7451 u94 94),Z3583,Z3583⟩⟩,⟨⟨Z915,(R Z5294 u87 87),Z915,Z915⟩,⟨(R u102 (R Z1974 u101 101) 102),Z6222,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u53 Z2762 53),Z7006,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3859,Z7662,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4398,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1189,(R Z5492 u91 91),Z1189,Z1189⟩,⟨Z2225,(R Z6586 u46 46),Z2225,Z2225⟩,⟨Z2999,Z7194,Z2999,Z2999⟩⟩,⟨⟨Z493,(R Z4727 u124 124),Z493,Z493⟩,⟨(R (R Z1444 u91 91) u124 124),Z5809,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u103 Z2435 103),Z6777,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3351,(R Z7333 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z714 15),Z5186,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5992 u94 94),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2661,Z6917,Z2661,Z2661⟩,⟨Z3642,Z7486,Z3642,Z3642⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R (R Z5310 u87 87) u124 124),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z2030,(R Z6278 u46 46),Z2030,Z2030⟩,⟨(R u53 Z2819 53),Z7050,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3883,(R Z7735 u94 94),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4198 u87 87),Z7810,(R u65 Z23 65)⟩,⟨(R u68 Z1013 68),Z5388,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6350,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2897,(R Z7085 u94 94),Z2897,Z2897⟩⟩,⟨⟨(R Z275 u78 78),Z4656,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u57 Z1251 57),(R Z5556 u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2266 u42 42),Z6678,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7238 u94 94),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z574 68),Z5086,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1509,Z5838,Z1509,Z1509⟩,⟨(R u128 Z2488 128),Z6823,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3460,(R Z7401 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z5218 u87 87) u91 91),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1836 4),Z6082,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2715,Z6940,Z2715,Z2715⟩,⟨Z3739,Z7576,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4252 u87 87),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,Z5411,Z1088,Z1088⟩,⟨(R u106 Z2175 106),Z6442,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2930 121),(R (R Z7133 u46 46) u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4689,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1322,(R Z5574 u124 124),Z1322,Z1322⟩,⟨(R Z2342 u101 101),Z6728,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R Z3232 u64 64),Z7266,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z644,Z5111,Z644,Z644⟩,⟨(R u15 Z1572 15),Z5855,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6861,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3539,Z7432,Z3539,Z3539⟩⟩,⟨⟨Z887,(R (R Z5282 u87 87) u124 124),Z887,Z887⟩,⟨(R u102 Z1962 102),Z6162,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u117 Z2742 117),(R Z6982 u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3799,Z7641,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4334 u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1126 u94 94),(R Z5475 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2196,(R Z6534 u94 94),Z2196,Z2196⟩,⟨(R u57 Z2947 57),Z7180,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4712 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1366,Z5795,Z1366,Z1366⟩,⟨(R u15 Z2405 15),Z6753,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7298,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u14 Z666 14),Z5172,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u1 Z1663 1),Z5871,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z6904,Z2613,Z2613⟩,⟨Z3591,Z7466,Z3591,Z3591⟩⟩,⟨⟨Z922,(R Z5298 u87 87),Z922,Z922⟩,⟨(R u103 Z2010 103),Z6236,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2783 117),Z7024,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3866,(R Z7678 u46 46),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4418,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1203 u32 32),(R (R Z5496 u91 91) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2233,Z6602,Z2233,Z2233⟩,⟨(R u57 Z3003 57),(R Z7198 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z523,(R Z5059 u87 87),Z523,Z523⟩,⟨Z1470,(R Z5814 u124 124),Z1470,Z1470⟩,⟨(R u103 Z2444 103),(R Z6783 u94 94),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3357,(R Z7353 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z718 15),(R Z5190 u124 124),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1789,Z6010,Z1789,Z1789⟩,⟨Z2667,(R Z6922 u94 94),Z2667,Z2667⟩,⟨Z3689,(R Z7508 u46 46),Z3689,Z3689⟩⟩,⟨⟨(R u4 Z976 4),(R Z5318 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z2053 u38 38) u39 39),Z6294,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7059,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,⟨(R Z3914 u91 91),(R Z7739 u94 94),(R Z3914 u91 91),(R Z3914 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4230 u87 87),Z7835,(R u65 Z27 65)⟩,⟨Z1023,(R Z5394 u124 124),Z1023,Z1023⟩,⟨(R u121 Z2121 121),Z6366,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 Z2902 128),Z7093,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4664 u124 124),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u121 Z1279 121),Z5562,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2270 106),(R Z6692 u46 46),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7244 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z5094 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u14 Z1519 14),Z5842,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2493,(R Z6829 u94 94),Z2493,Z2493⟩,⟨Z3488,(R Z7413 u94 94),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z840 65),(R Z5226 u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1851 68),Z6106,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2721 53),Z6944,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3759,Z7586,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z88,Z4282,Z88,Z88⟩,⟨Z1098,(R Z5415 u124 124),Z1098,Z1098⟩,⟨(R u106 Z2179 106),Z6466,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2935 121),Z7142,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4694,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1335 u94 94),Z5579,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2347 u101 101),Z6735,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3237,Z7278,Z3237,Z3237⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z5157,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 Z1637 96),Z5859,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2576,(R Z6878 u46 46),Z2576,Z2576⟩,⟨Z3547,(R Z7440 u46 46),Z3547,Z3547⟩⟩,⟨⟨Z895,(R Z5286 u87 87),Z895,Z895⟩,⟨(R u102 Z1966 102),Z6182,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u117 Z2750 117),(R Z6992 u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3828,(R Z7646 u94 94),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4346 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1135,(R Z5481 u91 91),Z1135,Z1135⟩,⟨Z2214,(R Z6548 u94 94),Z2214,Z2214⟩,⟨(R u57 Z2953 57),(R Z7184 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4716,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1398,(R Z5799 u124 124),Z1398,Z1398⟩,⟨Z2413,Z6761,Z2413,Z2413⟩,⟨(R u128 (R Z3311 u124 124) 128),Z7302,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨(R u15 Z706 15),Z5176,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1712,Z5962,Z1712,Z1712⟩,⟨Z2639,Z6908,Z2639,Z2639⟩,⟨Z3596,Z7474,Z3596,Z3596⟩⟩,⟨⟨Z938,(R Z5302 u87 87),Z938,Z938⟩,⟨(R u103 Z2021 103),(R Z6256 u94 94),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z7032 u46 46),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩,⟨Z3875,(R Z7694 u94 94),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4602,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1221,(R (R Z5500 u91 91) u124 124),Z1221,Z1221⟩,⟨Z2237,Z6618,Z2237,Z2237⟩,⟨(R u57 Z3014 57),(R Z7205 u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z5067 u87 87),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1485,Z5818,Z1485,Z1485⟩,⟨Z2461,(R Z6789 u46 46),Z2461,Z2461⟩,⟨Z3382,(R Z7359 u94 94),Z3382,Z3382⟩⟩,⟨⟨(R u15 Z722 15),(R Z5194 u87 87),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u103 Z1803 103),Z6030,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2674,Z6926,Z2674,Z2674⟩,⟨Z3694,Z7513,Z3694,Z3694⟩⟩,⟨⟨(R u4 Z984 4),(R Z5326 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 (R u102 Z2059 102) 103),(R Z6310 u94 94),(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨Z2859,Z7066,Z2859,Z2859⟩,⟨Z4134,(R Z7754 u94 94),Z4134,Z4134⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4174,(R Z7761 u94 94),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),Z5336,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u102 Z2070 102),Z6326,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z2883 u64 64),(R Z7072 u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z228,(R Z4610 u124 124),Z228,Z228⟩,⟨(R u96 Z1228 96),(R (R Z5506 u91 91) u124 124),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2242,Z6646,Z2242,Z2242⟩,⟨(R (R Z3050 u91 91) u124 124),Z7218,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u4 Z555 4),Z5074,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1497 u94 94),Z5824,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6797,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3417,(R Z7366 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z728 15),(R Z5206 u87 87),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u4 Z1822 4),Z6050,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2693,Z6933,Z2693,Z2693⟩,⟨Z3727,(R (R Z7527 u46 46) u94 94),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4242 u87 87) u124 124),Z7846,(R u65 Z32 65)⟩,⟨(R u117 Z1058 117),Z5402,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u106 Z2163 106),Z6394,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2914 57),(R Z7118 u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4678,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1300,Z5567,Z1300,Z1300⟩,⟨(R Z2318 u46 46),Z6716,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7253 u46 46) u94 94),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z5099 u91 91) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u15 Z1565 15),(R Z5847 u124 124),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2498,(R Z6843 u94 94),Z2498,Z2498⟩,⟨Z3498,Z7423,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5232 u87 87) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1860 68),(R Z6130 u94 94),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2731 53),Z6968,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3776,(R Z7601 u46 46),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4302 u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1114,(R Z5426 u91 91),Z1114,Z1114⟩,⟨(R u106 Z2184 106),Z6486,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2940 121),(R Z7168 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4705,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1340 u94 94),(R Z5584 u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u102 Z2382 102),Z6742,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u128 Z3246 128),(R Z7287 u46 46),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u14 Z654 14),(R Z5162 u124 124),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5864,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2601,Z6888,Z2601,Z2601⟩,⟨Z3577,(R Z7448 u94 94),Z3577,Z3577⟩⟩,⟨⟨Z911,(R Z5291 u87 87),Z911,Z911⟩,⟨(R u102 (R Z1971 u101 101) 102),Z6214,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R u53 Z2757 53),Z7003,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3840,(R Z7656 u46 46),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4362 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1155,(R Z5489 u91 91),Z1155,Z1155⟩,⟨Z2222,(R Z6558 u94 94),Z2222,Z2222⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7191,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4722 u124 124),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1420 u32 32),(R Z5804 u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u103 Z2429 103),Z6774,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3337,Z7323,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z711 15),Z5181,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u102 Z1744 102),Z5982,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2649,(R Z6913 u46 46),Z2649,Z2649⟩,⟨Z3633,Z7480,Z3633,Z3633⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R (R Z5307 u87 87) u124 124),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6272,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u53 Z2808 53),(R Z7043 u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3880,Z7720,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4186,(R Z7791 u46 46),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),Z5383,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2097 57),Z6338,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u128 Z2894 128),(R Z7078 u46 46),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u102 Z258 102),Z4636,(R u102 Z258 102),(R u102 Z258 102)⟩,⟨(R u57 Z1242 57),Z5552,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2259,Z6662,Z2259,Z2259⟩,⟨(R Z3074 u64 64),Z7229,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z5082,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u14 Z1506 14),Z5834,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2485,Z6818,Z2485,Z2485⟩,⟨Z3424,(R Z7392 u46 46),Z3424,Z3424⟩⟩,⟨⟨Z758,(R (R Z5214 u87 87) u91 91),Z758,Z758⟩,⟨(R u4 Z1831 4),Z6066,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2705,Z6937,Z2705,Z2705⟩,⟨Z3733,(R Z7568 u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4247 u87 87),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1070 u87 87),Z5407,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u106 Z2171 106),Z6414,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2922 57),(R Z7128 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4684 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1313,Z5571,Z1313,Z1313⟩,⟨Z2325,(R Z6721 u94 94),Z2325,Z2325⟩,⟨(R Z3183 u46 46),Z7260,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z5108,(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨(R u15 Z1569 15),(R Z5851 u124 124),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6852 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3527,Z7429,Z3527,Z3527⟩⟩,⟨⟨Z869,(R Z5279 u87 87),Z869,Z869⟩,⟨(R u53 Z1888 53),Z6148,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2738 117),(R Z6978 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3787,(R Z7633 u94 94),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4310,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1123 u94 94),(R Z5430 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u106 Z2188 106),(R Z6518 u46 46),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2944 121),Z7177,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4709 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,Z5792,Z1358,Z1358⟩,⟨Z2401,Z6748,Z2401,Z2401⟩,⟨Z3263,Z7295,Z3263,Z3263⟩⟩,⟨⟨(R u14 Z660 14),Z5168,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5868,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2609,Z6898,Z2609,Z2609⟩,⟨Z3585,(R Z7457 u46 46),Z3585,Z3585⟩⟩,⟨⟨Z916,(R (R Z5295 u87 87) u124 124),Z916,Z916⟩,⟨(R u102 (R Z1975 u101 101) 102),Z6224,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u117 Z2780 117),Z7014,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3860,Z7673,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4406,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1192,(R Z5493 u91 91),Z1192,Z1192⟩,⟨Z2226,Z6590,Z2226,Z2226⟩,⟨(R u57 Z3000 57),Z7195,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z499 15),Z4730,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1447,(R Z5811 u124 124),Z1447,Z1447⟩,⟨(R u103 Z2438 103),Z6780,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3352,Z7334,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z715 15),(R Z5187 u124 124),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1765,Z5998,Z1765,Z1765⟩,⟨Z2662,Z6919,Z2662,Z2662⟩,⟨Z3644,Z7501,Z3644,Z3644⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R Z5311 u87 87) u124 124),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2047,(R Z6280 u46 46),Z2047,Z2047⟩,⟨(R u53 Z2821 53),Z7053,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3884,(R Z7736 u94 94),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4218 u87 87),(R Z7828 u46 46),(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),Z5389,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6354,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u128 Z2899 128),Z7086,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z281,(R Z4661 u124 124),Z281,Z281⟩,⟨(R u121 Z1268 121),Z5557,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2267,Z6680,Z2267,Z2267⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7239,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),Z5087,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u14 Z1510 14),Z5839,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2489,(R Z6825 u46 46),Z2489,Z2489⟩,⟨Z3462,Z7408,Z3462,Z3462⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R (R Z5219 u87 87) u91 91) u124 124),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u4 Z1837 4),(R Z6086 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2716 u124 124),Z6941,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3741,(R Z7578 u94 94),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4254 u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1090,(R Z5412 u124 124),Z1090,Z1090⟩,⟨(R u106 Z2176 106),(R Z6454 u94 94),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2932 121),(R Z7134 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4690,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1328,Z5576,Z1328,Z1328⟩,⟨Z2344,Z6732,Z2344,Z2344⟩,⟨(R Z3233 u64 64),Z7269,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z645,(R Z5112 u124 124),Z645,Z645⟩,⟨(R u15 Z1573 15),Z5856,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6870 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3540,(R Z7434 u94 94),Z3540,Z3540⟩⟩,⟨⟨Z888,(R Z5283 u87 87),Z888,Z888⟩,⟨(R u102 Z1963 102),Z6172,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u117 Z2743 117),Z6983,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3823,(R Z7643 u94 94),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4338 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1127 u94 94),(R Z5477 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2198,(R Z6538 u94 94),Z2198,Z2198⟩,⟨(R u57 Z2948 57),Z7181,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4713,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1367,Z5796,Z1367,Z1367⟩,⟨Z2407,(R Z6754 u94 94),Z2407,Z2407⟩,⟨(R u128 (R u96 Z3305 96) 128),Z7299,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u14 Z669 14),Z5173,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u65 Z1689 65),(R Z5872 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,Z6905,Z2623,Z2623⟩,⟨Z3593,(R Z7470 u46 46),Z3593,Z3593⟩⟩,⟨⟨Z924,(R Z5299 u87 87),Z924,Z924⟩,⟨(R u103 Z2011 103),Z6246,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2784 117),(R Z7027 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3868,Z7679,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4596,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1207 u32 32),(R Z5497 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2234,Z6606,Z2234,Z2234⟩,⟨(R u57 Z3010 57),Z7199,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5064 u87 87),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1471,(R Z5815 u124 124),Z1471,Z1471⟩,⟨(R Z2450 u79 79),Z6784,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3359,(R Z7356 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z719 15),(R Z5191 u124 124),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1790 u39 39),(R Z6014 u46 46),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2668,Z6923,Z2668,Z2668⟩,⟨Z3690,Z7509,Z3690,Z3690⟩⟩,⟨⟨(R u4 Z978 4),(R Z5321 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2055 u39 39),Z6298,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2843 117),Z7062,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨(R Z4122 u87 87),(R Z7746 u94 94),(R Z4122 u87 87),(R Z4122 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4232 u87 87),(R Z7837 u46 46),(R u65 Z28 65)⟩,⟨(R u53 Z1027 53),Z5395,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 Z2123 121),Z6370,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 Z2903 128),Z7098,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4668,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u121 Z1280 121),(R Z5563 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2272 106),(R Z6694 u46 46),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7245,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z5095 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u14 Z1520 14),Z5843,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u128 Z2494 128),Z6831,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3489,Z7414,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z843 65),(R Z5227 u87 87),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1853 68),Z6110,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2724 53),Z6947,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3760,(R Z7588 u94 94),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4286,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1100,(R Z5416 u124 124),Z1100,Z1100⟩,⟨(R u106 Z2180 106),Z6470,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2936 121),(R Z7159 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4698 u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1336 u94 94),Z5580,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u106 Z2375 106),Z6736,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u128 Z3242 128),(R Z7279 u46 46),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z5158,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u96 Z1638 96),(R Z5860 u124 124),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2581,(R Z6879 u46 46),Z2581,Z2581⟩,⟨Z3550,Z7441,Z3550,Z3550⟩⟩,⟨⟨Z897,(R Z5287 u87 87),Z897,Z897⟩,⟨(R u102 Z1967 102),Z6186,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u117 (R Z2752 u101 101) 117),(R Z6995 u94 94),(R u117 (R Z2752 u101 101) 117),(R u117 (R Z2752 u101 101) 117)⟩,⟨Z3829,(R Z7647 u94 94),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4347 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1137,(R Z5482 u91 91),Z1137,Z1137⟩,⟨Z2215,(R Z6550 u94 94),Z2215,Z2215⟩,⟨(R u57 Z2955 57),Z7185,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4717,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1403,Z5800,Z1403,Z1403⟩,⟨(R u15 Z2414 15),Z6764,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3317,(R Z7303 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z707 15),Z5177,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5966,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2644,Z6909,Z2644,Z2644⟩,⟨Z3601,(R Z7475 u46 46),Z3601,Z3601⟩⟩,⟨⟨Z940,(R Z5303 u87 87),Z940,Z940⟩,⟨(R u103 Z2022 103),Z6260,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2788 117),Z7034,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3876,(R Z7695 u94 94),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4604,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1222 96),(R Z5502 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2238,Z6622,Z2238,Z2238⟩,⟨(R u57 Z3015 57),Z7206,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z546,(R Z5069 u87 87),Z546,Z546⟩,⟨Z1487,Z5819,Z1487,Z1487⟩,⟨Z2463,Z6790,Z2463,Z2463⟩,⟨Z3388,(R Z7360 u94 94),Z3388,Z3388⟩⟩,⟨⟨(R u15 Z723 15),(R Z5200 u87 87),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1805,Z6036,Z1805,Z1805⟩,⟨Z2677,Z6927,Z2677,Z2677⟩,⟨Z3718,Z7514,Z3718,Z3718⟩⟩,⟨⟨(R u4 Z986 4),Z5331,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 (R u102 Z2060 102) 103),(R Z6312 u94 94),(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨Z2875,Z7068,Z2875,Z2875⟩,⟨Z4161,(R (R Z7755 u46 46) u94 94),Z4161,Z4161⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4175,(R (R Z7763 u46 46) u94 94),(R u1 Z16 1)⟩,⟨(R u68 Z1002 68),(R Z5337 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u102 Z2072 102),Z6330,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u128 Z2890 128),Z7073,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u14 Z242 14),(R Z4612 u124 124),(R u14 Z242 14),(R u14 Z242 14)⟩,⟨(R Z1231 u87 87),(R (R Z5507 u91 91) u124 124),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2248,Z6654,Z2248,Z2248⟩,⟨Z3068,(R Z7223 u46 46),Z3068,Z3068⟩⟩,⟨⟨(R u4 Z557 4),Z5079,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1498 u94 94),Z5828,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6798,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3418,Z7367,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z729 15),(R Z5207 u87 87),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u4 Z1825 4),Z6054,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2695,Z6934,Z2695,Z2695⟩,⟨Z3729,(R Z7528 u94 94),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4244 u87 87) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1059 117),Z5403,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u106 Z2164 106),Z6402,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2917 57),Z7119,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4680,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1302,Z5568,Z1302,Z1302⟩,⟨(R Z2319 u46 46),Z6717,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3180 u64 64),(R Z7254 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z595,(R Z5100 u91 91),Z595,Z595⟩,⟨Z1566,Z5848,Z1566,Z1566⟩,⟨(R u128 Z2499 128),(R (R Z6844 u46 46) u94 94),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3500,(R Z7424 u94 94),Z3500,Z3500⟩⟩,⟨⟨Z859,(R Z5233 u87 87),Z859,Z859⟩,⟨(R u68 Z1862 68),Z6134,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2732 53),(R Z6972 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3778,Z7602,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4303 u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1115,(R Z5427 u91 91),Z1115,Z1115⟩,⟨(R u106 Z2185 106),(R Z6494 u94 94),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2941 121),Z7173,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4706,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1346,(R Z5585 u124 124),Z1346,Z1346⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z6744 u46 46),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u128 Z3247 128),(R Z7288 u46 46),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u14 Z655 14),Z5163,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u96 Z1649 96),Z5865,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2602,(R Z6891 u94 94),Z2602,Z2602⟩,⟨Z3579,(R (R Z7449 u46 46) u94 94),Z3579,Z3579⟩⟩,⟨⟨Z913,(R Z5292 u87 87),Z913,Z913⟩,⟨(R u102 (R Z1972 u101 101) 102),(R Z6218 u46 46),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R u53 Z2758 53),Z7004,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3854,Z7657,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4366 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1182,(R Z5490 u91 91),Z1182,Z1182⟩,⟨Z2223,(R Z6560 u94 94),Z2223,Z2223⟩,⟨(R u121 Z2981 121),(R Z7192 u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4725 u124 124),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u96 Z1431 96),Z5807,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2430,(R Z6775 u46 46),Z2430,Z2430⟩,⟨Z3339,Z7329,Z3339,Z3339⟩⟩,⟨⟨(R u15 Z712 15),Z5182,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u106 Z1746 106),Z5986,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2658,Z6914,Z2658,Z2658⟩,⟨Z3637,(R Z7483 u46 46),Z3637,Z3637⟩⟩,⟨⟨(R Z966 u87 87),(R Z5308 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u103 (R Z2027 u101 101) 103),Z6274,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u53 Z2810 53),Z7044,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3881,Z7724,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4190 u87 87),Z7803,(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),Z5386,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u57 Z2100 57),Z6340,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2895,Z7079,Z2895,Z2895⟩⟩,⟨⟨(R u102 Z264 102),(R Z4638 u124 124),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R u57 Z1248 57),Z5554,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2261,Z6664,Z2261,Z2261⟩,⟨(R Z3075 u64 64),(R Z7234 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z5084,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1507,(R Z5835 u124 124),Z1507,Z1507⟩,⟨(R u128 Z2486 128),(R Z6819 u94 94),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3427,Z7395,Z3427,Z3427⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R (R Z5215 u87 87) u91 91),(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u4 Z1833 4),Z6070,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2713 u124 124),Z6938,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3735,(R Z7574 u46 46),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4248 u87 87),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1076,Z5408,Z1076,Z1076⟩,⟨(R u106 Z2173 106),Z6422,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2928 57),(R Z7131 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4686,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1316,Z5572,Z1316,Z1316⟩,⟨Z2328,Z6722,Z2328,Z2328⟩,⟨(R Z3209 u94 94),(R Z7261 u46 46),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u14 Z609 14),Z5109,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u15 Z1570 15),Z5852,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6853,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3531,(R Z7430 u46 46),Z3531,Z3531⟩⟩,⟨⟨Z882,(R Z5280 u87 87),Z882,Z882⟩,⟨(R u53 Z1891 53),(R Z6154 u46 46),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2739 117),Z6979,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3789,Z7635,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4314 u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1124 u94 94),(R Z5473 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2189,Z6522,Z2189,Z2189⟩,⟨(R u121 Z2945 121),(R Z7178 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4710 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1363,(R Z5793 u124 124),Z1363,Z1363⟩,⟨Z2402,Z6749,Z2402,Z2402⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7296,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u14 Z663 14),(R Z5169 u124 124),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5869 u124 124),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2610,Z6901,Z2610,Z2610⟩,⟨Z3586,Z7458,Z3586,Z3586⟩⟩,⟨⟨Z917,(R Z5296 u87 87),Z917,Z917⟩,⟨(R u103 Z2008 103),Z6226,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2781 117),Z7022,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3861,(R Z7674 u46 46),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4410 u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1195,(R Z5494 u91 91),Z1195,Z1195⟩,⟨Z2230,Z6592,Z2230,Z2230⟩,⟨(R u57 Z3001 57),Z7196,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z512 15),(R Z5057 u87 87),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1450,Z5812,Z1450,Z1450⟩,⟨Z2439,Z6781,Z2439,Z2439⟩,⟨Z3353,Z7340,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z716 15),Z5188,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1787 u39 39),Z6002,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2665,Z6920,Z2665,Z2665⟩,⟨Z3647,(R Z7502 u94 94),Z3647,Z3647⟩⟩,⟨⟨Z970,(R Z5312 u87 87),Z970,Z970⟩,⟨Z2050,Z6284,Z2050,Z2050⟩,⟨(R u117 Z2833 117),Z7057,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3885,(R (R Z7737 u46 46) u94 94),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4222 u87 87),(R Z7833 u46 46),(R u65 Z25 65)⟩,⟨(R u68 Z1016 68),Z5390,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6358,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u128 Z2900 128),Z7087,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4662 u124 124),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u121 Z1270 121),Z5559,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2268 u42 42),Z6682,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7242,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z5088 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u14 Z1517 14),(R Z5840 u124 124),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u128 Z2490 128),Z6826,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3465,Z7411,Z3465,Z3465⟩⟩,⟨⟨Z811,(R (R Z5220 u87 87) u91 91),Z811,Z811⟩,⟨(R u4 Z1838 4),Z6092,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2717 u124 124),(R Z6942 u46 46),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3756,Z7579,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4258,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1091,Z5413,Z1091,Z1091⟩,⟨(R u106 Z2177 106),(R Z6456 u94 94),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2933 121),(R Z7135 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4691,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1329,Z5577,Z1329,Z1329⟩,⟨(R Z2345 u101 101),Z6733,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨(R Z3234 u64 64),Z7270,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z5113,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1583 96),(R Z5857 u124 124),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6872,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3543,Z7438,Z3543,Z3543⟩⟩,⟨⟨Z890,(R Z5284 u87 87),Z890,Z890⟩,⟨(R u102 Z1964 102),Z6174,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u117 Z2745 117),Z6986,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3826,(R Z7644 u94 94),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4344 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1128 u94 94),(R (R Z5478 u91 91) u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2207,(R Z6542 u94 94),Z2207,Z2207⟩,⟨(R u57 Z2950 57),Z7182,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4714,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,Z5797,Z1394,Z1394⟩,⟨(R u15 Z2408 15),Z6755,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u128 (R u96 Z3306 96) 128),Z7300,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),Z5174,(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨(R u65 Z1700 65),Z5954,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,Z6906,Z2634,Z2634⟩,⟨Z3594,Z7471,Z3594,Z3594⟩⟩,⟨⟨Z928,(R (R Z5300 u87 87) u124 124),Z928,Z928⟩,⟨(R u103 Z2012 103),Z6250,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 (R u102 Z2785 102) 117),Z7028,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,⟨Z3873,(R Z7688 u94 94),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4598,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1208 u32 32),(R Z5498 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2235,Z6610,Z2235,Z2235⟩,⟨(R u57 Z3011 57),Z7200,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z5065 u87 87),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1472,Z5816,Z1472,Z1472⟩,⟨Z2454,Z6787,Z2454,Z2454⟩,⟨Z3373,(R Z7357 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z720 15),Z5192,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u103 Z1796 103),Z6018,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2669,Z6924,Z2669,Z2669⟩,⟨Z3691,Z7510,Z3691,Z3691⟩⟩,⟨⟨(R u4 Z980 4),(R Z5323 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2056 u38 38),Z6302,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7064 u46 46),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,⟨Z4126,(R (R Z7750 u46 46) u94 94),Z4126,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4234 u87 87),(R Z7838 u46 46),(R u65 Z29 65)⟩,⟨(R u53 Z1032 53),Z5399,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 Z2125 121),Z6374,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2904,(R Z7108 u94 94),Z2904,Z2904⟩⟩,⟨⟨Z334,Z4672,Z334,Z334⟩,⟨(R Z1282 u91 91),Z5564,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2293 u124 124),Z6702,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7248 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z5096 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1522 u32 32),(R Z5844 u124 124),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2495,Z6833,Z2495,Z2495⟩,⟨Z3491,(R Z7419 u46 46),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z845 65),(R Z5228 u87 87),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1854 68),Z6114,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2725 53),(R Z6949 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3762,(R (R Z7593 u46 46) u94 94),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4290,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1103,Z5417,Z1103,Z1103⟩,⟨(R u106 Z2181 106),Z6474,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2937 121),Z7160,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4700 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1337 u94 94),(R Z5581 u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u102 Z2376 102),Z6737,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u128 Z3243 128),Z7280,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R Z650 u78 78),Z5159,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5861 u124 124),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2582,Z6884,Z2582,Z2582⟩,⟨Z3566,(R Z7444 u94 94),Z3566,Z3566⟩⟩,⟨⟨Z899,(R Z5288 u87 87),Z899,Z899⟩,⟨(R u102 Z1968 102),(R Z6194 u94 94),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2753,(R (R Z6997 u46 46) u94 94),Z2753,Z2753⟩,⟨Z3830,(R (R Z7648 u46 46) u94 94),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4348 u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1146,(R Z5484 u91 91),Z1146,Z1146⟩,⟨Z2216,(R Z6552 u94 94),Z2216,Z2216⟩,⟨(R u121 Z2977 121),Z7186,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z436,Z4718,Z436,Z436⟩,⟨Z1410,Z5801,Z1410,Z1410⟩,⟨(R u15 Z2417 15),Z6768,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3321,Z7304,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z708 15),Z5178,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1736 u42 42),Z5970,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2645,Z6910,Z2645,Z2645⟩,⟨Z3613,Z7476,Z3613,Z3613⟩⟩,⟨⟨Z941,(R (R Z5304 u87 87) u124 124),Z941,Z941⟩,⟨(R u103 Z2023 103),Z6262,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 (R u102 Z2789 102) 117),Z7037,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩,⟨Z3877,(R Z7701 u46 46),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4605,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1223 96),(R (R Z5503 u91 91) u124 124),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2239,Z6634,Z2239,Z2239⟩,⟨(R u121 Z3036 121),(R Z7211 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z5070 u87 87) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1490,(R Z5820 u124 124),Z1490,Z1490⟩,⟨Z2472,Z6791,Z2472,Z2472⟩,⟨Z3412,Z7362,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z724 15),(R Z5202 u87 87),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u103 Z1808 103),Z6040,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2680,(R Z6928 u46 46),Z2680,Z2680⟩,⟨Z3719,(R Z7518 u46 46),Z3719,Z3719⟩⟩,⟨⟨(R u4 Z987 4),Z5332,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2062 103),Z6316,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2878,Z7069,Z2878,Z2878⟩,⟨Z4163,(R Z7756 u94 94),Z4163,Z4163⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30993 ok30993)
