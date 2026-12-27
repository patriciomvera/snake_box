import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s23168 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 9371783757939645825076) (lf 155659) (lf 155659)) (node (lf 34637770711055) (lf 7674521152677973508110) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174948553) (lf 990910679236673616) (lf 16174948553) (lf 16174948553)) (lf 1859795)) (node (node (lf 3288473613) (lf 1022431474018287628) (lf 3288473613) (lf 3288473613)) (node (lf 4228325415) (lf 6789194534027151147028) (lf 4228325415) (lf 4228325415)) (lf 9076798002144061571222) (lf 3211529)) (node (node (lf 14563877013) (lf 1130507970812559392) (lf 14563877013) (lf 14563877013)) (node (lf 12819308721) (lf 6789122479731647971354) (lf 12819308721) (lf 12819308721)) (lf 14967070935) (lf 3227993)) (node (node (lf 10847144907794660253730) (lf 1022435876628267088) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 14698520779) (lf 7010591500505180471332) (lf 14698520779) (lf 14698520779)) (lf 1859787) (lf 1474612))) (node (node (node (lf 598033) (lf 123158993305676) (lf 598033) (lf 598033)) (node (lf 8781505959233624260750) (lf 7674566188674247294990) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 14430134467) (lf 1040503)) (node (node (lf 1543675923) (lf 1022399588717477908) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124557991190806554) (lf 6789095455934860443670) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 977398781112287384) (lf 3293461)) (node (node (lf 2214813711) (lf 124809335046180) (lf 2214813711) (lf 2214813711)) (node (lf 4765294659) (lf 7969849208440028119066) (lf 4765294659) (lf 4765294659)) (lf 15101321425) (lf 3457383)) (node (node (lf 11342766245) (lf 7674485122781442850828) (lf 11342766245) (lf 11342766245)) (node (lf 121509793849541) (lf 8191210143922015158310) (lf 121509793849541) (lf 121509793849541)) (lf 16980484301) (lf 119860995244116))) (node (node (node (lf 9597722763) (lf 9371954913417183887446) (lf 9597722763) (lf 9597722763)) (node (lf 16174686377) (lf 990895281644470286) (lf 16174686377) (lf 16174686377)) (lf 134704738771141) (lf 14020088513050675347516)) (node (node (lf 1243039680132481045) (lf 1022413882503069718) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 68723570810925) (lf 6936714444521079078934) (lf 68723570810925) (lf 68723570810925)) (lf 9224371956933029609626) (lf 3211577)) (node (node (lf 6375530511) (lf 1022435874480783408) (lf 6375530511) (lf 6375530511)) (node (lf 1630279) (lf 7674638256163890004000) (lf 1630279) (lf 1630279)) (lf 1859747) (lf 3391869)) (node (node (lf 11745452171) (lf 7010483400919983849484) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898083468) (lf 8191210149419573297200) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17114718383) (lf 126458870415456))) (node (node (node (lf 112711552835723) (lf 131956831289446) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339638464533) (lf 7674521155976508391444) (lf 31339638464533) (lf 31339638464533)) (lf 103367511432038389123694614) (lf 17114718431)) (node (node (lf 1677910037) (lf 1022421579353014298) (lf 1677910037) (lf 1677910037)) (node (lf 516155) (lf 7231970436092025864214) (lf 516155) (lf 516155)) (lf 1826911) (lf 3162439)) (node (node (lf 12013854883) (lf 1022431477373730878) (lf 12013854883) (lf 12013854883)) (node (lf 5973286981) (lf 7231979448788838760480) (lf 5973286981) (lf 5973286981)) (lf 909421) (lf 117659287601196)) (node (node (lf 130304007577765) (lf 990906276626694156) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071971074081079438) (lf 8191210156016643063868) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 974931) (lf 9371783753541599313964)))) (node (node (node (node (lf 548883) (lf 116560715481146) (lf 548883) (lf 548883)) (node (lf 97318524477583) (lf 5903651735997144842254) (lf 97318524477583) (lf 97318524477583)) (lf 132505178579089) (lf 2007157)) (node (node (lf 5436219409) (lf 1022399588314824718) (lf 5436219409) (lf 5436219409)) (node (lf 4228276247) (lf 990888684977258516) (lf 4228276247) (lf 4228276247)) (lf 1777753) (lf 3326217)) (node (node (lf 7969822190145161576596) (lf 1022435873407041568) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564833) (lf 990879889286758426) (lf 1564833) (lf 1564833)) (lf 1144037465621479638) (lf 3391835)) (node (node (lf 126455515512999) (lf 1022439175163199568) (lf 126455515512999) (lf 126455515512999)) (node (lf 1663115) (lf 7674692301558441803812) (lf 1663115) (lf 1663115)) (lf 1663147) (lf 116560715481146))) (node (node (node (lf 1188989886728962064) (lf 138552156323916) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 11215841098488869093392) (lf 7010501416418004992014) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 8043744303020015894674) (lf 16577781975)) (node (node (lf 12013707411) (lf 1022413882368851988) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276715) (lf 990876590483390486) (lf 105015911276715) (lf 105015911276715)) (lf 12765696389844703002698) (lf 3244321)) (node (node (lf 4228128791) (lf 1022424878693253158) (lf 4228128791) (lf 4228128791)) (node (lf 14161600707) (lf 990910675612794906) (lf 14161600707) (lf 14161600707)) (lf 15101305049) (lf 3375473)) (node (node (lf 12416524453) (lf 5682272791614206427148) (lf 12416524453) (lf 12416524453)) (node (lf 114912724033677) (lf 7674674293757002055728) (lf 114912724033677) (lf 114912724033677)) (lf 8523751535) (lf 139652204838996))) (node (node (node (lf 10403045515) (lf 139652339056726) (lf 10403045515) (lf 10403045515)) (node (lf 434227) (lf 7969849201842958352398) (lf 434227) (lf 434227)) (lf 9003002018649834406084) (lf 16980484317)) (node (node (lf 98966248267922) (lf 1022431474689376278) (lf 98966248267922) (lf 98966248267922)) (node (lf 12685107373) (lf 6936768487716607623190) (lf 12685107373) (lf 12685107373)) (lf 123709890977997) (lf 3359035)) (node (node (lf 1318945) (lf 1022424879901212728) (lf 1318945) (lf 1318945)) (node (lf 1468229559387750471) (lf 6936804522011184791584) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 6912794663) (lf 3506557)) (node (node (lf 1417261) (lf 990879888347234316) (lf 1417261) (lf 1417261)) (node (lf 14966988999) (lf 990906279042613296) (lf 14966988999) (lf 14966988999)) (lf 7583965233) (lf 1884262))) (node (node (node (lf 112161729912970) (lf 1022398488668962828) (lf 112161729912970) (lf 112161729912970)) (node (lf 103915996995749) (lf 6051252713483388846100) (lf 103915996995749) (lf 103915996995749)) (lf 135804250415303) (lf 2089213)) (node (node (lf 2214797333) (lf 1022431474957811738) (lf 2214797333) (lf 2214797333)) (node (lf 8523341883) (lf 8191201127926667378710) (lf 8523341883) (lf 8523341883)) (lf 69825498701911) (lf 3342663)) (node (node (lf 10773132750418941878306) (lf 1022431477776384068) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 729161) (lf 8191210140623480274976) (lf 729161) (lf 729161)) (lf 909355) (lf 1409068)) (node (node (lf 130303739076749) (lf 5682263785514463297550) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 990910677894496316) (lf 1712209) (lf 1712209)) (lf 2023669) (lf 98967723868206)))) (node (node (node (node (lf 1335435) (lf 9371954898024021098554) (lf 1335435) (lf 1335435)) (node (lf 105015105904783) (lf 7969687072256372719630) (lf 105015105904783) (lf 105015105904783)) (lf 5839167571) (lf 958549)) (node (node (lf 11879456911) (lf 1022413881966198798) (lf 11879456911) (lf 11879456911)) (node (lf 12416622745) (lf 7010609506107596963860) (lf 12416622745) (lf 12416622745)) (lf 12691792317210438467608) (lf 3293453)) (node (node (lf 120409073868939) (lf 1022408385884373028) (lf 120409073868939) (lf 120409073868939)) (node (lf 12685025441) (lf 6936768489915630878746) (lf 12685025441) (lf 12685025441)) (lf 53332689952801) (lf 3539291)) (node (node (lf 3288670247) (lf 1130525566756962392) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 7674728330355460833316) (lf 44535388872717) (lf 44535388872717)) (lf 8389533805) (lf 1523770))) (node (node (node (lf 1384601) (lf 123159530176596) (lf 1384601) (lf 1384601)) (node (lf 11879702701) (lf 7010555459613533536270) (lf 11879702701) (lf 11879702701)) (lf 12544308436063486623812) (lf 1007707)) (node (node (lf 14161207443) (lf 1022425976996937748) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150620029082) (lf 6936696430122569564182) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 122610379350227) (lf 3326245)) (node (node (lf 6375858209) (lf 1022418282294476848) (lf 6375858209) (lf 6375858209)) (node (lf 11953868503918762827842) (lf 6936714450018637217824) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 15101304993) (lf 3391859)) (node (node (lf 3959791659) (lf 7674521151578461880332) (lf 3959791659) (lf 3959791659)) (node (lf 130306960629957) (lf 7305757426680649449520) (lf 130306960629957) (lf 130306960629957)) (lf 8523735087) (lf 131955757547606))) (node (node (node (lf 13624369291) (lf 131956025983066) (lf 13624369291) (lf 13624369291)) (node (lf 12148170915) (lf 7969930266636251168782) (lf 12148170915) (lf 12148170915)) (lf 9003002017000365523092) (lf 14093884496544902529118)) (node (node (lf 1237015) (lf 1022439171270885398) (lf 1237015) (lf 1237015)) (node (lf 139100906021037) (lf 990888685111476246) (lf 139100906021037) (lf 139100906021037)) (lf 123709890928845) (lf 3522875)) (node (node (lf 15100813457) (lf 124809335210040) (lf 15100813457) (lf 15100813457)) (node (lf 15503909063) (lf 7969822190140798730272) (lf 15503909063) (lf 15503909063)) (lf 1071983720075411622) (lf 3408255)) (node (node (lf 33538393350157) (lf 6936768482219049484300) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966988943) (lf 7674692312553558081592) (lf 14966988943) (lf 14966988943)) (lf 16175177937) (lf 138554572243056))) (node (node (node (lf 11745222795) (lf 1022407284762116108) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025301) (lf 7674566191972782178324) (lf 134702591025301) (lf 134702591025301)) (lf 122609976631447) (lf 2072801)) (node (node (lf 5972959257) (lf 1022439171539320858) (lf 5972959257) (lf 5972959257)) (node (lf 8523341871) (lf 8191210135125922136086) (lf 8523341871) (lf 8523341871)) (lf 6376087639) (lf 3244369)) (node (node (lf 99517413531813) (lf 1022439174357893188) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399365) (lf 7674737335355692335136) (lf 14027399365) (lf 14027399365)) (lf 1941731) (lf 131953073193006)) (node (node (lf 8707655931444491223180) (lf 8191020979543525720078) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716465226405969936) (lf 990906279982137406) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 2007219) (lf 117659421818926)))) (node (node (node (node (lf 1597603) (lf 116561923440716) (lf 1597603) (lf 1597603)) (node (lf 8781505959783715651750) (lf 6789122473134578204686) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14698586323) (lf 16443416757)) (node (node (lf 14026940557) (lf 1022431474152505358) (lf 14026940557) (lf 14026940557)) (node (lf 94905178124558541550665770) (lf 8191210134026410508308) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 119311441764505) (lf 3178773)) (node (node (lf 119859250946186) (lf 1022424878559035428) (lf 119859250946186) (lf 119859250946186)) (node (lf 1515697) (lf 8191183115727181119514) (lf 1515697) (lf 1515697)) (lf 15101321437) (lf 3490145)) (node (node (lf 335909) (lf 5682236762817187397644) (lf 335909) (lf 335909)) (node (lf 12249124496039062568972) (lf 6936768496512700645414) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 8389501005) (lf 123158993305676))) (node (node (node (lf 1138699) (lf 8265123247394833252438) (lf 1138699) (lf 1138699)) (node (lf 132503030833321) (lf 7010591488410552565774) (lf 132503030833321) (lf 132503030833321)) (lf 121510330785941) (lf 2056411)) (node (node (lf 1220629) (lf 124809334915092) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 7969714098252183502870) (lf 1548349) (lf 1548349)) (lf 122610245066907) (lf 3457327)) (node (node (lf 4228079631) (lf 1022421580829409328) (lf 4228079631) (lf 4228079631)) (node (lf 112163609419970) (lf 6494001599448057430048) (lf 112163609419970) (lf 112163609419970)) (lf 15101206689) (lf 3449251)) (node (node (lf 12550774955) (lf 8191048000041778364428) (lf 12550774955) (lf 12550774955)) (node (lf 8117504253868195217548) (lf 8191201142220318539824) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114718439) (lf 131956025983066))) (node (node (node (lf 1207006482650996746) (lf 126458870415456) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 837768498751226002) (lf 5682272796012252938260) (lf 837768498751226002) (lf 837768498751226002)) (lf 52232775720983) (lf 115457101795695841518534718)) (node (node (lf 117657945956498) (lf 1022407285701640218) (lf 117657945956498) (lf 117657945956498)) (node (lf 139100905971885) (lf 7674674279463350894614) (lf 139100905971885) (lf 139100905971885)) (lf 1135030266232520916) (lf 3547567)) (node (node (lf 3422871587) (lf 1022435875286089788) (lf 3422871587) (lf 3422871587)) (node (lf 5436416071) (lf 7674692299359418548256) (lf 5436416071) (lf 5436416071)) (lf 843817) (lf 98967589650476)) (node (node (lf 95119232770189) (lf 8191183108030599725068) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966907023) (lf 999920075904106552) (lf 14966907023) (lf 14966907023)) (lf 1085498367919390896) (lf 139654889193596))) (node (node (node (lf 2214731791) (lf 1022420478901846028) (lf 2214731791) (lf 2214731791)) (node (lf 9002857885867424759956) (lf 7010501419716539875348) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 135804653068439) (lf 3416479)) (node (node (lf 12416393367) (lf 1022413883174158368) (lf 12416393367) (lf 12416393367)) (node (lf 140200551866543) (lf 990910675344359446) (lf 140200551866543) (lf 140200551866543)) (lf 15101321435) (lf 3424599)) (node (node (lf 98967590576290) (lf 1022435875957178438) (lf 98967590576290) (lf 98967590576290)) (node (lf 1663051) (lf 999920074293493792) (lf 1663051) (lf 1663051)) (lf 1958115) (lf 116560312827956)) (node (node (lf 1433647) (lf 6789077437138304417806) (lf 1433647) (lf 1433647)) (node (lf 15101206733) (lf 999920076306759742) (lf 15101206733) (lf 15101206733)) (lf 2023603) (lf 126455514972206))))) (node (node (node (node (node (lf 286731) (lf 116560312827956) (lf 286731) (lf 286731)) (node (lf 91277957943850287122169894) (lf 7969669057857863204878) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16175079633) (lf 999920077514719312) (lf 16175079633) (lf 16175079633)) (lf 1859763)) (node (node (lf 5435957261) (lf 1022435872064864268) (lf 5435957261) (lf 5435957261)) (node (lf 4228325399) (lf 6936768486617095995412) (lf 4228325399) (lf 4228325399)) (lf 9076770979996205891734) (lf 3227913)) (node (node (lf 12416458905) (lf 1022424878290599968) (lf 12416458905) (lf 12416458905)) (node (lf 12819308705) (lf 6936696432321592819738) (lf 12819308705) (lf 12819308705)) (lf 140202699612375) (lf 3277145)) (node (node (lf 95668787273890) (lf 1130522267685158992) (lf 95668787273890) (lf 95668787273890)) (node (lf 13758980235) (lf 7674674287159932289060) (lf 13758980235) (lf 13758980235)) (lf 1859755) (lf 138550545711156))) (node (node (node (lf 335897) (lf 8855473095452583051340) (lf 335897) (lf 335897)) (node (lf 1450033) (lf 7969714093854136991758) (lf 1450033) (lf 1450033)) (lf 14430134419) (lf 974935)) (node (node (lf 1812111379) (lf 1022405086275698708) (lf 1812111379) (lf 1812111379)) (node (lf 105016045559963) (lf 6936669408524805292054) (lf 105016045559963) (lf 105016045559963)) (lf 1008925627905540248) (lf 3326229)) (node (node (lf 4228128795) (lf 1022439172210409508) (lf 4228128795) (lf 4228128795)) (node (lf 13356277955) (lf 990896381961420826) (lf 13356277955) (lf 13356277955)) (lf 123710025113761) (lf 3309929)) (node (node (lf 11879653543) (lf 8190993956846249820172) (lf 11879653543) (lf 11879653543)) (node (lf 121509793849485) (lf 999920074696146982) (lf 121509793849485) (lf 121509793849485)) (lf 16980484269) (lf 126458065109076))) (node (node (node (lf 10403029131) (lf 126458199326806) (lf 10403029131) (lf 10403029131)) (node (lf 16174686353) (lf 8191201123528620867598) (lf 16174686353) (lf 16174686353)) (lf 119311307415701) (lf 1711436586065690684)) (node (node (lf 99516071190675) (lf 1022418280549646358) (lf 99516071190675) (lf 99516071190675)) (node (lf 1423171021246464044) (lf 7010501420816051503126) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 9224362949183415074970) (lf 3227961)) (node (node (lf 6375858199) (lf 124809335144496) (lf 6375858199) (lf 6375858199)) (node (lf 1468220762355195970) (lf 7969786161343779700768) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 565285) (lf 3416479)) (node (node (lf 12550758563) (lf 7231844329804901122060) (lf 12550758563) (lf 12550758563)) (node (lf 14027415751) (lf 7674728336952530599984) (lf 14027415751) (lf 14027415751)) (lf 1958063) (lf 1835104))) (node (node (node (lf 94567664820362) (lf 138553901154406) (lf 94567664820362) (lf 94567664820362)) (node (lf 64325255864341) (lf 8191029990041315360788) (lf 64325255864341) (lf 64325255864341)) (lf 119311441748167) (lf 17114718399)) (node (node (lf 2214797335) (lf 1130507970409906202) (lf 2214797335) (lf 2214797335)) (node (lf 8523341883) (lf 7305757412386998288406) (lf 8523341883) (lf 8523341883)) (lf 53332690034775) (lf 3211591)) (node (node (lf 8338730055520019054755) (lf 1022439173955239998) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 598085) (lf 7674701306558673305632) (lf 598085) (lf 598085)) (lf 893003) (lf 119858310889516)) (node (node (lf 103915728511117) (lf 990910674673270796) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071978771065159822) (lf 7969930291925018607676) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 974899) (lf 126455380754476)))) (node (node (node (node (lf 548899) (lf 117660227125306) (lf 548899) (lf 548899)) (node (lf 105015240155279) (lf 6125012664882062114830) (lf 105015240155279) (lf 105015240155279)) (lf 132506252353737) (lf 1024117)) (node (node (lf 82209907429036952849072140) (lf 1022401787338113038) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228177943) (lf 7010591491709087449108) (lf 4228177943) (lf 4228177943)) (lf 53332287348821) (lf 3195149)) (node (node (lf 1269787) (lf 124809335013408) (lf 1269787) (lf 1269787)) (node (lf 12685090993) (lf 8191075029336124031002) (lf 12685090993) (lf 12685090993)) (lf 1843297) (lf 3440987)) (node (node (lf 126455515504802) (lf 1130525566220091472) (lf 126455515504802) (lf 126455515504802)) (node (lf 14698504387) (lf 990895283120865316) (lf 14698504387) (lf 14698504387)) (lf 9224444023323630321834) (lf 123157785346106))) (node (node (node (lf 1253521) (lf 117661971955796) (lf 1253521) (lf 1253521)) (node (lf 91882494582086001678942224) (lf 8191093037137563779086) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1744981) (lf 139654554501334)) (node (node (lf 14161191059) (lf 1022418280415428628) (lf 14161191059) (lf 14161191059)) (node (lf 105015911276699) (lf 8191048005539336503318) (lf 105015911276699) (lf 105015911276699)) (lf 12765696389844703002650) (lf 3195173)) (node (node (lf 6375612439) (lf 1022431475763118118) (lf 6375612439) (lf 6375612439)) (node (lf 8338874188302428700867) (lf 999920073890840602) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 123709890961569) (lf 3457393)) (node (node (lf 12416589993) (lf 5903633720499123699724) (lf 12416589993) (lf 12416589993)) (node (lf 130306960662733) (lf 990893084902883376) (lf 130306960662733) (lf 130306960662733)) (lf 7584210991) (lf 119861129461846))) (node (node (node (lf 11476787339) (lf 123159932829786) (lf 11476787339) (lf 11476787339)) (node (lf 3959857203) (lf 990896381156114446) (lf 3959857203) (lf 3959857203)) (lf 8117540287063797563540) (lf 16980353213)) (node (node (lf 116558434312338) (lf 1130517865746268182) (lf 116558434312338) (lf 116558434312338)) (node (lf 16980091067) (lf 7010555464011580047382) (lf 16980091067) (lf 16980091067)) (lf 121510733455565) (lf 3391803)) (node (node (lf 6509830169) (lf 1022425979412856888) (lf 6509830169) (lf 6509830169)) (node (lf 14430052551) (lf 7010591498306157215776) (lf 14430052551) (lf 14430052551)) (lf 13208400242012120989734) (lf 3539325)) (node (node (lf 24741897609229) (lf 8191075021639542636556) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730823) (lf 990910677089189936) (lf 16040730823) (lf 16040730823)) (lf 13577312605488510795824) (lf 138553901154406))) (node (node (node (lf 112161729937549) (lf 1022399588180606988) (lf 112161729937549) (lf 112161729937549)) (node (lf 103916265447589) (lf 6493974571253223391252) (lf 103916265447589) (lf 103916265447589)) (lf 119311441649815) (lf 2089201)) (node (node (lf 3825410069) (lf 1130517866014703642) (lf 3825410069) (lf 3825410069)) (node (lf 516143) (lf 7231979443291280621590) (lf 516143) (lf 516143)) (lf 6510338135) (lf 3457357)) (node (node (lf 95119098552483) (lf 1130517868833275972) (lf 95119098552483) (lf 95119098552483)) (node (lf 13490512069) (lf 7305793446681575456800) (lf 13490512069) (lf 13490512069)) (lf 614443) (lf 138550008840236)) (node (node (lf 130304812884109) (lf 5903624714399380570126) (lf 130304812884109) (lf 130304812884109)) (node (lf 62128917192781) (lf 8191327249606954909756) (lf 62128917192781) (lf 62128917192781)) (lf 2056437) (lf 8264979110216524578862)))) (node (node (node (node (lf 1597579) (lf 131953878499386) (lf 1597579) (lf 1597579)) (node (lf 105015105872015) (lf 990876589946519566) (lf 105015105872015) (lf 105015105872015)) (lf 6107603027) (lf 958517)) (node (node (lf 14026940559) (lf 1022421578547707918) (lf 14026940559) (lf 14026940559)) (node (lf 101716906541208) (lf 7674692292762348781588) (lf 101716906541208) (lf 101716906541208)) (lf 12691792317210304249880) (lf 3162383)) (node (node (lf 102264984453258) (lf 1022413883442593828) (lf 102264984453258) (lf 102264984453258)) (node (lf 1548465) (lf 7010555466210603302938) (lf 1548465) (lf 1548465)) (lf 53332287299617) (lf 3318163)) (node (node (lf 335911) (lf 124809469722718) (lf 335911) (lf 335911)) (node (lf 12249124497688531386436) (lf 990906278237306916) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7584194637) (lf 138550948364346))) (node (node (node (lf 1646745) (lf 131955623329876) (lf 1646745) (lf 1646745)) (node (lf 132503030849709) (lf 7674638246268285353998) (lf 132503030849709) (lf 132503030849709)) (lf 12544308434414017740820) (lf 1007675)) (node (node (lf 12013756563) (lf 1022431474555158548) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150619963546) (lf 7010483406417541988374) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 122610379350171) (lf 3162407)) (node (node (lf 1812127759) (lf 1022420481317765168) (lf 1812127759) (lf 1812127759)) (node (lf 117111747289283) (lf 7010501426313609642016) (lf 117111747289283) (lf 117111747289283)) (lf 15101272273) (lf 3424627)) (node (node (lf 3959808043) (lf 8191029985643268849676) (lf 3959808043) (lf 3959808043)) (node (lf 121509793800333) (lf 7674692308155511570480) (lf 121509793800333) (lf 121509793800333)) (lf 16175194343) (lf 1753174))) (node (node (node (lf 7453250302387237781643) (lf 138553095848026) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 8191291195521168441358) (lf 12148170899) (lf 12148170899)) (lf 9003002018649834291348) (lf 14093884496544902529086)) (node (node (lf 712727) (lf 1130525562327777302) (lf 712727) (lf 712727)) (node (lf 12685058221) (lf 8191147084731138834454) (lf 12685058221) (lf 12685058221)) (lf 139103322218709) (lf 3195197)) (node (node (lf 123156108083344) (lf 1022421581634715708) (lf 123156108083344) (lf 123156108083344)) (node (lf 1035945575462789314) (lf 990893083829141536) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 9076870067985174806694) (lf 3441023)) (node (node (lf 33538124849165) (lf 7674638245168773726220) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040730767) (lf 990895284463042616) (lf 16040730767) (lf 16040730767)) (lf 16175177905) (lf 139654083887216))) (node (node (node (lf 95667176464522) (lf 1022408384273760268) (lf 95667176464522) (lf 95667176464522)) (node (lf 103915996881045) (lf 990879888884105236) (lf 103915996881045) (lf 103915996881045)) (lf 118211661586583) (lf 1974497)) (node (node (lf 5973155865) (lf 1130525562596212762) (lf 5973155865) (lf 5973155865)) (node (lf 12819325103) (lf 8191237156723686408214) (lf 12819325103) (lf 12819325103)) (lf 8523604059) (lf 3342673)) (node (node (lf 810742502202319010) (lf 1130525565414785092) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14564270277) (lf 990906277968871456) (lf 14564270277) (lf 14564270277)) (lf 2056429) (lf 1425454)) (node (node (lf 8707709976289488486540) (lf 5682272792713718054926) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396716473473078722576) (lf 8191291221909447508030) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 2056439) (lf 119858445107246)))) (node (node (node (node (lf 106663500726410) (lf 8486466156383682871372) (lf 106663500726410) (lf 106663500726410)) (node (lf 8781442908838841073806) (lf 6936696425724523053070) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 14295916739) (lf 2023543)) (node (node (lf 14027071633) (lf 1022435872199081998) (lf 14027071633) (lf 14027071633)) (node (lf 94905178124558541550665754) (lf 999920073488187412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1008925627905638600) (lf 3195157)) (node (node (lf 981886983751221386) (lf 1022425978070679588) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1515681) (lf 7010609509406131847194) (lf 1515681) (lf 1515681)) (lf 123710025212065) (lf 3514795)) (node (node (lf 3825606697) (lf 5903597691702104670220) (lf 3825606697) (lf 3825606697)) (node (lf 12249124497688531337228) (lf 8191147093527231856678) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 8389500973) (lf 1671244))) (node (node (node (lf 1006739467) (lf 119861129461846) (lf 1006739467) (lf 1006739467)) (node (lf 11879686289) (lf 990893082621181966) (lf 11879686289) (lf 11879686289)) (lf 121510599237829) (lf 2056379)) (node (node (lf 1243022086067363858) (lf 1130525562193559572) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 33539064504365) (lf 990879889018322966) (lf 33539064504365) (lf 33539064504365)) (lf 122610245001371) (lf 3211569)) (node (node (lf 6375563279) (lf 1022424879364341808) (lf 6375563279) (lf 6375563279)) (node (lf 116561655931074) (lf 6789194540624220913696) (lf 116561655931074) (lf 116561655931074)) (lf 8302034753247350751392) (lf 3187075)) (node (node (lf 11611234443) (lf 6125039685380314759180) (lf 11611234443) (lf 11611234443)) (node (lf 8707800064226900869260) (lf 7674701315354766327856) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1958119) (lf 1785946))) (node (node (node (lf 1207006484530044938) (lf 131956428636256) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 1482805) (lf 5903633724897170210836) (lf 1482805) (lf 1482805)) (lf 48934106488855) (lf 17114783983)) (node (node (lf 14362542231) (lf 1022408385213284378) (lf 14362542231) (lf 14362542231)) (node (lf 1135011022429913260) (lf 7969822184643240591382) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1135030266232520908) (lf 3178821)) (node (node (lf 11208532131) (lf 124809335242812) (lf 11208532131) (lf 11208532131)) (node (lf 5973286983) (lf 7969840204539308245024) (lf 5973286983) (lf 5973286983)) (lf 925769) (lf 102266124582956)) (node (node (lf 103915460059277) (lf 7010609501709550452748) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040845455) (lf 7231979464182001549372) (lf 16040845455) (lf 16040845455)) (lf 974965) (lf 98967589650476))) (node (node (node (lf 3288473615) (lf 1022421578413490188) (lf 3288473615) (lf 3288473615)) (node (lf 9002839869819446395028) (lf 7674584206371291693076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 135804116066455) (lf 3514795)) (node (node (lf 14563877015) (lf 1130500274231050272) (lf 14563877015) (lf 14563877015)) (node (lf 139650796044462) (lf 8191327228716233981974) (lf 139650796044462) (lf 139650796044462)) (lf 140202833862875) (lf 3490135)) (node (node (lf 98967590600869) (lf 124809335324742) (lf 98967590600869) (lf 98967590600869)) (node (lf 6107537483) (lf 6789194542823244169252) (lf 6107537483) (lf 6107537483)) (lf 2056431) (lf 123157382692916)) (node (node (lf 34637904994343) (lf 6936651389728249266190) (lf 34637904994343) (lf 34637904994343)) (node (lf 16174948557) (lf 7969930296323065118788) (lf 16174948557) (lf 16174948557)) (lf 2056419) (lf 131953073193006))))) (node (node (node (node (node (lf 548875) (lf 117659824472116) (lf 548875) (lf 548875)) (node (lf 91277957943849737030778894) (lf 990874390923231246) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16174948497) (lf 999920078051590232) (lf 16174948497) (lf 16174948497)) (lf 1728691)) (node (node (lf 3288604689) (lf 124809334849548) (lf 3288604689) (lf 3288604689)) (node (lf 3825524759) (lf 7231916391796985692180) (lf 3825524759) (lf 3825524759)) (lf 9076798002144061472918) (lf 3260681)) (node (node (lf 14563942553) (lf 1022425977802244128) (lf 14563942553) (lf 14563942553)) (node (lf 1564857) (lf 7010483408616565243930) (lf 1564857) (lf 1564857)) (lf 17114587355) (lf 3342681)) (node (node (lf 1035923583082487970) (lf 124809335406672) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1663171) (lf 990893084097576996) (lf 1663171) (lf 1663171)) (lf 2056395) (lf 139650057355316))) (node (node (node (lf 598041) (lf 126457528238156) (lf 598041) (lf 598041)) (node (lf 62125695688749) (lf 990879888481452046) (lf 62125695688749) (lf 62125695688749)) (lf 14698569923) (lf 17114783975)) (node (node (lf 10134659219) (lf 1022407285298987028) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648923) (lf 7010456384819777716246) (lf 103916399648923) (lf 103916399648923)) (lf 1008925627771322520) (lf 3490079)) (node (node (lf 6375612443) (lf 1022413883576811558) (lf 6375612443) (lf 6375612443)) (node (lf 13624713411) (lf 8191210137324945391642) (lf 13624713411) (lf 13624713411)) (lf 15101321377) (lf 3457387)) (node (node (lf 12416524455) (lf 6493920523659648335884) (lf 12416524455) (lf 12416524455)) (node (lf 121510062301381) (lf 6936804530807277813808) (lf 121510062301381) (lf 121510062301381)) (lf 15906480301) (lf 131955623329876))) (node (node (node (lf 11476770955) (lf 131955757547606) (lf 11476770955) (lf 11476770955)) (node (lf 8855234388183685070992) (lf 7231979438893234110478) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 121510330671253) (lf 14020088513050675347516)) (node (node (lf 117110136283283) (lf 1022424877619511318) (lf 117110136283283) (lf 117110136283283)) (node (lf 1423205656064114740) (lf 7674584207470803320854) (lf 1423205656064114740) (lf 1423205656064114740)) (lf 9224371956382669815962) (lf 3277113)) (node (node (lf 6375858191) (lf 1022439173015715888) (lf 6375858191) (lf 6375858191)) (node (lf 1468229558448218178) (lf 990888685782564896) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 1603345246266621988) (lf 3441021)) (node (node (lf 12550758539) (lf 7305631306099873546252) (lf 12550758539) (lf 12550758539)) (node (lf 14966989003) (lf 7674737344151785357360) (lf 14966989003) (lf 14966989003)) (lf 1974385) (lf 138553498501216))) (node (node (node (lf 112159850864778) (lf 138554572243056) (lf 112159850864778) (lf 112159850864778)) (node (lf 33538661720085) (lf 5903651739295679725588) (lf 33538661720085) (lf 33538661720085)) (lf 122610110881991) (lf 17114587327)) (node (node (lf 3825410071) (lf 1022424877887946778) (lf 3825410071) (lf 3825410071)) (node (lf 4228341807) (lf 7674692293861860409366) (lf 4228341807) (lf 4228341807)) (lf 69825498701915) (lf 3227975)) (node (node (lf 1351717) (lf 1130525565012131902) (lf 1351717) (lf 1351717)) (node (lf 5973352521) (lf 7969849211738563002400) (lf 5973352521) (lf 5973352521)) (lf 892971) (lf 123156845821996)) (node (node (lf 130304007577741) (lf 999920072951316492) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978771065127054) (lf 990906279847919676) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 679987) (lf 138550008840236)))) (node (node (node (node (lf 1161964990027153418) (lf 119859250413626) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 131404458762415) (lf 6493947546356924235790) (lf 131404458762415) (lf 131404458762415)) (lf 132506252353681) (lf 8389566549)) (node (node (lf 9731956877) (lf 1022405085873045518) (lf 9731956877) (lf 9731956877)) (node (lf 1405154423310975000) (lf 7674674278363839266836) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 103971162662587912732344344) (lf 3244301)) (node (node (lf 6107389979) (lf 1022439171941974048) (lf 6107389979) (lf 6107389979)) (node (lf 12685090977) (lf 6494001596149522546714) (lf 12685090977) (lf 12685090977)) (lf 53332690018385) (lf 3473755)) (node (node (lf 1384489) (lf 124809335472216) (lf 1384489) (lf 1384489)) (node (lf 14698504331) (lf 8191201135623248773156) (lf 14698504331) (lf 14698504331)) (lf 1941613) (lf 126456320278586))) (node (node (node (lf 1384593) (lf 9371909876321398472788) (lf 1384593) (lf 1384593)) (node (lf 11216124826914795094032) (lf 8191102044336818536462) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 46734814781461) (lf 1024123)) (node (node (lf 10403111059) (lf 1022420479438716948) (lf 10403111059) (lf 10403111059)) (node (lf 105015911211163) (lf 6493974572352735019030) (lf 105015911211163) (lf 105015911211163)) (lf 12765696389844702937114) (lf 3260709)) (node (node (lf 4228128783) (lf 1022435873809694758) (lf 4228128783) (lf 4228128783)) (node (lf 1613893) (lf 6493992592248802672672) (lf 1613893) (lf 1613893)) (lf 15101305041) (lf 3482023)) (node (node (lf 828759099802173604) (lf 6493929530858903093260) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 121510062301325) (lf 7010609521500759752752) (lf 121510062301325) (lf 121510062301325)) (lf 8523735143) (lf 123159664394326))) (node (node (node (lf 13624270987) (lf 9371954915616207143002) (lf 13624270987) (lf 13624270987)) (node (lf 483379) (lf 8191210130727875624974) (lf 483379) (lf 483379)) (lf 9003002018649834406036) (lf 9335178535360133824700)) (node (node (lf 116560313360530) (lf 1022435872735952918) (lf 116560313360530) (lf 116560313360530)) (node (lf 103916399665325) (lf 7231916392896497319958) (lf 103916399665325) (lf 103916399665325)) (lf 139103053766869) (lf 3473723)) (node (node (lf 6509830161) (lf 1022431476971077688) (lf 6509830161) (lf 6509830161)) (node (lf 14430036163) (lf 7231952427191074488352) (lf 14430036163) (lf 14430036163)) (lf 1108016365720846534) (lf 3359103)) (node (node (lf 33538393350181) (lf 7674584201973245181964) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027382927) (lf 999920075367235632) (lf 14027382927) (lf 14027382927)) (lf 16175194321) (lf 139653412798566))) (node (node (node (lf 1171471) (lf 1022401787203895308) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 6789122476433113088020) (lf 101716973625493) (lf 101716973625493)) (lf 135804250415255) (lf 2089185)) (node (node (lf 5972893717) (lf 1022435873004388378) (lf 5972893717) (lf 5972893717)) (node (lf 8523341871) (lf 7674701301061115166742) (lf 8523341871) (lf 8523341871)) (lf 8523620447) (lf 3490125)) (node (node (lf 99517145063587) (lf 1022435875822960708) (lf 99517145063587) (lf 99517145063587)) (node (lf 14027399367) (lf 7674728328156437577760) (lf 14027399367) (lf 14027399367)) (lf 13355992209000642461738) (lf 139649520484396)) (node (node (lf 6936768500368374268044) (lf 7010429358823966933006) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192721) (lf 999920076172542012) (lf 62128917192721) (lf 62128917192721)) (lf 2007267) (lf 102266258800686)))) (node (node (node (node (lf 1335443) (lf 138550948364346) (lf 1335443) (lf 1335443)) (node (lf 131404458745999) (lf 8191048001141289992206) (lf 131404458745999) (lf 131404458745999)) (lf 6107619411) (lf 16980549845)) (node (node (lf 10805715085) (lf 1022424877082640398) (lf 10805715085) (lf 10805715085)) (node (lf 1531963) (lf 990895282047123476) (lf 1531963) (lf 1531963)) (lf 123709622509781) (lf 3244303)) (node (node (lf 119857170497674) (lf 1022418281489170468) (lf 119857170497674) (lf 119857170497674)) (node (lf 1548449) (lf 8191147086930162090010) (lf 1548449) (lf 1548449)) (lf 1585320401457315920) (lf 3375457)) (node (node (lf 3288670245) (lf 138003609256030) (lf 3288670245) (lf 3288670245)) (node (lf 12248998395249496195084) (lf 999920074561929252) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 1024109) (lf 139650460008506))) (node (node (node (lf 1646761) (lf 138552693194836) (lf 1646761) (lf 1646761)) (node (lf 16174686383) (lf 990888684574605326) (lf 16174686383) (lf 16174686383)) (lf 121510599237843) (lf 2072827)) (node (node (lf 14161240211) (lf 1130517865612050452) (lf 14161240211) (lf 14161240211)) (node (lf 9224218816401005428890) (lf 7231844335302459260950) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 121510733439131) (lf 3309863)) (node (node (lf 4228079639) (lf 846773495223779376) (lf 4228079639) (lf 4228079639)) (node (lf 117111747322053) (lf 7674584212968361459744) (lf 117111747322053) (lf 117111747322053)) (lf 123709622460577) (lf 3506547)) (node (node (lf 11745468587) (lf 5903651734897633214476) (lf 11745468587) (lf 11745468587)) (node (lf 130306960629901) (lf 7969840213335401267248) (lf 130306960629901) (lf 130306960629901)) (lf 1974511) (lf 139652339056726))) (node (node (node (lf 1155085) (lf 139652607492186) (lf 1155085) (lf 1155085)) (node (lf 12550824099) (lf 8191327224318187470862) (lf 12550824099) (lf 12550824099)) (lf 1761367) (lf 14093884496544902398014)) (node (node (lf 118207768879251) (lf 1022405086678351898) (lf 118207768879251) (lf 118207768879251)) (node (lf 16980091061) (lf 6936804516513626652694) (lf 16980091061) (lf 16980091061)) (lf 139103322218701) (lf 3244349)) (node (node (lf 2617548835) (lf 1022424880169648188) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 8191183119025716002848) (lf 1646665) (lf 1646665)) (lf 925799) (lf 3473791)) (node (node (lf 97318390292645) (lf 8191147079233580695564) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966939847) (lf 8191210153817619808312) (lf 14966939847) (lf 14966939847)) (lf 132507057660081) (lf 2064508))) (node (node (node (lf 1187857) (lf 1022413881831981068) (lf 1187857) (lf 1187857)) (node (lf 6936804533563976614036) (lf 8191075026037589147668) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 135804653068487) (lf 139654890127584)) (node (node (lf 10268893333) (lf 1022407286104293408) (lf 10268893333) (lf 10268893333)) (node (lf 17114325179) (lf 990906277297782806) (lf 17114325179) (lf 17114325179)) (lf 8523604055) (lf 3424597)) (node (node (lf 94569275629730) (lf 1022431477910601798) (lf 94569275629730) (lf 94569275629730)) (node (lf 14564335817) (lf 990910676015448096) (lf 14564335817) (lf 14564335817)) (lf 1941707) (lf 139649654702126)) (node (node (lf 8707709974640019669132) (lf 5903633721598635327502) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553901350691461164236816) (lf 990910678028714046) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2023651) (lf 123156980039726)))) (node (node (node (node (lf 204817) (lf 117661435084876) (lf 204817) (lf 204817)) (node (lf 8781505959783715651726) (lf 7010483402019495477262) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 14295916691) (lf 8523800679)) (node (node (lf 14027202705) (lf 124809334865934) (lf 14027202705) (lf 14027202705)) (node (lf 94905178124558541550600218) (lf 5903651740395191353366) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 8265118743802991411352) (lf 3227925)) (node (node (lf 981886983751221386) (lf 1022431475628900388) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1450145) (lf 8191201130125690634266) (lf 1450145) (lf 1450145)) (lf 15101321433) (lf 3424613)) (node (node (lf 401449) (lf 6493893502061884063756) (lf 401449) (lf 401449)) (node (lf 121510062301387) (lf 990893084231794726) (lf 121510062301387) (lf 121510062301387)) (lf 16175177933) (lf 139651667968076))) (node (node (node (lf 1812045835) (lf 9371927891819419615318) (lf 1812045835) (lf 1812045835)) (node (lf 16174686381) (lf 8191183109130111352846) (lf 16174686381) (lf 16174686381)) (lf 134705007239381) (lf 2072701)) (node (node (lf 1243039678253408274) (lf 1022401787874983958) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 68723570860085) (lf 8191075027137100775446) (lf 68723570860085) (lf 68723570860085)) (lf 9224371956933029675210) (lf 3244337)) (node (node (lf 6375858203) (lf 1022425978875985968) (lf 6375858203) (lf 6375858203)) (node (lf 116561924366530) (lf 6936768493214165762080) (lf 116561924366530) (lf 116561924366530)) (lf 1892579) (lf 3219847)) (node (node (lf 11745452195) (lf 6493974566855176880140) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898132620) (lf 7969849220534656024624) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040911023) (lf 138553095848026))) (node (node (node (lf 1207006484530069517) (lf 138553498501216) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 33538930286629) (lf 6789077440436839301140) (lf 33538930286629) (lf 33538930286629)) (lf 52232641372183) (lf 17114783967)) (node (node (lf 14362534034) (lf 1022413882771505178) (lf 14362534034) (lf 14362534034)) (node (lf 1564735) (lf 8191183113528157863958) (lf 1564735) (lf 1564735)) (lf 1135028616763703500) (lf 3195205)) (node (node (lf 11476967587) (lf 1022424880303865918) (lf 11476967587) (lf 11476967587)) (node (lf 598087) (lf 990895282852429856) (lf 598087) (lf 598087)) (lf 925737) (lf 112161729380396)) (node (node (lf 103915728511141) (lf 8191201122429109239820) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071978771065159878) (lf 7674701321951836094524) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 958547) (lf 9371756731943835041836))) (node (node (node (lf 5435957263) (lf 1022424876948422668) (lf 5435957263) (lf 5435957263)) (node (lf 9002857884217955877012) (lf 990882087907393556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 9076798002144061571270) (lf 3383707)) (node (node (lf 10805780629) (lf 1022418281220735008) (lf 10805780629) (lf 10805780629)) (node (lf 12819341473) (lf 999920073622405142) (lf 12819341473) (lf 12819341473)) (lf 15101321431) (lf 3178841)) (node (node (lf 1368103) (lf 1022439174492110918) (lf 1368103) (lf 1368103)) (node (lf 1679563) (lf 6936768495413189017636) (lf 1679563) (lf 1679563)) (lf 1958091) (lf 126455917625396)) (node (node (lf 26941189316623) (lf 7010438366023221690382) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432081) (lf 990906280384790596) (lf 14027432081) (lf 14027432081)) (lf 2056403) (lf 138550143057966))))) (node (node (node (node (node (lf 286739) (lf 9372080995515052818484) (lf 286739) (lf 286739)) (node (lf 97318524510351) (lf 8191029986742780477454) (lf 97318524510351) (lf 97318524510351)) (lf 132505178579145) (lf 9224480056518695862450)) (node (node (lf 5436088337) (lf 1022439170599796748) (lf 5436088337) (lf 5436088337)) (node (lf 7986421799) (lf 7674638249566820237332) (lf 7986421799) (lf 7986421799)) (lf 9076798001593970114710) (lf 3293449)) (node (node (lf 14564139161) (lf 1022431475360464928) (lf 14564139161) (lf 14564139161)) (node (lf 1564849) (lf 7969714100451206758426) (lf 1564849) (lf 1564849)) (lf 17114587351) (lf 3359067)) (node (node (lf 126455112851618) (lf 138003474939984) (lf 126455112851618) (lf 126455112851618)) (node (lf 1794251) (lf 7010609514903689986084) (lf 1794251) (lf 1794251)) (lf 2056363) (lf 112162668904506))) (node (node (node (lf 598057) (lf 131955086458956) (lf 598057) (lf 598057)) (node (lf 62125695688745) (lf 8191075022739054264334) (lf 62125695688745) (lf 62125695688745)) (lf 14698569875) (lf 17114783959)) (node (node (lf 10403094675) (lf 1022408384810631188) (lf 10403094675) (lf 10403094675)) (node (lf 103916399583387) (lf 7674539171474529533974) (lf 103916399583387) (lf 103916399583387)) (lf 1794139) (lf 3211553)) (node (node (lf 2214780943) (lf 1022418281623388198) (lf 2214780943) (lf 2214780943)) (node (lf 14161584323) (lf 8191291202118238208026) (lf 14161584323) (lf 14161584323)) (lf 123709890961617) (lf 3285391)) (node (node (lf 11879653541) (lf 8191020978444014092300) (lf 11879653541) (lf 11879653541)) (node (lf 130306155323589) (lf 7010591507102250238000) (lf 130306155323589) (lf 130306155323589)) (lf 1135039063399170220) (lf 1736788))) (node (node (node (lf 13624254603) (lf 138552827412566) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 7674701296663068655630) (lf 1466419) (lf 1466419)) (lf 134705007206549) (lf 16980549869)) (node (node (lf 117110136316053) (lf 1022425977131155478) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685107381) (lf 6789194535126662774806) (lf 12685107381) (lf 12685107381)) (lf 123709890978005) (lf 3309881)) (node (node (lf 10551960982613441822734) (lf 1022420481854636088) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 12027736550504451858498) (lf 8191147090228696973344) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 1892455) (lf 3473789)) (node (node (lf 6862972516324592599178) (lf 7674566187574735667212) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027415695) (lf 7969930285327948841008) (lf 14027415695) (lf 14027415695)) (lf 7584211025) (lf 139653010145376))) (node (node (node (lf 918828891648401546) (lf 1022395190134030348) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 101716973740197) (lf 8191048004439824875540) (lf 101716973740197) (lf 101716973740197)) (lf 122610110881943) (lf 9408965512754617893054)) (node (node (lf 5972893719) (lf 1022425977399590938) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705583) (lf 990895282181341206) (lf 69823216705583) (lf 69823216705583)) (lf 6510338139) (lf 3293511)) (node (node (lf 29140078338083) (lf 1022425980218163268) (lf 29140078338083) (lf 29140078338083)) (node (lf 663625) (lf 990896382364074016) (lf 663625) (lf 663625)) (lf 909387) (lf 131952938975276)) (node (node (lf 103915460010125) (lf 5534689832924518449166) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071978770662473870) (lf 8191291220809935880252) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 13651140118578578735154) (lf 9372080991117006307372)))) (node (node (node (node (lf 1204363) (lf 123157785346106) (lf 1204363) (lf 1204363)) (node (lf 131403519221903) (lf 7010456380421731205134) (lf 131403519221903) (lf 131403519221903)) (lf 8855446076609772716176) (lf 8389566517)) (node (node (lf 10805715087) (lf 1022407284896333838) (lf 10805715087) (lf 10805715087)) (node (lf 12416622761) (lf 990893083023835156) (lf 12416622761) (lf 12416622761)) (lf 12691760790363645214744) (lf 3260685)) (node (node (lf 120409073868947) (lf 1130525562998865952) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548473) (lf 7010510430214329516058) (lf 1548473) (lf 1548473)) (lf 53332690018337) (lf 3490139)) (node (node (lf 2751782949) (lf 1022439175700070488) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 8191210142822503530532) (lf 1679437) (lf 1679437)) (lf 925805) (lf 131953878499386))) (node (node (node (lf 1646737) (lf 119860995244116) (lf 1646737) (lf 1646737)) (node (lf 11216124826914660876304) (lf 6936768483318561112078) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 48933972254741) (lf 1040507)) (node (node (lf 12013723795) (lf 1022424877485293588) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029098) (lf 6789122477532624715798) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 12765696388194831515674) (lf 3309861)) (node (node (lf 6375612431) (lf 124809335062566) (lf 6375612431) (lf 6375612431)) (node (lf 5704884293) (lf 6789140497428692369440) (lf 5704884293) (lf 5704884293)) (lf 123709890896033) (lf 3359091)) (node (node (lf 3154485291) (lf 7010438364923710062604) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323533) (lf 7231970450385677025328) (lf 130306155323533) (lf 130306155323533)) (lf 7449927727) (lf 126458199326806))) (node (node (node (lf 11476885643) (lf 126458467762266) (lf 11476885643) (lf 11476885643)) (node (lf 12550840499) (lf 8191237152325639897102) (lf 12550840499) (lf 12550840499)) (lf 9002984002601856041108) (lf 2089087)) (node (node (lf 116560313385109) (lf 124809334931478) (lf 116560313385109) (lf 116560313385109)) (node (lf 139100906021045) (lf 7674638250666331865110) (lf 139100906021045) (lf 139100906021045)) (lf 139103053766861) (lf 3506491)) (node (node (lf 1297089471455625232) (lf 1022435875017654328) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15503777987) (lf 7674674284960909033504) (lf 15503777987) (lf 15503777987)) (lf 1108016365720846502) (lf 3383707)) (node (node (lf 26941055082509) (lf 8191093036038052151308) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845521) (lf 7010609525898806263864) (lf 16040845521) (lf 16040845521)) (lf 16175194289) (lf 1966192))) (node (node (node (lf 1215997189231337482) (lf 1022405085738827788) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 134702591025317) (lf 6936696429023057936404) (lf 134702591025317) (lf 134702591025317)) (lf 122609976631495) (lf 2072817)) (node (node (lf 3825475609) (lf 124809334964250) (lf 3825475609) (lf 3825475609)) (node (lf 1040447) (lf 990896381692985366) (lf 1040447) (lf 1040447)) (lf 69825364451415) (lf 3211601)) (node (node (lf 99517413499043) (lf 124809335308356) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564270279) (lf 8191237162221244547104) (lf 14564270279) (lf 14564270279)) (lf 1958125) (lf 116559910174766)) (node (node (lf 8707709976289488486564) (lf 990873291411587086) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396644407632368042000) (lf 7969930293024530235454) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2007251) (lf 116559910174766)))) (node (node (node (node (lf 1597587) (lf 9372080998813587701818) (lf 1597587) (lf 1597587)) (node (lf 7010555477762724118670) (lf 6493974567954688507918) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 14430150867) (lf 16980549813)) (node (node (lf 11879456909) (lf 1022425976594284558) (lf 11879456909) (lf 11879456909)) (node (lf 34638710399003) (lf 7674701299961603538964) (lf 34638710399003) (lf 34638710399003)) (lf 119311441764553) (lf 3408145)) (node (node (lf 119859250946194) (lf 1022420480512458788) (lf 119859250946194) (lf 119859250946194)) (node (lf 12416589985) (lf 7010591495007622332442) (lf 12416589985) (lf 12416589985)) (lf 1585320401457250336) (lf 3408225)) (node (node (lf 3825541157) (lf 5534662810227242549260) (lf 3825541157) (lf 3825541157)) (node (lf 12249124497688531386380) (lf 6789194543922755797030) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 893005) (lf 117661435084876))) (node (node (node (lf 109962438312080) (lf 139652204838996) (lf 109962438312080) (lf 109962438312080)) (node (lf 11879686313) (lf 8191147080333092323342) (lf 11879686313) (lf 11879686313)) (lf 119311307530437) (lf 2089211)) (node (node (lf 7748434236364146507923) (lf 1022435872601735188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 7674566193072293806102) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 121510733373595) (lf 3326247)) (node (node (lf 6375563287) (lf 1130506872374657072) (lf 6375563287) (lf 6375563287)) (node (lf 954875284611965122) (lf 990882088712699936) (lf 954875284611965122) (lf 954875284611965122)) (lf 15101272225) (lf 3252619)) (node (node (lf 11611234467) (lf 7010456379322219577356) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898132676) (lf 990895283926171696) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16175194287) (lf 123159932829786))) (node (node (node (lf 1206988890464952330) (lf 9372081016405773746266) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 12550824083) (lf 999920073085534222) (lf 12550824083) (lf 12550824083)) (lf 52232775721031) (lf 14093884496544365527102)) (node (node (lf 10201784466) (lf 1130491477735243802) (lf 10201784466) (lf 10201784466)) (node (lf 16980091053) (lf 7010591492808599076886) (lf 16980091053) (lf 16980091053)) (lf 139103053717709) (lf 3350935)) (node (node (lf 2885984291) (lf 1022431477239513148) (lf 2885984291) (lf 2885984291)) (node (lf 4899528773) (lf 7010609512704666730528) (lf 4899528773) (lf 4899528773)) (lf 843849) (lf 3506559)) (node (node (lf 97318390292621) (lf 7674674273965792755724) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966939791) (lf 7674728341350577111096) (lf 14966939791) (lf 14966939791)) (lf 16174948529) (lf 2080894))) (node (node (node (lf 1140973581) (lf 1022418279878557708) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424759972) (lf 6493992585651732906004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 122609976533143) (lf 3195139)) (node (node (lf 10805780631) (lf 1022408385615937568) (lf 10805780631) (lf 10805780631)) (node (lf 17114325167) (lf 8191291199919214952470) (lf 17114325167) (lf 17114325167)) (lf 123710025195735) (lf 3473749)) (node (node (lf 98967322140834) (lf 1130517868967493702) (lf 98967322140834) (lf 98967322140834)) (node (lf 972891882211819716) (lf 8191327234213792120864) (lf 972891882211819716) (lf 972891882211819716)) (lf 1941675) (lf 102266661453876)) (node (node (lf 8707709976289488437388) (lf 6493929531958414721038) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027432137) (lf 8191327250706466537534) (lf 14027432137) (lf 14027432137)) (lf 2023635) (lf 9371954891426951331886)))) (node (node (node (node (lf 335889) (lf 119860458373196) (lf 335889) (lf 335889)) (node (lf 8781505959783715618958) (lf 7231844330904412749838) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14698602707) (lf 8523800663)) (node (node (lf 1204243) (lf 1022439170734014478) (lf 1204243) (lf 1204243)) (node (lf 94905178115550791936065562) (lf 6493947550754970746902) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1008925627905638552) (lf 3277077)) (node (node (lf 2214813719) (lf 1022435873675477028) (lf 2214813719) (lf 2214813719)) (node (lf 855787295642878112) (lf 7305766421785276301338) (lf 855787295642878112) (lf 855787295642878112)) (lf 123710025179297) (lf 3457381)) (node (node (lf 466985) (lf 7010402336126691033100) (lf 466985) (lf 466985)) (node (lf 114912724082829) (lf 990895283255083046) (lf 114912724082829) (lf 114912724082829)) (lf 16175177901) (lf 117661971955796))) (node (node (node (lf 1812062219) (lf 123159664394326) (lf 1812062219) (lf 1812062219)) (node (lf 132503030833297) (lf 7010609502809062080526) (lf 132503030833297) (lf 132503030833297)) (lf 121510599237781) (lf 1711436586065756268)) (node (node (lf 10182981059645284720658) (lf 1022405086409916438) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 68723570860077) (lf 6789140491931134230550) (lf 68723570860077) (lf 68723570860077)) (lf 9224371956933029675162) (lf 3309873)) (node (node (lf 4228046863) (lf 1022431476434206768) (lf 4228046863) (lf 4228046863)) (node (lf 116561924391109) (lf 7010555469509138186272) (lf 116561924391109) (lf 116561924391109)) (lf 1859779) (lf 3375485)) (node (node (lf 12550791339) (lf 6789122472035066576908) (lf 12550791339) (lf 12550791339)) (node (lf 8707854107422429315212) (lf 990896383437815856) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2089199) (lf 139652607492186))) (node (node (node (lf 95117487743115) (lf 139653010145376) (lf 95117487743115) (lf 95117487743115)) (node (lf 33538930286613) (lf 7010438369321756573716) (lf 33538930286613) (lf 33538930286613)) (lf 103367511432038939215151126) (lf 17114783935)) (node (node (lf 1253401) (lf 1022418280818081818) (lf 1253401) (lf 1253401)) (node (lf 4228341807) (lf 7010609507207108591638) (lf 4228341807) (lf 4228341807)) (lf 1135030266232471756) (lf 3342661)) (node (node (lf 12013838499) (lf 1022425979815510078) (lf 12013838499) (lf 12013838499)) (node (lf 5436416069) (lf 8191201133424225517600) (lf 5436416069) (lf 5436416069)) (lf 1621357445350228008) (lf 116559775957036)) (node (node (lf 97318390243469) (lf 8191210129628363997196) (lf 97318390243469) (lf 97318390243469)) (node (lf 999913480043151502) (lf 990896384243122236) (lf 999913480043151502) (lf 999913480043151502)) (lf 958515) (lf 102266124582956))) (node (node (node (lf 2214731789) (lf 1022425976460066828) (lf 2214731789) (lf 2214731789)) (node (lf 9002857885867424645268) (lf 990883187419037716) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 8191327264458147414166) (lf 3178761)) (node (node (lf 12416393365) (lf 1022421579755667488) (lf 12416393365) (lf 12416393365)) (node (lf 1564861) (lf 6493974574551758274586) (lf 1564861) (lf 1564861)) (lf 17114603743) (lf 3211609)) (node (node (lf 6912598055) (lf 1130525565549002822) (lf 6912598055) (lf 6912598055)) (node (lf 13758980291) (lf 8191147092427720228900) (lf 13758980291) (lf 13758980291)) (lf 1958059) (lf 131953475846196)) (node (node (lf 34637904994319) (lf 7231799294908138962958) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101206729) (lf 999920076709412932) (lf 15101206729) (lf 15101206729)) (lf 2056371) (lf 139649654702126))))))
set_option maxRecDepth 524288 in
private def p23168 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31ae31d8c6a98c7068463146678c6e199a260c639098112fe31c84be856f18ec15b44c58c72131225ec6390979130e31c84c2980f18e46034c2d899e30b20b1c54102c50cae29f832a8aa714f42a945518a7a15422a7c53d0a9d153629e854c855f18ec15742b18c760ac2159c63b05650ad631d82b4983f18b460f464d8c6a193242bc62d10ad303631c8c0c999f18e46674d1386b21f82688c073009601342c54d0f8966045a194c3530a7e0ca43034d0d8c0e02dc6834d0b8b0607140e186071a131084211801a9a0f160c2c08053192534165cc8ba5050a2b2242bc6310c5e215a681c5410b0605dc0f84cf380260e246794d01882e113a67fc37d07c533f65848abb0266289263bc23d03ed194e31686528c8318b43204c1983663062329c64118ee194a67dc4ef0ca1118e231860699ef18cc0d982df05311b3635c86cc99cf33dc0144c51805233dc02e471f8e5a1c7a341c7370d0600a23f0c3f319ce00a238ec71d0e721d123a1c0f9006d1cc63a187310bcd1bfe37f869b8e7a1a6a345c68b18a208ba3eec7dd057a1f821b0c361092533e6014805719ef33bc3404cf58d52053a679c35307cd1036206803699e3184c399c7390e66179a380c7370e011a4e39d869299df1cf43454ced813600da675c4930d0b00a4342870287eb00a41fa8ce799ce1a0a674c36501e2144c24983f50e02339e39b86f099cb024c01b4119820e00da08bc119001e045a671c243048200da31fc5b70439114e609860d0ac618fa225c44b0bde114a66bc639098212fc2be8cd699c3333c261858b084e109466fc1bb036e006a36cc25704aa0dfa368c631049a043461584ab0da21b643884cdd8c660b8c38c46f98e721be2603c419180d336e04e80368e9b1b64368472184620862364c72d0e41194e3a686c90c5e194c2f1829899b330ec39f4cd78bee199a66ac633021a139c2564cd39926162a668c61d0b5a1942667c5810c02130a64ac709192933362e1858a981b0e0420c84cb0985302e31d8c0b056a303412a8257193d332e3428028981718ec2c481c3038a302a361c7370d851b1e38986c69993105422f4cbd892a32f233ec5a90cf91c962d486508adb1c942b64cc78b3e33161c38cac993718ec302825504ae326c2624741884a006a33cc6790e81323e318837b0b32323a661c63b037e0bcc1594cc1837e162a65fc63b037e0be42e086670bf20ada33ec6310e1219f464a4cbd882e120263dc5f10c0a1132383c63b037e0be42e082af0bf2199a33ec7070ca219f42ed8c7a8e9f1d3c3834c958c6212b425585671929302631d8111071a302465e46578c5e195a65ec63b038a044415a4cbb805e00cc0a94c2f8c7630ba65cc5b518bd1c6631086548e1318b43a687510cfa19e439f8709197119ee33d87188d8b00a4362828c997312b425585630bba18fa65bc0ad022932d605680dc9967193c33a4cb18c2a1132652c48b08bd127e2cd8ca50ca1126e24d8033093d121620d841d003511fe24285f708fd32be2d8862f0c420bb43294cad8b6a162a655c389070a006a654c62f0c7e3224317861d0b5a194a653c53d0b760d44314855299230df46484ca59912190a651c53d0a820612387c67b0e1d32863a18708993f0e3464d4c9d80a2043c64dc38b00350dfe1c1837f003530de3288c370e11326600b8114992f0b442d181ee992b17843284c938a7e150400d46eb8e5a1baa394cc110e5132462d28c5e991f1d4433c87090e9a19f439f863f0bba12a2646c62f0ca5322e0df821c991331dc3a64c87835e08941014c858ada1c343968724990706cc12682a0990303ec06b4c7f8b2231f6316863e8ca318bc3284c7b8e7e18fa63cc70718ef1d3c39f46b98e5a1ae263ac1830b7a061a639c1830b7a311a638c0ab01911b1636286858e4e1a1213fc1a102b605da13ac2750be209fa637c1e300c531b620f84be815702ac054860698d7093c1574c698bf2181423e4c67833a067c59d4c6581fe00da631c15b02e931860d181a103dd2dae1ae836316d52db61b3836316d9317e31d81b90b1531762dd837d0b15316e05380c898b3044c08a82ad0976162a62bc0a718ab03fc0644c53836a16941c0858a98a31cf435d4475830e00641a9446f88ea11bc3034c4f88320452626c53d0c6e18943034c4b80c601942d281ee8d571cf43554c478342311a624c303062e0c345d64c4782b6061a622c1a5006d310e0028029068619fc370c73b0dc1191631686c90d9e19f433d873f0e1e12ac25685dd0ac61912620c1b903ea07bc15a8043012e019232cc62f0c420bbc32c4c3f8e7e1cbe33e872f0bcd30f605280cc98471064263863909f2308a61dc74f0d9130e66148514986f19e43a84c098c0a13125edcc090989276e5ed89db07222f7261ac63b03720b241594c338b460b5c0f94c31849e09f2617c2b1056617c42bb864c985b18d42d083810c9a17bc2614c2b821a0a82614cc110e29309e0b88036984b18e420f850118470e1c25e4c218c72107c28083870989307e307859b0582190260ec62f0caa195c2ed85610c81306e3a886cb8e861b2a60cc24b0531305e31787070e1219f433c873f0ea218fc2b08650982b04340d984ab0bca0a82609c631082612a2608c74f0e99303e30a864c981b130c30282b49817130c604c425084e006a603c4cd0979) (q (ReplayFast.packedGroup 6 0x18a423e4cfb8c3e33ea725c4b9181533d63418cf49c93135c6074e4780860aca722c4cd181d317629e8c5c8d770204114805719de1aea721cc8d0ad20a62720c1b1053138fe0f781f5047601926a4c6051c56352415a4e3d8bf209da71dc5910c8538e60fb81f302de06ec00d4e378c1e0af432047298e52194271ac5910c1e31f2685c63b1a1538ce3068c7c9b97103c04983e681ab005400780d51b9538c606c8e2f816202bc3034e2d80820234031806500e60f061be85c31c190ee61e0857507710ed61da83a30b1538ae12a81c3056938a636386a09c170d5c19080bd1c160cc20c0c5490301389e0438e258de20fba711c0f9034a0a4a35bc54903020d2436986b69c43020c33b4e1f874e0ce270ec07f1c37028470cc67f0d3602f21f2c42f06420cc21efc3df07c9385e2dc866684571a0435a822a9c2b00c42514e13813a103a708c02b0945383e1d6840e9a2f0e0468b4cff8b7e33fa706c5a51b29382e36b86a29c1304142514e07815a3202702c35d0d05380e2ba858903dd3806147831e9bff168c6fec6170c990ebe1cf83af0b1537ee0cb80e5199510de21b84410c0d37e6299840e9bef094c1494df58a66128a6f9c323067137c605986069bdf028405e4ded82be05da6f5c01706751abe0d08182804f0094010802702d21abc35086911bd302ec00080569bcf14cc2524de5814e032a6f1c0a30179378602180649bbf013c08a4ddd807601ba6edc43f01953766220833a9baf32346ddcc1b0531360e0d3817697d732ac6dd4be3835205d2401c4e51b051f861b28513010e1f82309c6110c26200a5adcbeb17c614445ad4dd58c3212142274dd38ac232322f1c5e30531374603d80791681373e043807d142d37365a28bc99796144c5e44dcb9a1212026e4c5f90c0a120239ec36b0e79371e0aa816883bf077c0ba4c298cae30a428b4dc58202033a6e1c1b90565370601781529b7f095c15a4dbd81ee036a6ddc5bb0b1536e602181149b6f012408a4db5826628726d9c2b704ae03722cbc199199515162cb85449b631a3c34f4daf837e0ada1ccc37b073136b66658dac885302d42148013022936b6381848e9b5702b406c4da98eae1d2432b86550ac2176c63e4da78c32181a6cfc7110e1e1d343ab8d9e9b4b16ec31483510a99368e17786fa9b430bc432a4d9f85d2195c32a85690bc60a826cec2f11b391c6e15e871a9b3b16c432b4d9b8592354a391c2e503661c443a687229b3306d40f94d97836a08726cac1b50b15364e086829e9b23170417c86668a8b0cbc2a24d0b849e342c6354d8f9956162a6c6cc7d191219526a1c3f906fa16ec6a14d8b8b7e199a6c4c0410035356e2e08d5a9aff0bcc6bf4c178c1e305c64a4d8781ea035a6c2c24f0561360e38486549b0307141594d7f837e350236ac6d50d3a02ea6bec0dd196a02bc1584d7b806a00c425245e78646113a22fc5e708bd32960698623082232926bcc58903e533260698623091633226bbc0fb01b535d604a83ba9ae700b4018815299a7044408782ad19a535c601783389adf0ce42254d6d882e11326b5c4191ac535a6015840e9acf093c13c4d658b860c4c10c4d63870e12f26b0c3070ccd357e57d812714a9357607b80d69ab70bdc3334d59805612926abc2f51a99355620884309aa706e41574d51849e181a6a7c5950c1631f26a6c1b91a81352e0e18d49838a12126a3c04500c535160b781ee88a7104c2294c19870230626a1c35107b935061638c6a864f0c9c19b456785e63462229c60d08a6305c25487510acd0a7617481b1053a306c32a4d3f8e2e1c5433c8c1118fa158432845678ace194269ec70f095534ee3a8867918f934e620c84489a6f16f42a64d358b4e162a699c17d0682154a37bc64119b20a6a37ac59709161844208832f08620e4c37586f68bcf1bd42f34d318b7218941b7854c9a5f16e4312854c9a5b105c2244d2b8e9231f2694cca10951349e3068ce09a4b0cc436b80289a4734441f04d21809201ca68fc0ad1a3b03e406b4d1b8d6a1a0268cc1bf055d08b634086b50459114e650867908a5345e2658ce9883212f2670c59918f9321e63c8c7c9907026c0a94c7788ca128a620c41518570dec2544c19899212f260ac1a702f5304e05680d6845f1a0435a822e97b706cc15043df8afa0f7a39ec32306a51cee1bd8c128e7318e4670449f8c5a127a39bc63b18811cd61728c148da30b8436844538c5a114a396c0fd18e11cae31c8bda8e4f021c67447238c6630aa38dc63318311c662cf8c768e2716ac643470585be320a37dc62f0e310a76319829c8cab18bc32a46ad8e4e1ab2347c7270d1d1a7639b869c8dcb1cdc37246f58e361bea376c71b0dd91a9638d86a48adb1cb42b646f38e5a1caa36fc7390de91b5e36b86de8dd31b5c38246dd8dae1bca369c6d70dd11afe38987228d6b1c4c35f46b38e261ad2357c7130d5d003639e800c8d2f1cf436e46898e7a1b4a343c73b0d65179e39a85e681171a5c04540298d1200a2340c687005119fe34080288cef19fc014400d8cee003268ac32f0b2e18441cc805503ea05942a242998c660a62150c63305410a6e319829a853f18cc14f46438c5a190a256c631095912a631884a8895718c425544af8c6212ba639c1a118e531be04b8c6e981f18d46074c978372325a636c63918d9) (ReplayFast.packedGroup 6 0x11961e483d9176601f4517433788ca2cf419b8bb11e6e2cf41ec8bb902562b242358f18866f119459e833717660dd47878ac901f600dc0498f369e1f119459e83371df737045d94ecd81323b326e0c12b1e6a3d3c5dc433781620d7478e8a8308ca2cf40438ccb0d3e3814346809f002e37040198107174a3bec5d78e191e1e10ac19b4f0f88ca2cf40438f1d1506027c00a80170176096c1308b7d02e6072402e89d11e1e2eda6e0c465167a370401b8373175e3bee058835d1e3a2a0c0438ccb0d3e027c00a854316fa05dc12d80ba9b8302c478e8465167a021c70286a9005e3704285814e9b8302c41ae8f1d1506119459e8087013e386428fc42b094911960828efb159211945dc851f1b8200dc0478a2f027e0c245d64dc1820a3702232c46517623bec5648f5717660d9c0828f1d016224cc49b845d1e920dcc5d7832106861b847aec6771c423c7e03e8f1e9e9300dc0478f5c88cb3bec564810506de00dc0478a2f08ca05045dc446586de0414232851f09453bee0828efb17620dbc2358f4909453bee0568b111eae2ecc1b381051e3a2a0c058809f002e3d845d783731df600dc4e88075007a381470c868d0856016419bc38f066d3d860568b1106ce02c47b089d1007a020c6738f2e9ec3041404a8bb71ebf14ac0a94f5786ea3d5a791c36f1cf93c7654180eb174a03a479144a19e3a128273ec46b1e3a39f27aec141145d07de2178f3307662eba0f6c1ed0aee07da78fcf1f13a13d6e04380e90162027c7acc42f1c313d5e0828cec9eab00ac1494f439e862ee2792c0791e49375600780151ba93d4e0418bb29ea31b841a14f4f87a228ba058c0b1033e2e927a6c3031c5a365a7a5c14f1bd21a9a7a4c52b176d02c60588ac906362cf4094830517593d1e08382929e8b144c2878bb307922ee27a1c3d9145d3d0625984d89e3b3c742514f3f87660192058c18d033e2e9407c80b09e7b0dc46764f3b812a019223cc45501b502c6058829284cf025403140b1815a2c440588933126e06640cf8b7d174a099c23c8f2386362cf223cc0f9024a3c8c23c8bb89e73061c5cc4f37945e3cd60938121159202b45884f33885610bc19b8bae9e630c8c1b583369e5f020c1c880589e5b00f402c4f2b8c4e141c6c54f2986b20d0a793c41909853c965d983cd145d3c8e08f80db15913c7678e851d17713c86353814e9e3f38b45174f1d8a6e2cf424a8f189e37010404680649e3304940958ac91dfe2c4278bc419097d3c560218c4a9e27029c6ed4f1182be0962137c0ab0195099e13782670c0d37a66778de89c5338a406040d99c5e0362192c32506713c3e1d9843b066d3c361908d249e17099c0bb4f098b76153a783c0e91bc53c1602280470b153c0e2338efe9ceb068473a4f018062036a1a2c3210a920d1277fc0fb1b553bf604680629df7025401b4dff878e0f4c2c54df986ea37e236dc35706420d0c19886970dc50b6616c8dfe841f081c107858a87cb0d5401786db07ca0e3c0324ef98146098405d4ef78a36054a06cc0fb08ce03622cbc0e706d2165a77ac471016203626edc1011bb53bce2ce83be9de301246494eef91da144c47449478a26253a456c8ad122a251c13288aa9ddb01e444c4ecf86aa3b3c7654eeb8b92241a774c43f1da13b9e12f80eb017520962aa88249b8f09946e34ee581e203a445b4ee3811a01040394ee18bb23a5a712c6831c493b5e2c186030a8217b40f981ef1d0e3b5a76fc07f1dbb00f402b4d838a82360a76dc101087e129276cc08900f6226276bc27902ed3b5604a8ed381fa054a768c0f5014a032a456ced1115a09744524ed184be098448b4ecf8a5a383a4acc9570a262562766c3ad00c924460cc819312213b2e1b3836312d13b263378e969d8f01fc04388809d8b1a0c33f868d1bd31a6c6f44ec3888a0ecc19e4ec184da3ac2630cc61030d08ae2e4822a9d7f06740c989249d3f0dbc74f4ebd931e2424486850d120d263e4c789810a1e26224c7c5130a22263a75dc8b70a2622ca75cc5c912853ade07e80ce9d6b029c0664eb38e06124a73fc0f51cfd3ac62a08e8a9d5f150c4814ead810a08ba755c5f50c02120c1e484809d5314f42a081869d4f242c752c9850a262632751c4e3082a12aa750c53f08760cea681c02d013202746814e9f8a7a14fc2328352845707f41154e9d874a3a6e1b883389d330a1445f4e978a7a3a563e787a58aaa1f223d1c53d0f4a15543d14e938a7a1dfc2aa877c9d230dc404c83a9081d3a3e62b844c9c1f02647074d1b9a3608a2746c27f04313a2e0d481769d1303a40c98e1c9d0f029c742c04319253a0e21f8dc48e231c443a6829a8d0b1a142464e818ade15dc10e4e7f814a032273ec0fb08d60dbc2504e7b86460cea23dc38707c511ce239847b0c0d39e60d281869cef029407a80d89ceb056c0b94e73812e018a738c27f0a9d39be12a81c3055d39b60888d80971b040462d49dd93ba2e340e78bb89aeb026c6ba4e6b812a0ef2734c5d7063d399e0478d208e8316240e187410979326e3028c9a9ccb16240e181c50e55398e0698afc9cc318846464e5f835205ea72ec6291a15396e29e86291b4d396622783b30899369e20b8da68e5f0924311872e9caf00540c14e558a06199a729c0d31579394607c80da9c9f00ac06b4c9b898a0e3464d4e4d86a2))) (q (ReplayFast.packedGroup 6 0x2ec402d802502fb027c247415984c2201201fc00b007e2ec202dc3e51592059c018803506d239f45da403f87ca2b240b38031006a39f2005c3e51592059c0188035002e24cc49b800b06b60d5c5da8baf1bb212842368e2e80170f9456480a5150600940b3800b173206845be81a5174a02b45888ef907ca2b240528a830162009435086c702ce002c5cc81a5174a06845be82610519002e01283e51592059c01880b1001628bc01f83d1176615241a486e70dc21afc37e86770abe036c1f6846709222ed201fcbb908ca2e940058a2f02ce00b4007807303f205f401283e51592029454180b1013e00540d685490d6e0d2400181590dc61b84677869b0cee0a1c01f80bb04b6098c02d808b839205e202dcb3d004a0f9456480a51506059c01a809f002e24d405e842b06762ebc216842f065e1cc45da805b1ec2022a232c00b145e003c0b3802d00e607e405881a916fa055435b403f87ca2b24056800d824a2c42005c0250162003400583430dc219dc03c807d167a31245d9400d8a8e0f9456480ad162200fc0128167005a02c404f800f0dc61b840068677064201f403b8baf17663cdc4e8402587ca2b240528a83015a2c440b38031005a00d4058800f004a03b40758bb5174a069479181a917322ec45be8155094211542338bb908ca04ec517446580e607e435b43e588ca059c01a845500620f942508bb49a0b3c241a94c45816a37c21f2c46508b611645d88bb907b228bc0b38031005a3cd41f28b3c8d0f00ec622446588ca1a1c59e8c498a7235cc0b34c4580ee0162232c687167a2ecc23280e101ca2a0c5d280a7162204d462446ff83b2162a232c933126e3c643438b3d02ce00c401680b106ce19dc37086ff145e050423246ff8d0e2cf40688167005a003c03986ff17620f645dc8143175a084c6248d048dff0d2437f854917311bfe018802d006a31141098f668d0f059c01680b101c6047c5888dc11766021c1b386770dc204ac0948f3517722eb45178d2104260f645cc8bb10a8f15241a44337875e01920b3c167014e02945888ac9066e047c59e436186de00da19bc16701fa0cdc01b80a716220294564808f026628ba19bc337176a00bc0b380fd0a6e054a19bc167014a2b240538b11066e0d845d8446597720f960a9851b176d0d8609b81331e850cde0b380a515920d5419b8bb3002a116c1b086e10a8e0d221b0c361175e029456480e706aa00bc058800f1c423c7a1b0c0a51592116c1aa83211ea2029456480e7016224cc49b8f5c866f059c07e809b176e14bc0a941f7811e00da0b3ca830dfe02b45888361066e2ed41f281f706d23c7405880170cfe33bc0b3802f012a3ccc4e8838f1e59059e541809f001e1bfc0568b1106c20cdc5da83e5085e2ebc5db8f1d06d202c40fb8ccb0d3e02ec12d867f19de19dc34380f7002a00dc79f836b13a22ec401e8057039205cc5be826102ce2e946248139145e01cc0fc81811c462e621f2c1f7066e2ed41b48f1d150602c404f8e1886c307dc19b8bb506d23c740588b3d06c23d345d9436195061bfc0568b1103ee0cdc5da83691e3a02c404f801706c2274401e83e506e219fc70c8cef1e923cca1f2c1f7066e2ed41b48f1d150602c404f83e486c32a0c0fb8337176a0da478e80b1013e0d841f2cf59175d0d8604c8f3883ef1bfc19b8bb51506005c1b0842f175e2edc1f28b3d010e01fc5d989d106e207da1f2c075001e03dc79e8f3f08c90d861b08bb100ea1bfc19b8bb506d23c74541809f07ca00dc07b8b3d010e01e42478bb3145e115c1e88bb887cb3bec019836117621bfc0568b11066e2ed41b48f1d1506003c00a8371175e0c8478789d107ca1b847928547068d3c9619b8bb506c22ec403a845717720f445178079167a148c0a94f0f80ee378c51786990dc20f441a1845717713bee49989371e322eca1b0c337176a2a0c00b836118eb10ac2178baf176e0dac79881f7074a11967a989d086c33c74541809f017a01d437f8337176a0da478e86a30dd20d845d7836b006e03dc59e8f4509250d8619b8bb506d22a0c1b08b3d1eb63c921b0c6a30dd21bfc2328bb900ea0cdc5da8f1d01ee00dc1b68bb30a1a0d8237fc337176a0da478e8a830162027c56486ff175e10bc70c8c7508b2116c5dc8465176131d61b4848e8dff2b2419b8bb506d23c7454180b118ea1bfc59e8f571e1e3bea7abc3691ec631d47ab4f6381620dc45d980871e993d5e5db83690162005c79981f7074a27445d9807f0a263d3e665870309213d362898cf498eb02c404f801708b2116c5dc8bb106d611941e486831c322ecc378848b1e660e3c1f746ff98ea0cdc5da8f1d15062ec41b58369013e005c247842b0675123e05e86ff091d31d65418f1d066e2ed47a78369016200542a38f5713a231d45178f39176601f47b14f39801e3cda63acac91e722a0c78e8337176a2b247a7800f002a24cc49b8c750306084c5d68283174a3d340314f57802a151c5648337176a3c747ab81831eca020c03b8bb3145e3cf410981031ecf2eb41418ba49ecb0da40588f638cee1b841a44f5795923ce65cc8d05051631222a3c5470a923ce27a7c3690162027c00b802f00ea02540478e051c322744517868d1e6600ec7a4c38f00b13cde1d480649e3f274479f8bb69e1f021c7874f1981063c7a787c5130d09) (q (ReplayFast.packedGroup 6 0x11427d7c38907c53eb606380369f570cb4228477f8ece0aec3bf4fa989ca30aa7aacf1b043507860168f5483ab07540f0858a8b6716cc2a84d4389fa350a7abc2ef0fa513de27b8f569f4f137c25e473188261cc27c4c37d1f113e9625d8cd29f47170c6ca4fa18ea219e46a742a1849a0a827cfc0af01b93e7614781749f3700ac1224c3f987e353a7ccc34d06553e5e12b810f05613e5608181529b3f104c6cf4f938702133c7bb85ef097916ae11885aa9f2300540894351883e14041a88c209f1f38bc06e4e4d883e13147268c6c9f17311c0f74e4d8702137a69dc5a91a75374e62382188e673e2c66e43518c520d447268e07090d1cc631687310e661d443a28dd29f1b18c43288f8b8e661d4a79dc0431e753e262da83fb1ec639241db4f778b423dda7c3c935022530de2d884f3186d3e162bf81f29ba7374c63e4f019dfa3c0425e4f83982230ec7214f818b3e07ca38dc2e50e353c663138606835b18e43138503035a31b42c0838d1e313dfe1348606967f170459f4e558a0a362a59fc6271ca92b2e59f8acb024e28c27bec2b71ef717e43334c37986e1cea6cfc10d09e6367c255483989ea20e27bcc70f0e75152e0bf854a9eef133c3264f758b6a0fec2ec4f6387f63d8c6424f739a9e1f12629c6390b6e314a723c5b71981114e2798452894b16dc723442186e612920e0c4810bfa1804211842103813dc6088810f19253dbe153858a838307042c54c858b3a0fec6424f6d94962bbc0938b669ed70fec1be83ba9ed301540f64ad1926a2b427b3c2f91a3136562d18ec91b2912be08684ae9ecb0e041de43938dd60e4a7b1ce7d07c134266848473016d31e663c8d4e9ec316043034c9f84a2327a7aec9330c0d3d6e1c384c09eb304343df4f57883e30942948e4c830b0dec1cb415b82b606120e0c1c1037b06f400d4f19988a044a2e3c32f06f6164c375856d0b8e0e4a787c5c307b916ae0da8f191e1e31cc0f744af8b5606cc3198593095d3d4e2dc86250a9d12be1bd84ae89ff13fc6c54f51821a1ef200bc013002e044a642c37d0779047600b811c95a3311408e4a35968a28d40938ad0895f32142574ab5968e2bfc09b8aac943f287c0a08ab49e9b2ae40a08a229e93286c558814116bd37be5128abb02822de24fdca4313f62ba2521c12b024e290a5aacdef16aa2abc0a08a189bdf37bc56e812f13f12c065808b55026e2aba7a2ca5b14ea05044f54f439396266c0a089aa9e7b03fc6f24f398372093c16682b49e6f04bc4fb4f35979a04ac5684e65837e0aca64dce6519360ad2006c00d17713cce17c8dae9e4b1bcc2e544af88260dec2574f239e0a01920face3f008607d2035c09700d5119623282b495cf29045ae812715cd32660098c989e3f02640294f1d8b860862691c57f0b0616246914f1983e63c6c10b4f0f83e63c6c6cb4f0d98d232042434d2984aa103415b4cfb9cca326c15b44ef99f610542778d290ea133b6021806889ab13546764e3d8bd238f26a2c1b71a893c2e72880db01ea09e264fc60504a6327c2624f01871a006a77ec425071612f277dc59f037207ba77cc40d1c55391e0da859f0b1532263208c891b45336660f8c891b3932e62cf83871971103600880150229011603480451c8d102e205840c8e3738dc66c871a9c83092c15d8e409daf03a467a4beb8a7a2faa669c63b19a534ee2c88d3a86af0d5c7864741838a1d02725c5711dad1f8607887e08e6b18cc39a4baf86d22eba6aac60d1aa938760718e1c9b0f02946c344b18962392a6f8c24d1be139862d48e6096230da45884ae381d62b8a6e3c0eb1df10d161b1834482cf0e2c0b3418f831e371a70fc0e9017906060c98180891f0dc470f4383859e123a01fc383007d37560628dd49d4306a47854d038ae2340a6eec0771bb9077e0d381de9ba301f46e84dcf8112373a382c6330e0939f60208efc9cf703f46f24e4986d639ea710c3731d41385e3128e169c2316847244c7382b631ca6f8c1b105c60a626f7c127025628f269dcd3b1cc124ce12989329b3308cc6cc4dd78ac215946eb4119835604626ecc5bd0aa137060d3817284e303fc067827104dd354604c806a99db16843264c7581ce1a0a624c57507c52ec62e183e0975f067c07986829733167c2ec40638196033c007803702e2018a588c0f309252b9604b805295c302446904805900a0d8c57049fb825e27ea571c2610181274604c83ad1bc124de2b7857f03dd2016402835d15c524d6028804f0b152016402836715c924ce128801a900b20141d28ae6900b0c8c1aa83388f170ea419c46af82b61aba395c5b506fa16742c546bf8e56043c00d46b78b320dec1c9463f81ee33b22afc63b1aa1151e1288253195512860488d10843f00bc7084217843e15fc10b448f98d6185c232c5770c9910b62e082f7037e0c7410e43e58612362a19dc2bf0f150a1e29f833a835b107c28184bc82fb08d431f41678026005c2128113098502c618e85d880b70254029c04300c500fe03081bb00a500960708dee8017059c005845507ca3c04564400b835a2ebc01f8bb500162ec402d802507ca2b240528a83015a2c440b380350162005c0be8c751e660e3c5db83b313a2098e6738f2c82fb00fc5da800b1762016c01283e5159202940be8a82835b0f94564803f176a0294541842f0016) (ReplayFast.packedGroup 6 0xada382ca3f16ae049c56f46f5819a3ad46df46df8b821c8235bc5a518b91ac642f848b109119660ab8e5c84e3055c13b827104f918ce631854e8c5b14445f74619944604fc55c461785fe3caa2f2c10d1b26179425545eb8b3e366227fc15d038d11861c084c9076d10ce16382b48513304465741cb869a0f720abc1cb0512055c2ca860919120a24276846086f30ba4219415782ae11840e58595051213fc719873f1822185c1bc84ed19b90e7e2768d9c86f3072c2ca82891c661cfc6088caf0fd9055e30b879103960afc0ab85b70b2a13fc71987470dd61c7c15c85ed0bd608d43b4859f094a06d41bc81f31a2a1e6c1cf8b988c2f18643d381cb05121654719873f182235fc22f45e38b2a38ca144c2890fad171e5db8a4103fa2e7a230c4610f8515a608b8de1037207ca27bc4c50a36130a230c67302ad117e65787728867195c32a85690bc50a26335815782ae186414488330b5210cc31086190c2e20d47d08c8c8867055c30c828905da0b8c22f87ee85130a24219815709ee1fcc176828908c210cc4288fdf02ad13de219828910a211840ab86091a760b8c6bf880c8513055c14484f50c5a171c14484e10bde13dc60c883f06a2155442c462d82ae13b414445c7851213842f784f71832055c276885a89ef0a2427086170c3217bc27b83871f4d13de0ab85c708c2165430484f70c5a32a43e4462d88c2171c27b83870c5a055c16e86330b8619642aa82e30f19196630b85ed0bd606fc6a68d348c67353c39f8c110aaa32bc3fc462d88c216540ab860909ee2184654862d05e21fea316c2e31afe204a2e3c28902ae171c27a88448b8f11840ab8609095f0bbc69d44618512055c30b88650c2e12bc27a88468513055c14485a90c2e19643a886791a9e1f52144c5c70c5a1cfc608815719a221843a286f90866214430b88650c5e18242f484f70b7621142a6861f08220d0432a8c3f05121182316c6171a9e21922e3c5c702ad10ce0ab84330b8f185c65944fb8c421cca257c5551b4a218a219c15705de10cc0ab86091a761f3a219c6190c2e055c21985ed0bd220d44328815082616a43108d7f0ffa0bb4257882909e619643aa87530d721be42aa88630b76350c64888470fca034c3898d3308c112be6bf87fd186e20d2219cd9f0f4d0e662d4865682af0e640e587d70c3217c42f48157086220c42098d4f0e7e1d3c61d84331b161384255810b021a3f5c407443385ea0bdc4078fe30fe9055e1cc87d7086617bc3eb8157073217a427d8e550a0a0bd417b84af101d0e661cc84ff8c321e9a1ccc7cf03961f5c6a787450e7e1be43a783990826139c255810d0b8e0bd42aa84ff0f1a369440545c789ce353c39f874f082612ac086810b0be23f5c3c844ff89ce33221ccc7d70bd20e6472a87ba87331f5c30482f509fe13842828507101a20ec208848b073113fe3eb82f705ea1e44257c1cb1a9e1cfc61d877302ae0df42f78705021613143dd445f9afe20221ccc633049a034c311845e8397185c3ea41578fae185c30c85e902ae20d441481cb0ffa0e641bd8fc110a50e66432866d05ee12ba0e5c61702ae21943eb86171052186441a85e90396214c1bd839909fe12be795885d108e0fac37a439985ea12bc40a41578fae186430485ef0bd2055c40c8399105e39541c38505098a042c670873f1876356c3f782f50e0a20221ccc37b0c321f5c3048ce10e7e1d3c1cc882b08623cac41882f519aa2022218c66d0fad0e662788c4082af1f5c0ab8399086210ce336884a88631f5c0e5c66d03950e6621881570b2a1f5c71987450dbe0e6421941cb8c2e18642f781ca8867207c1978555109e369441d848b1aa910c60ab88510fae19b442d83998c2e18642f7850b0397137c6b141578b2a1f5c12d86090826055c413832f03961c34385870f0e3e1bac36f87490a8a1adc1cc8433086219041b48199010603b40e98ec483971cec273866d10b5055e63c81570e761e6a0abcd4f04b6182427884e702ae19b441041578e8a1b7c3a386eb0e3e104c2ca862d065e171c2a28399086610c40ab855d0ab6072c07681690d6212427f2c34f0a993f8e08687049fc314147ee4fdf8c1234ea39ac74f18761cd27eec38709893f6e2c88e329fb30bc469d4fd7858e0ac261cc3eb18713ea62df83dc9b530f74695c36f06a52cfe17b8b3e992b01240894c87879e162a615c23d1f01200e2cc85e10bb6321c6154717991e36a432a870f0bc23ea238ac7170e2a32846088fa90bc219522b0c709192a200c32b870f0bb615846954fd589d2187c3924fd385ae39127e8c34b07bd3f3e008801502353f360f18ae49f970dcc04881189f9303f462d4fc784ae0ada034c06919da071415a4fc5869e18aa666c1bf19993d56023806899cf339c76f42338b6e06d41198f5503e5391e31d8e469a53070c69445458c2215127b5c59d1ed5365631a8d949d43057c7504fc3802a071a27dc4fb18311f9e15d87e69ac714146b14fc185ee3952267c4cf1bfb168416a4d59805e356216ac2d51bf93efe17b8f2a99ef093467b4fbd8aea303a7ddc69d00493ee61f585930b953ede083831e9b1f16d46c74d8d89ca36327d6c6190892113419a8fac9f6b3c6c1f14fb38afa0efa2b6c6330b6206cc2b646b18dd21ac2399c24d0c66139420987329f4718d47d14fb186e6)))) (q (q (ReplayFast.packedGroup 6 0x9c185894901d61af444a867f19de0d5434f80b90af2160c2b885410a7e34cc49d822b04b602ec04f80010146006c472804310fa015c0e48c630bb224a410d85c903fa1dc2115c30b017234cc49d894901d6150413f81791252072411546bd800625a435a83550d3e009c185894901d61504361893b0d7a246442588e5014602ec12d825f04fe05e44aa89290392079c6c0887d19de08a235ec3550d3e0c2c35e89488d870c2c4a480b91a66246435ecdc71096239235ac089010e355449d4355800625a435683550d43022403e8d271276225449486918346155e1048ca286ab000c4b48027061625240758cca804f0d541b283591a6a25b2001c00311ca028c1858949004e096c0cf80eb01761a84363828c804f000c47280a306162524075802701761a84363819f06162524075828c845300f40408056804f000c472830b1292067c07580b90bea180430185fb0a8217b4130825f12322554699817903ce24ec0e4887d01023b7434686831c0a31744b383cd1a19000e18589490006240c013825f062a2552013c30b0172180c2f6802704f61f844a48d3b123221f42c18571127607c40e78758804f000c48187e110fa009c1858949033e03ac29e85411b3205e40e48de90cfe155c3be402781020c7449d4003800601e444a83d1109625c409588c480070c2c4a4819f0a82000c12d826104be24644aa817904fe079c0e4892910fa009c02b8039192602b46b140278d1a1a4435a8d92800721444ae86c30d1a1af41148307061624644a480eb1276340c0018f1f10f9000e0e780571bd2000c013867e9a07160c2b887e103e108a618580b90a8234cc49d8d9902f209fc0e48d03125208a40fc81fd1a4222526ccc30b0172252430185ed04f214f42a08c4712520a1446280ad01ae00c442f46c38616252407586c30519364e1858949017234cc49d819b01d615040bc827f039224a4702822912ce07f41e6889486170c2c18d8903060a2574428c131025a25c41e888948fc327444b7451f841634821f9c12512e10c2e6c986ab189224a4693830b1276064418d890301d236740fc81fd112a3b8c1f9831b189224a4185893b03223b2c43e8d9910a10fce185893b189224a46c986ab1a4e064418d890301d225a47658d9d03fa22540fc85c90d061bc434d85410a7e3484024802f0056006c04f87e107e6387c4b6850b0a3d36764b485c91d9608b26ccc5410392073c5f18918861736741858895025a3662685c0a31a150c2e6c986ab189224a4693869b1b42246418b890301d20c2c0208c93013e34544aa8d9f84ca02ea185cc491252364c3558d271b42246443e8d9f061625526d0c1ab1b2633bc2a08eb102ea077c12d81c910fa37a476e80e111ca212c4624d9f83a6063a693c9690a82022403e80831276225443e8d1503be349c4aa89190392063a6c9cc491b25367618b89029b2724a46c988c501c2064c6cf867f051625741808d9d1275367e4628ecb06ba259c1e483cd12e2050444a4d9d810a0c0c4814d99860225726c9c929063224ec0c88c5d1b3219fc0428d929b3303a46c9c31b120536060c9867e9a77339469d89289ac70a144624d55863a240a6a1cd87118934ee140830712b931761aa8c5d06ba34d652089669a67180c2f681dd04f2360a693c0411ce534560208c6e9a1703a405d4cf780f202144484ce78aaa1f3a444cce7023e04844444ce58a7a15040d18186924b339447e4807900e2492673c8bf0266223240bc5410a7e0124053801a8d7700f435d4807850a23023f3c0a501ad1f763ee88170fce201a672ce9911ed33762c18603060e0c4c1574cbd89fa39fc65e4cc9995225d2646cc8d120932ce1b48367130132be29f8e9c995315244954c8d8a9223da62ec36306d225b2624c53d0a8239e2620c53d0a7e14041a94b8b923e10bc452423f8ae2160c2bc8037047e2e645c581ee987f150c48f485d90ba250242cc76d0f2a0afc3ec48018a8221623eec7dd05820afc400487990f225541c88956986f21bc47c81cf11e922f60ba826b03e5222e45e888b024e2352613c8d911ba073c4364bef926224540e78876976f065c0cd8912973f0cb4227405f8c0617b413c80a500bd2e2e2c1857103e605c404c8036948314f429f846b06a52196221885a80bf324c2b8853f1c72017c61348639d5e23d2430c261123d217e1698174811b023401b485d915210bc49d485b86e60a1a0eec54103ba21660d3817490ab3bac47c48539242150c4b74851920621f4472807f01d2339a425c0ad1de1212612f82611715211e0ab8d0a908b0dd4672483f8ade312241ac5bf06fa0f9a419c12902462aa2418c36f06ea0f72250c5b5070e18e42ec84a107c120be2fc8f0c905314345b148278bee362a107c20f1a2120861748da118362f6a40fc08f1027078418f480f89ce13b442a480d849e3f5a405c5a30c99202607c8daa8ffb32d457846cd8b5e1b322edc5b10bb51fee0398d211b011fe60908a4c8feb168c7e947f386da0d4a38ec1570c7216041c68f5c8c8718e47b084c487371cfc32143958736158c1ca428985121cfa329cd270e3a15122edc6530bb6177c6dd45db991a176c32947ed857e37c239dc2e31cc11cce2c886408e43188472146cd85be33dc0bf86cd04051b7e0da86de8e27055c3578183034a09da385c2550386) (q (ReplayFast.packedGroup 6 0x3b477288e5071e26143f08491131908e629e82390f5d0d5608f88ce847315647a740ed9d0e03b4001878b1966017c7528e97047203c44c642398af215c4001878b0bb23b0402f8239122233d211cc1ab1d5103b611c8e9700061e2c2bc86030ae215042f685d903be09dc63781e3001e01040358355071e10ac07642398b2e000c06780c91d2e003c3c585790b0615c42a085d9047231bc0ef8e73066a38fa11cc00f0af215c42ec8e73012e08e401b459780061e2c659805f1d4a18042a0853f0bda00cc018802b01be0a1c19c8fad0856113473f81770b2d03b602f8e970b8a200407688990e4e226a400c8ed0e4e23a22cbc98d1242165c46747e18e02389a3b3c08500fe21d2372c35d06d225e235ec0f104d703bc4a740ed8242017a052c0871dd9017e00180a504d603b4047805f0a6e1b9202fc315112a023c2fa85790b02180430185710a7a14fc2f681530a72149418e831b07ba0dac39e8e490672120422683bd197a39f402f827681db029407680028aaf22b474945198a8235cc0bb426b814a1464001889d01db32bc35e40a58a32000c44687e10aae1a4447b80ed0a8214fc135886f0082006c05288bf05160a1447f830511f909ae29f831911fa09ac02a88f70b0215c41de84451da23a62135c33d088a242a076c90706ce228c400886f01061d9c13580eb01da23f47e5890884d709ac47a81990a7e19fc677869b1276235479689291bc524ee34888f70122212c45f828b0a3e23fa3b3c80104d615e42c1857110aa176461b81f10ecd24a6215890d871e0cf2457c8ff0d2223dc14588be900324a478d426b921609ac47e819f0fc2241c1b385410a7e388448480f30aae34cc0ef8801088a21bc0e4833d01060e3c62845578af215c442a85d90f9d09ae3f089070a8206a47588ec102ea096c13588a3115e2424076890b0aae0ecc78d455783920d9c2c1857110de07cc0418de91b02155c47b48af8b0215c429f83731c42041c19c808d07791af64578e968d3b148c1b645198006146434e89050d7a14fc1b583391c9214f439e806d0af216041f18477117e2434494c3b3121524361c7842b0b0215c443783bd0d0e11143468fbb11451af6482836b1c9218042f68caf079224340a088bf1482361c226469d800624ec001806d0af2160435e869d07c11af603685790b020f842fa85790b02180430185fb0a7a14fc2f6836b0e7a39241f183391d3e11dc72c844d0d7a343234ec5790b0214f41f1873d0a7e0dac19c84fd1c9215c42228e6b0dc9146600189290a321a724aec53f08560cf44c2838f07661a1c440494981c2386a28cc34100da146449dccaf013614e4372c89502a51a7629f890706e232bc3c58287067221bc1c7803b00ee0164346869d0dca10ac1ae893b121221944518025117e252447e80eb12ab067c341494998920d741a08c8d06921154728493b86ba18042f68489175e113447e8ec111ea066463a8d87117d24a61a0806d0af216041f483e08d7b1af468749198ce6054a481c98d08b6233a320c2bf0c812396300853f0bda0cf419c83730899231665785790b021804301853d0e7a392468383e3088a11dc05b48af8af215c405848958a7e00cc018802b020a0a1c19c86010bda0cd422680fd006d1e2e29f83710f1521f6184866690a314fc02183b31ae23cfa3f9c0ad1d091f86657890a8d8704140a946bd8b06180c1848315055d14662bc858107c10fce2bc83e286ab0a1c01980ca82d3061c49740278cd61f5a003c36f1481000e4b78003000e05a447280030a32009c4b84169800614641f94003800622bc35e890301fa05a41aa85790b021b0a35ec003115e1af46a147ad8bae384a3bec09502a5165e2cb8eb28ee30eb426f476182020dd425146c382a632ec04d808f18820f8235ec003115e047c09388e5102e225235ac0a519251aae1db84579e360f821aace970cde1f0c00188af0b0215c44b783fd09b625b41fd89690a260d5448143fd887e13621aac0fd1aea054a115c3ad1aa105a64b78971000622bc0b4835504563c4c4b6850f12060db607e8c82845705a42fa86010c0617b4321822b10fa0eb476484da845705a400188af061601541aa816912e2000c45785f50c02160c2b8896d0a1e115c481822b09020c5418e8955127607cc0e8876086ab25c40b48355000622bc2fa86010c0617b41fe8643102e225435a836c88af115422b86a112cd0db603689710af216041f3836d0d423aac31f812f12050ff676483550c0217d44b881690d5611f41e68895000622bc240834b01ea136c1fe80370d6b04bc6b989028d5725b4350896708ae1eb2350c53d0a7e1fca1aac169000622bc185c3751db505a600188af0af216040b4890301fa054c04783e2845703f40528d07011e054a0b4c971004e04944724027825604bc462884b1129001e29889028007000c18589490172066c0cb893b1a662462001c00312d20c2c4a480eb000e2314050816910fa08ac05d869f004e1ab4350422b861625242a0825b04c2097c48c895503ce05e20b4c007118a02840018969061625240758083004e02ec12d8261123209fc1428928804f0c2c4a480eb0d3e3b2c6654007800625a4185894901d6009c1aa869f0d6a19fc355822b123209846e380bb11ca027c00381691d0a21f40e78d3b127508ae00189690d6a) (ReplayFast.packedGroup 6 0x2ee048851e805300a42a081df18923afa045c001007a3b04014cc491221000601e800301da017c0458001088a03fc6f288ed023e3b444664001811600a44bc800100be000c0768caf1302021c7728e050d520fba014c00100be000c0768caf011626040438cb30a7e0dac7248339088a0e3c7728e248003022c00180ed195e32cc02f853d131e02ec44180010e7a392423b842b088a233470e8eba800302ec045888300be000c0768caf1302021c659897900520e3c000828701f223b408f8f2d119a1a343418ed11dc9000600180ed195e017c21584451dca3aec33f8cef00b2000470c40f9800603b46578cb3011602ec441803d12f200a41c7805f1302021c2a08033006a0cd46f28ee50cfe33bc02e81c902ea247c0e9830f12b100a602f800301da32bc4c080870a7e0cf419c842b088a00cc7728ebb0052387439386d31c32233477780091b56115479440bb80be000c0768caf011626040438cb30a7e3b0c1d98ee51d760cf419c842b005e1c9c6f08eee8117000c0768caf00be0d2402f81dd0a2600f400180ed195e32cc05d80f10a7e022c33f802919de1a6c3698263067a0ce4215802f01f21c9c77784791bc2220223cc9751c3e387406080091192096c1a38e231991098e00180ed195e02ec02f851312ea0e3c1d9888100b200040028e1f09160d0a045c05f03ba144c01e800301da32bc65980f10a7e3aec2228ec301fe0cf40458881071e098a0eec00301da32bc659805f0a7e07741c7833d08f203c42158cea88af15e42c0845688f3000c657805f014a3c6c76341dd81da000c6578cb3007a02ec0ee43ef829e017a0eec05f01e2000c657853f03ba10ac19e83b31d8e19fc0148cef0dba0fbc4ba88811e5a23a402c86871886226422d884b1191077602f80f1000632bc0ee855901f20fbc3788701092503e622a805f01e2000c657897508b6232407c8dab11d21c9c23c88b28ab3000c657805f069301d40528ec700823cfa0eec0f1091a1bf43708685010e02140528975127e0d243488ca88177000c0768caf00be14f429f836b0e7a392419c845508560ecc0ee8ec70175077607680030a7e0dac19c83b31c921114657805f131e144c75d8597110102ee0788684807b000c07680bb007a017c35e8caf196614fc0ee842b088a15644a7894d10ee22ac289808707660ce41b5894b0d0a19fc22d869b11863c1c3f988de8ab3000c0768caf03ba02ec01e805f0d7a32cc0768003088a10ac657805f0dd2260445b8883010e21442ac867f1dde1a6c78346e981da000c222842b195e017c37485131d7622041d988511e363bbc052872781463862374c0ed000611142158caf00be15643e18087014a134478d88808ab303b402f80030cfe00a434d86e9162222dc4418f0710a223b20eec00301da02ec01e805f0d7a32bc659853f067a0e3c1d988831102144c0438e248177160c2b8853d0a8206340ce819f0332064c4988915124e05d40ee8c60811722cc6f288e8807b00f402f807f0d7a000c0768caf196633d201ec05f0d7a000c0768caf196614f44c785591d7600f44a7819f011625e439e8e4908ee10ac70e88cc8117067c02f807f00061504702867f0d1a1a6c05d842b1c3e0304571800104b6247c0458056817719fc34d85410a7e0a1c19e8035071e01646288001039202ec0ba8860807b017c00180ed195e156475d898f00fe17d435e8cb30c0214f4289894d033e00f42cb89751c0a19fc346869b0e4e10ac245895d050e226401a884b1d52120c66488428e4f15e42c080251192212c1f0459780be000c29e873d1c9211dc2158e1d119100f602f800301da32bc4c7807f00aa3bbc01e897507b2231201ec0a3007a14fc7028e190d1a10ac48680588ab3017c03f86bd000603b4657853f088a0a1c19e8e4900660e3c6f28eef007a016434685591c0a25e428989748ab315640cf894681db165c076853d0a821c9c016809d030e226a393c05f0e4e03c429f80030b2e0dc419c838f0c0217b4143844d01da14f42a088950ece228c0c3818d110a250c3f38eab0e7a1b9440088170fc11f9e2cb800306e217b4451853d0a82061c0188601050e1f9c22648a3912a03b444dc8851d7e017c07687670e4e03c429f80030b2e0dc419c838f0c0217b4143844d0a7a150444d8eab0e7a1b9433f8c5119de072402c8039007a324c06280a702f2309a44acce50006165c1b882870a7e0ce40768895110a339402f872701e214fc001859706e20ce41c786010bda0a1c226853d00fe226c755873d0dca19fc67780590d0e00f444e881711dd226e02f807f01e21ad401c805919de24bc1b48d80912b18042a0818d12223eb40bb480198a21a0c0e481cf0d1a318c79688d88fc31a0c628868d0392073c3438c63111d1c9e001859706e218042f68287089a017c3f0889b024e1c9a3f0c59700060dc430085ed050e113402f881711da047c393cd871199165e4c6805f130a000c29f857101da16041de833906d600d44728597033e254429e85411d82061c488459781e225ec0438ea51d2e17146894559833e06644a68ec1123911e622a845b1cee2322076c05f00061e2c0768239810e2612076c0030c0217b4076844d1c92017c772878b19663a942fa898d12f611e447787f30906240c11c447980be165c1aa847900be000c3c58ea51966))) (q (ReplayFast.packedGroup 6 0x74010800311aa007400f88888053000c00e805f0052241a02fc00300ea01f4044888d11f2147c457402993a2242a010c00f1d9a242a00fc5410a7e362200ec01f0102007401080291d561a8402f893d118202044a0845b000623e403a8ed30102000419686010bda113c42e879e80bf00a40108eab0d42000c29e805f19ca0c5c45f8909191a241422d87ae80bf000c672831d124900f60008543171500a6014801e8043007c01080298106000c4838081063a24fa010c001007a007c040807711220f3449e8321118200a40828375003a00842fa860107a2121c4a2849d08ba10ac1a186e30d36250c012843f115100f618e8029803e020403b8003111a23e4001837500ea000419688630232069c69981011089007600f8003003a00a429a8527121500a604180030a6e241a00ec5f50c02007427e8480803b007c0018029007a017c046801d117e14bc467408d921214bc4c6405f80020cb42c085710a5a0efa00ec50b010201dc001801d0042000429e8539111a23e448286910642116c646834710361b8419786fd091900f6014801f0106000c2bc8581120e261428d83dc8053007c03b808300020cb430085ed0d42232444c898107b2262422c813711d2205c22788b3085e20aa00fc01f10fe000c437803d10ce01ec014403d800621bc1e6803c803f21ac00f805f011a0504433408d800621bc733814310f6084c4398285060621da02fc13710d9007e001886f110e007c433805f1102022443a869110e6025c046851b1109025e4358103050a21da046c00310de01d40a9405f910e007c1e88866803f221c00f886b000621bc03e807b110221d402f8097011a221204bc8690c0617b408181051d5634cc43b827b02b221c2046c00310de01d477b405f80fa2204443800310de148c0008075065a18042f6845508b6220c0828375093a3bdc228403d91020224014c31d10e9007e00f8881011221d4001831d10dd007e001886f0052007c1a085790b0213841f34029800621bc435881710da04dc00fc69d110d000e03f807900063b1c433801f10d60f440958886803f01fc001807910ce212c03f800300f2219c763886d07a2049444340038006021c03a801f014a3454020869112ae24ac01e805f11d200a4091896080bf15040ef891d1d0e22cc0c781c915c900f6043801f0a82000c0ef891d014a1a4449580411926027c68a801d0d5a1a7c01e88c905160a144b08301129900f64ab86b51b3e22ca00fc0790006007c000854103be150c447401f803e27441e887f3119e04ac4c9401f8a82000c0ef804107a20f3400f8075024a1a4400085f50af2160c301853d11b62364473834502aa00a42a486e70cce0adc470878d0d661f5c17381808053082c039401f800601d4478812300e6082c4b14003810a021c67b8767127e010476689428003000c02f8029000200f43b3400180060004710805f10b610ac43288e5071e007c046888501fe23bc04b88cf1e06212c4c9812f1139025e00180011c4203e40468885003e216c215805f1c3a04ac1ae809681f300a40468023831a06740cf8199004624c204bc08d003e000c0008e2110ca23941c7885b0856017c04b80ff110e3a7c43f409780be000c00088651c4202342b888e50b020ef404b8127000600041b980f912fa290446840f99d3e231c78188e6811b000c000885b0856007c02f878b01f21fcc0ee8f070d3e38841b98a4112f603ec074898506b20484665889d031a023207cc0030f1603e402f801f01d200a40008e2104721a7c4c289430a22264c74f897b06b206746654239803e000c000885b0856388401288ce83bb000c0008e2111dd03e607c80030002388443288e507f21f0a07cc02903ba000c0008e2110ca239402f801f01d20e3c07c823906ce3ae41fa4239805214f42a0818d030e3afa0eec02900be021c042893e812f000404b88971d3e227a04bc3cd07a225f2014c02900060004710886511ca0e3c42d842b00be007c442807f047225ec0ee809711dd08e600180011c4200a42b8886511ca16041de8373079a3a7c520889d1326050446741dd80be000c0008e210052221403f886511ca007c074838f06ba077444e86870d1a33bc7028d81033e24bc624895083bb000c0008e210052221400f885b0856017c348884b125e3a2446740ff80fe025e7838db11e5900a600180011c42219445c80291f9a000c0008e2100be025c076c89d024223ba04bc05f01d200a47e680970006000442d842b1c420dcc43286010c060104649809f016e03ec520803712f60634076835d1c3100a604b800300020dcc08c802881f3000c07c80008053017c00f80e900060004432854103be216c2158e21115a030434f802901da03fc288892112a2264c0cb8e9f12f60d6466540ff800600043c580f99c422612076c003007b1e2c0008e210472017a014c00300be025c3c58029010e02944a680410d2224ac140807304162582014c0030002216c215801f00be03a42a081df10ca22b4060869b1e41007e001800110ca388445c4001807a000400f8193189224b200fc001007a00a400f408b8a823afc0ef8910803f00040c9808b007a000c0768caf00be03e44958513003d03e6624803c8047160c2b88541122622f4758401f8046007c0c685411892229c43989111d6205d412d81c91e95) (q (ReplayFast.packedGroup 6 0x3ec1b046cd8346060a35dc48b0f65190612b86408bb7104c378456d85de0e622a2c2f30ace176c73786cc89ab2a945828127141d134e2698139024604d44fa44d3814a048408f89fc82b305540ac811f024a281a0aac4d302b20552269ca09153a0504585426986be00120c2c1850cde17e46318ce71e121f220c2c5f110d60594134866f0e2e0b643e7873b0eaa1c7c0c284d509a61e6c2a287a6830b1f3c16c873b0eaa15743a88ca10b4607243e181850f36133c26b87bb09f713ec3d341858de61bac38f858f0b520fac2a285cb0f4e39143dd837b09ca0614256856d0d7521de199801a90eb0dc42074873869e2ec2436c2e110d7093c3c843598c060d62390cc3b18220934171872090d3055c7bf4867814e36e205fc0e50142097c05f486582ba05ca224c5f10c0a1122430c57b0b0a0f82027c049009e0872342c36901e2143c34241598242056242ec0311f35216e5068aff024e2a7a428c48b1faa13a461c425980220962426c161030d1e1e3ce82e30f0d03460688cfd023e049c509484b806a103a422c03301920cda420c091006d20ae3fb882b108213c4426483d934e276413089ce84b3003c12c4839849218847c6461198360e6227dc61109f50a860d882a0905f024c69082f3022d20ae2798838903f27740c7c18f039a074c4ea418f831e273a36fca9917c22e3c36f82650eb1206e15d82e30f092046017803504891fde27684eb09ce20f23f5c7eb10220b7c3fb47eb85c60bb43f548019556049c50a47f384220f1c2c547e78b6a11ea3f0cb87179e0984548456185d213b408685608f5b09440ba479f883e1a4238ec19b19e90e2e1c5871c8f1b189c6ad478b8c0e112419680008b5f26b4093899c8a9716bc2a54767837230ca398c7c70fa60fac3ce41f5992e168c0dc82cb1c2207d41838c348e2f19a43eb4715860a09da388cf250ea91bf60198d68866f3ec422641ab835606a40f641d98132076478283368df70ad4715860304ae363a28fc2bd0a3d1bc637084e51a791ba637084e51ef11b9e1c38c250a0227447da46e3837e0bcc10e46e189ca1d5c37d46df93be074c5c746dd8ed21e0472087908db30bcc15b46d38086044a366c25719551af631d8639022d1ad62cf8e388d67074411746ad83e606ec0dc81128d3b18047d580008d2318dc78c468d843e37e2343c6010bee17f42f78f8e8d070dd466d46778122207a22cc10508b11906302882e8bcb139438a45e189ca1c5a119c59f046514ae2da852a8a47161c29145db8c7633322cbc59b0c8115ae07b81528acb028c77342cf82ae0b3a2afc2f70dbd15660ab8d668a93055c2af427782ae09da13ec15704f909e60ab82788a6b08f41648efa8a5f24d462c452d8c1a1cc2295c37d1ec5149e2ce8f888a4715dc691431782ae3c2a002c3910d061a3402c8005062d147e33c86cb049638dc2b2829885130a24670451b9ee2333a28cc121140913de2b7857507c113761978bfc893b04b409f8ab6892704b40948a06891b02b47278d2088f30f6c1eb858a84f7055c13d446188ce35da114c1d10451116665d84a287ef0d7c04380ef0cfd0fd603b867687df18ec1278e5a87670dd43d64379809233ca1b6c41d189d0dae1188d97042e31cc49b43598bfe1b64660411d802604721a4c5a5037601840f843478c0a3e6400d434582ae094c13e42cf859e30c21a1c1bf04310cd61828d9a862f0e441af8d24862326a409389988603164438d428b825a04fc556428783661b32140c5a50775098e0ab8c3084730af417381b30bb5084e61d8c1109da0de2105c60b19c107762178bfe83831784392418f83a22dfa0c0ccd50ad617920acc13b02662af20aaca27026e27d208ccb2f04ca2d22081c60508a103e62f485f708a1032e302844e814b2c146da8ab2812f06641b18e1c811b13ac7294063821a1c44255405f8a9a061a01ec36b1be5008601880351bd6032a00fc5051a2d0076010801f0a72007400f803d1aa20eb473e80a500bd00f601080750d86025c046801f00420074000832d0c02180c2a085ed08923aac35080f912f6240c03181df04ee3adc01e882a80c7008404b8001065a17b4300844901f2023400f801d00ea017c2b8858303de180c2f6806304f21462031cf1b01fa0fdc03140f9862a008204bc02100ea1b0c764801d003e0eb426f85ed0c020084000832d06da113a046c31b0041017e4a1807b1139007e010801d00ea017c07c808d012e000419686010b06180c2b8801f1e3602dc7ca8303061a118407fc2af022d03e6000832d0b0215c41db8f1b130a01f444e408d80be008403a8001065a18042f6808d089e04147af408d8042007403a85810c0202346f08ec909be13dc26e408d811a029618e8020811b017c010801d00ea17d42bc85810c02180c2fd853d0bda0234020801f1cfa02dc7648073014a13640a98cbb0966041406a832907b90296000832d0bea15e42c085710a7a14fc230852b0a36045c0e083dd06a600d41648e4a80bf0074010805f014a01d400785710b0200041968065076e03f42988152814b03f430185410bda007c064808d03be0c4413b405f8042007402f801f012f0c5c046ced9112201f449f405f9d82008400e80750b06003c18683171895008600e8003000215040108907011223e40ef80298a8623d2010c0030052) (ReplayFast.packedGroup 6 0x17a42fb862501f20cdc748873d070a3ea41e0c37d1e350e262e286370b7e09a447880d91ab638b41c4837d0b4a20c42c584a3036e00c40c18f530f490e2610f868d1f5e0192134c0d90b7e18dc1348101043e1d84251836f10620f7c2ba8581071224141188d10871316fc06c82690202128c41885810aea1d841b783df1a6200d410f863705a6032400a81870abe3442134c0d90b7e18dc478821f04d20df42d283c110620efc2c584a3066606ec0db80310036395c7a9873d1a2220d2134c21f01b217143468269064a17a42fb865f0c4a03e419b873d070a3ea42ba83890b5601ca220c7d50f220af43c043258d1a087c2df8d8b1ab60c1c0f689050d5e20c40f283e300e6004c68242698b8a1a3406c82690bd217dc31280f9066e1cf41928fa884d3036417f8d8a83cb16fc6e58fa881b316fc2e280d903ca17b42b8858100023a7c34e832d0ec21aaa0f2c66508b216fc31b8e2d03ca0df42d2858b03b6075c18f810711ea09a41f041e5843e1a3403283891e0a0f840f581e51f6e23d206cc5050cba199422c85bf0c6e11841be85a511760efc3b083d1088223c406c8c91022e0292230c46102022112489cabb16ce04d4584484591ea244a230c4610cca14144228459123b247405248459932045c0dc8d9b1a82095c2f886050206211419c491d87b2244e69787a49223029422cc53708b10db6021836c8d8b03bc362490d8ae2160c0f9490784f205da482c5751af1226e2b78f848143226c05043b9886e0ee246fce170b82374a45dc5a507791f9665583e08dff2df45d28261150507a60f486fe8fbf1f9415e87de890b006c242832a823304645348a6d04ba29ba3f4c7e911762a4c1308b8881d703ac70c47e99176097c12e8a7a8fb71fa411287da8e67183c39948bb97062a341328bd0913f05dc6f688de832f22ec44f40e18252049c52340a181c2296c0728a6c812f172404b8899032e02820c9c18d0312064a46ccb4d0a862cba45ec8bd14e522ee04288ba913f22ec0448081138d0fb644f85c911b22d3a1aecc67113e0d7404083ed138d240e2888bf902522bf247fc2ab0c0d22062e480c0800b226c4408005033e2eaa47bc3df06de0e1245ac0010a86244a44fcc67113e2d0445a89bc91eb0dbc63b48f18bda1a7226acb23023e2bba052c4d50149040e2f8810284d30dd41344883820e0a4c01a82689023204442e84a2900b04d458140c19106047c0928af6804b053c353869b004a201406048a9804a22a2476c12f13e523ae0b0801a893b280424e8aec870b16fc1f183df070a0d4a441cb2702562a9a269c0851105029605284d3141204fc54e489f913e29c222ec45d1105201612f88051dad23a654f812515a5239608f812902562c92469cadd024a2a82454c8d30181226e07488a886bb17245b88ab706ba29c222ec089113509a679584a280eb01d4042808900f602044cd89c31356271c6fc838f07a20f344e5845d138900161f4836704d225244d68949000a2b32470c935003522d61f480831169237e2a0860691b709fc0c9489f8b9229aa0cbc197113d23666338a71166a227e130889e812f2b645468bd71706025c4eb40a181de2b1453d89cd1722028403f8363033e38621fac3f50d26377246ac12b0252049c4cf86651345234e4698abf04ca2b5208cc11904be098459848bd87d201e455d88bd16a5234e12f82611581234651c812913f10d7e1af8ee291970c1417b86af04e92276465889c90ff067c43f43ed87da1f0a070c0eb01d2038455743f7824e04b41fb8ad68b5f16bc4de4881950e2f0c5d48881159d09a654389a5150209a45424881833e2202465c8cb0242047c4f348cb94b604cc4f5426981de067c13448c587aa34ba26ac4d309aa04b409489f2917b0d9c0cf8948917722ec03f808713a522ee4de80831681228e4518a1700ee26f203cc079117a22ea459c8b3144122f6041807d133522ee4e38077144101e603f808700f2268245bc159113922d65a08aad06ce2522459c49d16c522be093812b146d22a607780e314b9117622e86da90b7056442d48839ba2373c51946a391061a8c4f348a7942e2ab40a08b46914701fc03c899c913f03ac714828c913b27a4532812714b1226e03d8a20913329840948a96912f15543f1489580f602044cd435d86ba2522447c12f024e298a443c1271365220e093812d14bd22061b1894890ff0da436246d794b2048c52f46a3825227b22b9ce0f1d220dd422744e388ee03721afc31f05ee19d2058c0b106be243c27380b106be243c27686390c6e1efa1afc6390c6e18d4285888101d20d7c28785110ae6260c26c84db085610ec1c7896b0d7a23ac0518e0b12ee138c09588cb08d61eac27287b489c713a427187be86bf220431c863b0c6a142c4c585131322265426c84db085610ec1c7897306be21fc4bf832106621b5c3518f07110d21fe43f88828e4f03a439348838c7218ec4418887822e23ca441c11f11a5220631c86350a1622044c588bb0a2626441fe8994910318e431a850b0a1e14442b9898307fa22d243fc36f08d621ee07d84a28ae714444c340b18a1618dc2bd85730c6a02c433a45858b0a15ec1f1473b8c6e18e4284471f8ae216041dd4193833a067c0c98b968d0f097c1328b8087ef26bc5758aed0076067c7978cef07ed11c623886868de3))))) (q (q (q (ReplayFast.packedGroup 6 0x81c104807102c607aa009c04d0cda00141ba84a3020e087c1c483c10cd216fc01f831305fe199c2fc801306be0b6c13d81750022057446f8072802719b4002837505fe004a026c0050b7e19741e480258a9a1e92009c4a301f62442002c66d000a040403740058b7e17140028013004a045c64c804d05ea0df470b8da8804b19b41e0821f0b7e11ec1c38d2107ba20c46ad82f70c4a34ac23a8025002d013633683c1043e19a40eb8117081a136c17a88f11c2e07940c380258e0e06fc6b24013807e075c00283b508b219b41e0821f0b7e18dc2e28013009a00941be8cff07ba0d84083838500f20bdc32f8073012e07a412c4079800a385c3d2404d88323f72012c03f0cd2075c22c8005076a1714009866d043e10ac26d88f1004a0bdc6bb804d03c90166595811f15f9013618383051ea6232c73a80d8804b19b433481d709b600fc22c80050b8a004c21585bf0cce35dc2f485f7066e128c06f8107009a030447280871206234c36b819f0049013626d811a802719b41e0821f0cd2075c2df830f06260bfc70b866711ee17e42fb80131fba0b6c13d804d06fa0f740ba80191a5501362df86670bea17dc2f48e1709b6079422888df0e7a16241ee400583ae116433683c1043e10ac33485bf007e18dc28286650cba0efc77f8053022e103464c800502060e3c1be80970be202cc12783b7022a05cc03c83e100720dbc47a8d0501be041c0c181f900b210ec05f86a307ee22a434f868f0099016603c82a50d4622a434c869f0d261a3c02c42a5917a22ca081c117043e0f042e281e311e2040c083831f048a169c2a241038782087c251836106e6040c15785670a45001628281d7077e045c336821f007e014c32e8637054a001404bc097087a10d421d871f0c0d025e47883b8800b00fc28281d7077e103433683c1022e0b1c0b9821f00a6116418981971dfe197418782a7054a199421586690b7e18dc2e281e311e210dc2d3858b07aa0d7404b800488c30f641048552877f11641df866501f624721f6c83309a90efe336806f894634c43d2405980de013602c88d5132d004e65f85bf06be01cc32f8013002201340c188311a0a0f720f2c5bf0c6e23dc68880730aea004c4188d2b03c90d7e33385f50c6e32fc7be85771a21036606c83ec817f01e405088d916da0d7c0cf86950cfe01bc34d89eb143602fc4fa43bd957604fc51243b79b6e0f5c73e8c450ae2000434e832d0776078a1dace7d0b7e0f8c67f8f5487470df42d083bc871b3bf464c43898a661d821c2c2f50e0e204418f435f96da255446c434597722cf40958ac8864b07fc51243118ae216041db428382b2290c55142818ae216041df41e983d209e20f5c37f10ee12120f4c7ad04e9078e25984da83b724cc13c41d78cda126a0ddc6ff04ca097c5bd41b785fe199a01fc66d007d06660808de482bf094413d411b96ce2de40a18aba81f3034455440d9910202f201fc03f093502f6474812b023e2c5203ac19f033a06645bd403f8b8a0364294843f087a10d401f821f078201d407c8de1099602f430181b7066a045a05ec0d90a52087c01f80f91bc2132c1d185a500ea10f405e83050236196c0af411b808610fc294863718be07a408d8345110502f62df80d90a52087c01f80f91bc2132c1d185a500ea10f431b83b5017a075c32f81ba81f3171474b80f8836f17d4301863704f2227c2ab40f98b7e06dc06c80f909ae00fc1d180750a520f042e2843d087e10d42b98637076a07a40eb81e30bf2197c13e8f4703b5078e2e2866706120c141af8cfe836f036401f80f90746018429483c1043e10ec21a843d0c6e19743308607076a06dc0f181071bee0d8424241e3807e075c33281db80ea06ee22c831e81f301d406c8529087a10d401f8637037617d476484db0a0a03e20ddc03f01b214a410f8065008e10d40dd84c508c106ee01f80d90a52087c0328047037618dc330858b0b460e2203ac0d90a52087c21e843f007e10ac0ed81eb062a0bfc18782c903c6010c6f0838f0746132c08d80ad0aba028414085790bea199c74f8074850318dc622865b0b15078e06c85290b8a0c3c17f8315087610f401f81eb03b6078c21f84350ae610ac140838f07460a0c2bc85f500023b3c42a855d0cce000c74f838501d21c9c1ab88e6850718dc2df858a85030364294864b007e087c21a84db00ca0e3428284c482bf18dc2df80bc81f3136c26286430aea16240238c9f1c7e0194016889e817b317c5684075803a00041ab895f12960a0c463403f81b210f429486370b8a1e9429e8625050203e470b803f188a0c1c03a85a50d5901d63128324807f1e9407c8e17050203642948d31094603ec06f8e09043e10d421e8c4d0b72189429e843b087e10ac0e486370b8a16ac1c785a51ab60c1c68881ed007e057c2a6834f0036027c0aa815910b622dc03a80bd0d3e1a3c02e83108b570a0406c87a50a5203e470b84350cd2136c1838905098903e606c87a50b5614a431286690cca03e22d5c43b0b4a23141dd83c91a5d118633484da8503036429487a50c960bfc70b843b1a5e0f241ea82810c4a03e21e0c0351c290e2628284da870b000445888ab01de0d5a134c56f0afe15e443481f081f3395426d40d98cda16fc06c826901f204043b084a306de20c41e083de81f309a406c85c50712) (q (ReplayFast.packedGroup 6 0x17e37e81e110960a4a017c02f197205f4293802f181602d42ca8cb902fa16d42dc866f0faa05c4737869305d61dcc2b381bf046a059c10c85f9063e0f640d2805e82e3042c17983070ee605c4330876d0aa607445e5417d805e302c05a8595096206ec337817d0fa906ee2b382f3046a35fc2f88e8f063d05f63b987d702e3165427085b102e20bc4349417185ba3e8432b40b587f600bc605810f0c7202d43a0838709a502d60178c0b07a2059c1e48401096212ec27080b5021e044433787730faa1f5c2d881711cde006c19f832a82e30b7432b844b0f4d02d61fd802f1ad60f440b383c9080a10042da8695016a1f5a0b3c1bf05e605f205ac5d10ee616c460584e10832043c7d28e690812113430486210ca21d4433c808999c21e6a017c66f005e16e404484bf02cd022601780890b2a12ec31c84a50375022601780890cde16e442c82fb0d260bc43b94089805e08f42da8b98805f0fec01783871eb6130c1e88471002500be31c83870b6a10146f0802f0bd6022477e84bd0ba2134c21389350379022633783d1196a1f543b48ae7057e1e42017c4051bc216d41c3802f0c7202d40448efd097a175c2e884d30c0a17dc21386b5126a13fc1384089816a10146f084010b6a0e1c0178639002e05c40448f3d014e14bc2ea8f868113005c2e884d3126a13fc04441718b3e08f43568719126a029c0b881db052200da05ac2390ba202d211cc02f0a36138433787d5067208e42258da28a37167c11e84051bc21ab400a871902ee06ac17d8e68871709dc71e86050716130a25fc5b5070e167c39c444b8ea219e42f143398cc21f745f4402f889600bc0ddc5b90cde059e3ea80d90f2100be1fd802e81b30afc3b4402f805e12fa027c2bf05821dda017c51b0b2a12ec22586390b6a00bc11a85d301b100be225851b005e16d420c866f0d2a16e40b3804f0d26044c053844d02ae1e4417487dc82cf0c140b38d3902ae06ea0b3c0170b6a0ce4346803502ce005405980a702ea09ec0dd46958cde1f5206cc9350b163f0c7c3402f802e16d42ca84bb0cde00bc69c81570faa06ec2dc402f867200f401780d88a37175c25f844b1ad6146c2db86390802005c6b780a70ba23e1a28dc4190d2a055c69c844d06e2031c25d86390b6a101428d852e8d2b12ec31c85b50802005c2978c571add14be18f85d109a614bc49a8fc28437086c17d469397ea2fc42898b66837706ec3c041d98c7212f42ca857d03b2380a225c23d0b3e18e42da84bf002e3e1c053844b08421a3674d85d88a5f16d4297467f814e059e01e816702263a6c02484f68cfb11d41e88bf08cc31ac4416848b106d197e1c384c28c232fa45ae850f17d916e65f48b5d0a262f922cac5b90b2a143c2888c008b732dd45bc850d16e5102662a8c650a9206942d9862a880f102420380368b57144c4f045959806144c60244bf88320a9425f41d983b224122b9c0a71f0d155e31c8cc6816b18e41c38f5b0b6a12f405a8f868aa7278c6768b28864b11d41928b668a8b289c09f8abc89a7173426945338b3e32b2296c51117f114a6000854306ae246a1a4c34903d5146e14780368a3301840f544d589aa07ec0ff8a0a89ab283c0fe8b0e89a717442c544a3827204fc554411d9f9e047405688e088f70dd42ec43ed87da244a23ac4750252049c525447595de04b4502445d95ee04a45f9443d810a01fc4ea443b86c6000221bc2490a5910d652b8121165510862ce8f7484731de43c4876f0b2a08e2207c0111f2110362c8867c86c337bc1b08afd024e295a1fbc501022d056609d8a1c82ab05640aa8801025623b21f9ce4d09b10f5e21d842087ab0df47d4437386e6243c46b813d12010efe0568db88773203c3e384f30f6d0ede6d287a4876b27ec7a44159821605621d9c6e718410e2629983b2870b0054684418189ce06021bccaef164604dc5fc437386e6049409888e286e7259409188f285172b2c14589f70252285a14dc2e905350d86095812f14090d7e092812f14250a6e308829a86bb16041f9433791b601d2152c509070e3c9a141cd371bb2318c71e426997e617245e0425984ea061413c4245952a2a3c12e8a7c841f3c241a788ea841316a431087290b9505ee0f4817a840f30d46a382b280b3081c02c812502562aa2103cb09157604dc5bc41e5936a26ac09b89ca83af024c69041bb85821f7a0b9c4190989058e3f98d108237046c45340bf817e228a08dc8af1e6e2b4a05ec0bd1569040e2a4811681f3146c47f40d181a21bfa044c93304f9020e2bf856f03e209a4788407d8106022403e899c81bf095400d40d99a420f82068c1bb1502097453b40c19112222a05fc0851129025e2d281f280f315bc7d9407189a61172037c3d7041d018e1ba840e809b0134090811f13ed013650b8133155900fe20a8062802703e4068851919f900162e2803f0b7e075c336821f078211640028375081e128c1be8107009a345c0098117081a326417a83851c2e0c4c1538d2b030e0de478e807307cd004e00285bf00de197c00983cd0049004e03782f7060e00fc3368459009a00141ba84a3020e004c07d8389078207a40aa889d16aa216c141825f0fb501be2e2803f0cda075c22c804d000a0dd425181070026087c20780fb07120f042df8667063e17e42fb824504f202dc60a80a5079a) (ReplayFast.packedGroup 6 0x422017c0b5005e059c5a845b3879216ca119c0a70da506d62cf8233036a3e2a28cc4db0a3213621dbc82507d61f0a002c3b70009172e26c84db0b933dac2228c8487530ea479840d5882e118c2f3847e819b035420b80cc8aeb105c241450d96b614342ba45b98842136a25dc2ff097516ae31d8f6e8b4317145b5822f11f623e426943818b020e021e1c3c308fd11a62118257016d118e2f485ef0901077654d81dd18090da6234846286cf0d9c1b4836317f5163e3578ca6816b03c405a458d8d0e29e412e8a8a8afb3b242be40d59cfe3a0c24040cf892a31ea066c0cf019a371406a449186ca1242286c50f0a1a2d622bec1b90b46226c482858a889b106422643a1889a0e84227457597ce144c5af45658cd61f3a2a9c313177d14be0d48742847708ec40945278306153a16dc1f105b50e6e3908dd70735146e6a08d4b0a91137606280b6898718542668d3888e317d423841f59b3607d46a68dec85a30b446e144c185a2202a25fc74d0e9638ea0b9cbd5097e2bc2023cd171bc201940238172897f0a145d041ff83fe08045cd44bb856e0b6a1c0c6390aea15f41c08f22864b2c0c09b8ab0831f063c1928b6889730cec5828143153912962f68601173e0002251c001065a1c7a23acb5314e6098459b44718bda180c300878a86530ca440e44618bae21d2099c46114962bbc0998b2288c3128c50981351409112e73287fa881310241e78135140d109e0da8e8c86e3066c35942d985b2109c5b2432786e20c9a213c2d9160e04e4511440982720f3a0c7c325031d0f3e5268b2502662bc21decb2b15fa04d41bc438b8716048c3fc438b964a04b450a4325864a0e2a1d7c23515c10e2e4728aab02622a9219fc5770afe176219dc137027a2aca194c48b10310c96091811f15e10b6616c8b210242292216cc123025a2842073c88f13e100963e180250c0617b430085fb0bea1e2c073898c85ab2f641428ba2837706ec3e24283837230aa138c9cb110e268a137ca4d15e2049c5b44025804a1f0a12cc475077a3db211cc85d063d08a63e2833b0ec908262e9831e83b30e9c64341bb8ef60b043b240e78d761e9a05ac0e7016903e604c81d91aa102d60798aae805f03bc0718ada804b009407c80b5005e0c1c0be87f71656048c5bc402f81f202d401281bb1ca21fdc73b8611005e2cac5bc899515362f642b2869f0d1e04841148a571c5a27920eccd47075d06ee05a80f900b1063e5858135157903e665a80f8830b10042028c6481f3009405a882b15fa2de407c812902f903e62ca882f06c102d6012850880bf171433a402f979a2f2c2878b44804b009411c81d9185a03e4605802f0c72017c2dc818506320c146e68693031e0b54436856f0aea1f3c26185f7016a09c20c7ce5f067e1e6c1f58769039a2e4a0c2c5b903b230b46058639031e055c16a8259071615bc2ba8185098617dc137863300660ca40dd418f884e0cfc0c785a90eaa1d4437986cb0f363ee4111831f05ba1b720eccfbd1e4d017e616805e837b1e4c3c182bb0ed5017e1c384c109861bf41e8805e81f3009411c880b0bde197a02fcef50025009607c8025060a1a4c17787d6804b076411c80f9005e18e41c380251f26301c25e85ef0c0a17dc326856f00be09c43e780b58c661e92012cf1f07d220241e8802505aa0c641828e81067219f41458bdf0ed207444e0402587a2202425c8c5719620c6418283e9079e1f3c1e480b51d0219342f48024816b02d40de84750c31076611c80f91016168c2f785f106320c140ec8335097608243498fa305c9082607c82390632168c40585ef03b217a401783cf079206ee01287ce82fb05f45fc40f9805e08e407c859509760a0c104831f15ca0c9416c87170222043c737801b0d26165419e8d190b8617e47ab81bb08c221ca19ec3390d250c962d08f6485b300bc11c80f90506082418f82230d2616e416c8017064a10247bb833d08961ea439884dd0f39112e2d4818f0eaa1e1c3798fb8884f1e543b682bb0f0910260ab879110361da216cc2d90b290cfe3bf878e84130b74183833f05e6165427085b90f9e1f5c3b483990ea21b2c2048f7719da0822204c1570db90cfe1838dcd0ee60cfc3e742d9897238446078615196219fc69c428381f208e4017880b0fea17c4141831f1b3608c4172869285070b6475a880b0bd20c1c6e687cf0b921e94784827f0fd21e0207cc0f9063e00bc11183e90f9e163c3eb85a90e22063e7ea87b281f300bc1c38239031e0a0c179871705ba0e1c1f480f9097a17bc326858d09da1dcc2d884090cad03e6179871705ba0e1c1f4863909c212e41e78cd30b1a191c07c861b0caa10263aa86f30ee616c43e785cb067f08943b442839016168c2f78c5f060e0f3c0ec418f805e0e1c11c833f1e3e0e1c17d87cf0fae1da414184ed0c2212f43d28307031e17dc2de863285070bec16e84e107921f3c3eb83990ea21e9436582830db90cfe40585a30bde0c1c0ec83cf1b2a0bea19cc2eb0ee50c963c782e30fa50bc6690836085cb1e4417282e90ee90a4e04c8de0847300bc33a41bb84461654270882507d606ea104cdcd041207442d589c88413278c0e88bc9168506f633e8b648377163c10441a5825204b450140b5816a0c94145417d97ea143c5b3417181e621fa0b3c0e5157102d63f7848b0fe1))) (q (ReplayFast.packedGroup 6 0x33741838235047a08a43f5895280830c4c014cec90051009e01380090d6217d430086111db60dbc77484868053009c358802901fa320c01380290082002435885790b02180430185710a82128c2ec84db098a35cc7e4804702ea030418d8276808f0b4c4864029805219ac74b4029804e00a476086b10ae201042c1808b03e60c7c63180090cea01ec2e585830af21604300804680f7009c00486b10b06180c03d82b4805301042c18571011607cc01380090d6217d42bc860300521a0c33f81110cce0bd4182822904ee3a0c05b41118ae2002434180270d6215e433a85d906161f0c05bc0010a1e30fa045c02700121ac42fa85790ae2150406085d906160c3c135808b04e603340bc86a1087602da045c0270d62002406082ff0082000419688630b96160430084c5102e1a0c0978131112501ee08885ca808f131440b821a80831ac40138ed50d62009c30185ed0c0200242fa8e870c860ff40208ebd0f85009e023831d1d9201ec2c18571011607cc01381ba81d70c24157408b808e002435885f50af215c402085d910fa19d203dc315008f01ec023860301d634cc13c808a81d70c6402340e38bea15e4063cd610ce901ee18980478002160c2b880c7008e07cc0138029116a19fc0e68363004601ec2a185c5114a03a475640478c06031c075827901c6009c764827f00121ac42bc85710082176433a855f008d03ae00486b10bea15e42b88ec90082176433a83050ccd038e06385790b0615c40f7822b1dc1031e2bc86b10012192c0608583018e19ac17f868d034208643eb833912c613b43e140c78c9615c42bc86b1001203042ec80410b06180c0f8830f04f60b6c25d81110b7103062fa8579036e19d2020c0990081011e771835c8083002435883ad0c9a011c26d400980120c7400480eb1d92038c02080090d62000419685410306056c21f80c11b06077c0d384a309be37540638d0710820f641bb40c18b06180c15a82771d2e08f406080290d0e1a02060ce7f0181056e18c800881d7175c74b40e38012010407183191a65038e301827d0632022e456878080830c4c004cec900121ac402080fd19061aca03dc53d19ce1f8a020c0090d6215e42b880410c223b6c1fe850308f619d2020c0e300121ac42bc85710a82079c0b3826b0b8a17641e486e5008208ac323807b02ea318c0c68e690cd6022c0ad80eb03c5056e2c18603056a0bea045c1f9045a361c403893080f7065445a86a30cfd01062b885790bb21714000832d0b02160c29e81c9121a07bc7668e87075a01040da808b047e23e4446807b0b41022e29e818d02b6022a11fcead11ba048444841e781c600242c185711d8207bc359822b037722d433f81cd0ed1060e3588e870946078a071c0090d6215e42b88e9701c611ec76d40e38d62002474b85c50af215c42ec83c90dca0c3c13580b70456038c32f80eb8b923d02071c64704d61b942c186030976096c13981950cf902de17f830f0ae215e42ec85c500020cb42c0858303920b4c73f8337003a1684117893902522302004cec90842002435885f50af218042b88e9708f638240c185d8804f180c2a086b502f10026210843b0012122435885790c0615c42a080b704f2059c19b85d90b56009c0bc8177121a0f041d6850109b502de3588421001210ec24485790ae2041c74b847b0b56312475f80270c663ac40d4823e804f00742b885790bb20fa42e284e10b06180c13e81ef0d2a00a445a80e30cfe08b40dd839f004d00262108e9f08761ac4000853d061e02dc32f8f411e060e3c215801d0ad6079c6238ebf1a4a0d5c004894b01d622c20f3c56b003a065429440b78d62108418785f50af2180430185fb0ae217b405b8e970bb216ac0f383d11a1902de35884211d3e122427085790c02160c301857104f612ec0f88e970bb216ac1f4864d075a02dc26d83490a0a1a643eb43498d6215e42c185710a8207c428c83490765059e0b3867488433b2425286b109be108474b42db8b06180c2b882da8d6b18cc13c46b38af215c477040338066304a358c6731d2d1a0e0008543124510fe21f81010c061504741827703be069c3418ec90946137a355c90b0d8a2542351c22f039b07340e8887081c703a407188a085b709ec16d469d84e605e234cc6950a7a33443e087af0f96145430f860b1a7d1a563a887570cf219ec28a8f7283cf079c115468d8bea18042fd85410bda217c44f46879cfe3bbc08f88c90a262332014c02900011a06000832d0b0215c41dd8799045221e233fc0010a86245a323c00311f2020443746338a822f8a0cac633176e065448a426b8c8e09ac484467d8d021b1c146893117de08ba330c993130a1444485465f8c96078a060ce7d0181195e18a82788c9b3b243b8464781e603c447e4633976e24c2088c5810a8214fc08886be8c330f4412c45ab8af215c42d5456b8ad623f407288be8ad7038c07788c28307026c2b583c90d86120a0afc6af02be060a22dcbc508b62b3a2f3c73b0bcd15ce2bf85870aee15ca0e3c4ff02be071a308c43f0935182622283a509bd17a607785e88b57119c2d545ef82ee07b22f4c0e501e62ae22f3ccc50a1116ae23d887a873b0eac1ce85aa878b0f1426945d58baa179c4028ab08bcf04a40918aa28bab2d5c56f811f1635059e332831e821316747b240b58932) (q (ReplayFast.packedGroup 6 0x71c10242cf849e185433882cb0cd20e0c2608309060a009413b83c11df205d20e3c6710f860b2c708866f0e2e071c3dd4237849e0b2c13c8f9d059d071e6bf824f1df21c4c30d84e5046e11840858f391b0a0ad4182857f038a071c0628551069e006a11bc4e50e1e1d5c39287ce840b093c0da8331060a0d72101c2ab0ad2219c016890683eb168c1658e1103ea0b4401682370ad101860308e38835f16ec7f241638126058a0bfc6c90d7216d430e85ad035e0bb40bf854b040a080c1a0806d044613dc2ec44738cda1f5c23986710faa183433984af0f9d11ce24a87a6887b10f45a38081139511c62bf85770126079a1b5c2f31afe08c41b581f3071111be2378bf70a262fca237c50f0c5911b65f8852d16cd0c460ab86370c4e0c4410784d888c33a8c256837b0f2d115e17f8278887f04fc555443b8c5608b221cc12b14390a961e282a48863329c28440df8166037c089442f943e04bc09589fe884f2c04469812b023e2c6204cc2870f91019e04c8066838f15640e3440d86fa1032210cbb9176a143c59e440d8b4a06da14cc1b1057e12fc14c44098f763a8c3d943fd97f22e8c0fd8bcc87ab1cf41d283d487e3139c39a43e9849a188441041c189ca1c343aa81c1095103be5b78a4f024e2bca042c0ef010a1c721e5c13d026e2b7a070c8b301c21272185c5c30dc5012e025830a8793023c76943c58cde369474a43b395d2047c5af41a182aa361c0d0439d9bb612021b8c37108da35da1c8c0f70717361c06b825304f10e260f6889b084d0e160568d5c8207040c7e44169896605a21bbc6211b1907c61d081f08367139c12681b30da21774273810d0e6a2f6c39f86cf18fa1c3c2b18cd486e30834640436f86ea379a1b4c9cb1372048c4ef42e9803a14ea109c4ed05d20af4109851f0e7e1d4460e435784a20d5a1aec605087209e20dec6210c461ed2027c04f037906860d08a7513d604ec53241a1834227c40908a66834304bc09289e8831f16d41f1409d9a560682020c18f013a01020ddc59f03750d5e0b78276803b19c400e40098012226a0eac3cb03a90006000839c86ab00041e243498002179a19dc0010ae50cde00083688663000428d41d98002076207cc00101f10cb600084d2865300042ab4325800214ca190c0011f0d0476000811c82c700040b141038002040a037c00100dd0c5e0008e30862300043cf430b800211e20eac00103a90b6e00086908527000425042838002363a140c001192109ce0008e4684d70004629426380020e1211fc001126908be000872a845b00042a4422b800237fa114c0011889086e0008472841f00046d3420d800238ba0f9c0011c5907c60008e0c83cf000468840ab800202aa0efc0010e590736000846e8377000462f41b78002162a0dac0010c0d007600e84c9036a1ef433684c909a21e8430686730f7212bc3df41b58cda1f5400e84d10f4e1f5c3108452834f19cc3e741a1870e3c3a0cac2c70ab106360968ad6816f166c2cc875c809f013c3ad82bd0eb10076339801c800f167c0dc8006803b1f3c05b87d5098e1eec33687d709e61e6c00e87d6819b17c42fc80cd1a01060e279840c82d3029c6db4167800218ec2a48c7081cf039c7a2415b82b21ed427887be82b313cc27a87aa816f1f3c05b843082230b8c3c840b78faa02dc082c73f18220bbc73040ed81da3d34097812b140503b66af8b7681c70b1c127826304f206a418283351cde05d2063c325024a04ac55140c199360bfc67d4041831e010425c88e5154902de63f860d0f4d027609884b88117022c04e813d02620514504409d81160e2c5858139144d022e045809d02b22c1204ec125025e283a045c38b16d1020e170879480f7083417d406382161022023cf9f062d0106092833a80530274230402789d63292011c2c90505007664788030e4900262bd8082800f18ec37d40038bf2083a000c0030002041435885790ae20c7474b8c830bb10006004898d0bf611c400180011d6e3b4412d801d02e2001a000c009000226342fd8471117210bc3d3400786362542001c0270d620024000832d121600a421588f100060e3c18882810ec23a1c477835508aa002400080070db625ea001c009004e242c020838900f6002444280410002009c01488f106c6242c00186b10a82250c01180471d822544077808b005a018c2e2822f06e2072434e895a8117002447885710a8214fc0bb8175018a09cc71c407b80120a4c78d80ec808f0024000832d10a501060138029085600244c2890b0d6200043e186611d3e25ec020839108ae2212020c001064200244c28363000614f441283310d2e1bbc1f840298012009c3588001065a35646bd87a7008200dc1ba831100510106004853d0a82041c07d8951119e0a140b4402980020cbc3cd402780020024013838f0d6217ec23887c31d4e242c4c6800301e2143c4c983c912f600a4245842f117217ec00484711da23aac3d94029801200043d183570bae06744a14027804e000419780090bf611c43d3402780121ac42fd84710f863a9c485898d0a1e264c1e4800300020d8c2fa8601004e206419485d7085e120c4a188b90a86067461e892104b63b0435540278a7a20946738822801300a418e8ec90052002435885f50af2009c2eb80c6804f0104013802900121ac475e80e30cd6) (ReplayFast.packedGroup 6 0x308426c8ef300cd038e0df828100a619bc15680c301ae30841fd806789b6004a029c0c30376102c2038d85182606fc14081b9038a11540838c8303f619bc07180671e7a09b421580bf0516067412c860903c603b419c805304de150c3428b3283f7320c73441bb818600b448c8e0082db07fc51681fb146d030e14880c282bb18ec14180f5838a006a061c107049e18ec2ac827701ea030c0b6815d03530cb41aa83c282db17340188cab037605d2083c375049e05b413c810704fa06a419b416d86ea04040b68337880a00da0b6c24f0202055c31d816d0b1207140e1833706de03142218484866f0dd419b8df482db093c15a80a70c760a3c13b832d02da014464e811486770404012408385de020a178c41705b50b566c38d6c85530dec1f5839303810a9626682a51e2d040e0818143028a04f44f9426589aa2c4a0b5c849170a09945e940eb951229fc0fe89ee81bf0ccc2688450812b06e4154816f012a06e478a82d5006205ac3be816f1e76010c04a81b905e2326406f80ea85e30e041bb8c1885ab05bc04a81b91e2a0c246a68ded1aa50aa618482b284ff0b5457e41d7805a17ba0e5c0ed02e22d520b7c1ed05e20d042ac833b037209fc2fc82af056a226c482816f014e35fc0e58f8105520c241b641cb8092075c0e5801b1f8a0f721b6c675003a361c1b041cb8092075c0e5801a85e306e413f85f9055e159c15a85f706763e04154890503da0d7418484bd06da3be43148177196a00b4178427f913607b41b6854f04fe35fc357437798121afc25a8efc86db06e47c08e9486bb007433a4341837207b47508305055d0cee44d82f50675039e7a2888f13ce04ac073433b9ef6354a195cc5718aa02a605482b085970acc4068864858739bc207429d8932125c67141db82ba13fc00d81db014e2032119c46f16ca20a45b441098daa0b0a029caeb148a049c5b0401f8ed21eec00f8c0d06220fec0848ae50c720cfc117401f8f76308c3dd801f00a60caa10fc3091cdd07663c882bf0fa9014e3dd8d170a021eec14e8311003e0b2c1a082ff1bfa0c5430a8c0d1a2e07642268eff043e014c30c83a283b3303468b8639171a0cec11984c303b20e8a1a0c01f06810b2e16583418fae0ae468b84e10b52188424f87d4853b1eec00f8d1706221f4c61287b10c3e0d0415c829d0f1e0b2c3e8859b0fa613843058c88853b1f4c606810b1a2e138414e43418f76007c195ce110ce90c4626587bb06220d043eb431183620a541ae886b065613443e184cb09ae0c4417a880d021631e4204435d86821f5c0d882f50ed20d7479587b286bb0cac3c0829f983e1cfc3078631082a1cba0d8c4d70faa1e4426887690f8606c415f84e7021a19140c0829f0e1e177c3a48596868f1cfc3a7818086831da4195859b09a2132c17787c30f76182c1bb432b89ae1f52171c2e3049a18841cd43218ac21f0a176c66d0f85079e2da81e685a32e845e081fd14990b3e212832a83b30df40ec42c58d7a0c82037c3db00dd0aa631d857c851b00747a041e3803a078a140c58708e101be048806e84c732ac1a34239801e098a103c3850471032e2f880ca80b7016c10342398562095c6ae42378b1a1f8206cc0d90fa904d611b8ae9163a04d45f0423787962c6c0a18aa28407035c06d8423015e0b6a0fbc3d302c507d62f985fd0901071e04780fd101a032400782571b5e01ca0dac01d0f8506be2e286fc833f067c0d7812b025e26bc0f989fc835f09bc0f989de833f2da455989c1028207cc50e41799ae632ec07b81f682970f3c081c103027604dc4fe4103941e050455240ab882e111c6c380ab073901a62df8280809b0ccc66f4045808a1e9c02686710f850136026871700d216a40228669101e1e0430987bb082620e2026cd7f0e2e01a4177824f059618d40a585db021638ac6c28f39056a08dc2bb857f060e0c141848d8704ee05d401681e7020601343b98225112d040e022850b05961c5c6bf82ef0296176c0858e2b1e72093c6c2830504ee05d46bd82371b0e0c2415a857f0aee1c4c334825b052a10c4081414b8e2e01a4334880f0ada1d4c37c82cb0aaa009c427883b0cb20c140348d7f0e2e19a4407856d0aaa213c3a986f9004e20ec12782cb0b1e09da081c63d0c6a05542138163033e17a4286828d058a1a24360404580d21c5c0818045059638443dd88250b520dec27785551085040e02287170c4211541658e110ce210ac33480690b521f0c40786510eae19ec3e1855d076e156c28b8515029605346d640698cde1f3a022cda5059618543388669008a303c2b7806908ca38ac6178cc30bf20c2401283c10a4d01a608586690ce220ac38b82cb1c221f0c3dd8da30ea23284230404585963be402281af059601146a481c71df2192430a8635040606d4154825717d501160e386490596185431a8c99020601141838203055606d4114836d0d5a01a2081c5670b7a08fc06f40458e2e19a43388509059638440fa80451df205e441586150cde0b4415785f90c0a0b3c0b38c57020608e20d7c2cb05620acc2fc8257038a06bc00d42d185963be40fa81790ce21c5c33485091bbe029c167c2ef0dbd080e2fc82cb1df219247088307060a01a40dc87370ece080c15a40698cd219c4284882b05963be4708817900d2081640f8768838f18541658635059e)))) (q (q (ReplayFast.packedGroup 6 0x26417d800b05720c1400680719b0e15643c082c10251003604c85c501da142c182800b001a2cec55680e50242148428e8b4116860d940438ee300e2034c142849116721c0c3578dfb16590486556811b1dc6021e4de81d3165a1abc1428b38801b3cd418280990b8a03b4290851d005e00345e38acf024e28cc1ec84fd08b61eca006c0990b8a03b428e8bcb01321714076850b010e053c35487010922034c5d78ac6801702640b981c90b8a048417f800d01da148428e8525060a0c1c2858bb3176a2e940058b3d010e03cc0a786a90e02124422a80dd01a62b22090c5c50aa603b45d6885d063a0484570804f0baa13f406d412196ae28fc382812118262c6a0b9c2ef05d61ffa006c2ff06120c1c59e834517720034246812f145d05962e2801e824b0b0415d8124813305cc3b9822502ca189414a81c3013105960b9877302ca19b43e18e55025204fc3dd417382ca3cac3c887b3000239540b9880d066210a411641738f0204a414f87ba82cb18dc17a83070cda199418482ff0f861dcc3c88129044a0afc180878108420d14083c15706e1027e28288271fc102760008d90811b0cbc329839502ca3da201ac25304a224cc19181ea8033347c7e38d1c800319b43e181db0c4e000432e8019196a13ac731401985ea197400085f903b6189479982b10e16062c189877309d60ff2000c65d0bf20bd40f280011e6633ec18a80930032041c04540198bf20adc7998cff0b1215dc31286271dc60f541dd400183ca0bd433585f903c6076c31286270c6e0a9c18a830f006a1704189821d0432000404683c1030e006404e8d28811b32d40464001854e000404f822a806b189c65a82f503b6189432d803509d60ce40b940358312062c01a802d00320044694807306a612dc1f341e585ea17e40ed86270ace35f427580d306722bc2046c23300ba02320f1c2f51b35076e31387b283b3094c26e4141828210e2009cd870025072e07e8e59012503be21780ee818f031c1d98b1c803f007c1ae41c3803e07620e0c01f07e5036600f80d88377007c22041a5803e078a0b4c01f1ea1053600f88568253007c3ea4125803e205208fc01f0ed503f600f84d881c3007c3ec40b3803e137a04fc01f0b4d024e00f84da808b079404981250089024e4d9811f137102060408cf880ff095c00d406d96ae144c5ee404f813e0104027806d1e56011a036c01f06e6022c0f9809306d2027c0278d8502ae096c0208d8701062da45928a9900fe342c074869f0d361a3c3538edf0392011c0a783711842142c036817c8127027c027815706e6022c0208d870166011c1b88c2107720ba404983cd07fe31a413e852f04f1027e04f80e1026204f458140e196ae049458d40b39e5619b43d984eb0f85013e1b9808b03e602cc00f8cc3009e08c41c440b38116007c33b87fb0881027e5f08b1d02462d7a03bc01f1a1e078c14683110372007435e837d03760c9433a405d8f8601dc00f8129026205340a486bd01c211740f989b115ea05a40f1828d096622641c7842b062236dc0e4809f00ba36c470f4077803e04a4098851315f6069457c8d0f03c60a3425983111b6e02cc6cd405781fa0cea01dc03b00ee1a2c02b405f803e017a013cfdb0e8a1be4013416b82d609120dec5cf0ba608fa0ddc5bf081906c627584e7107506a63e180a5096608ca07ac70b01ea0ada044c60f0111030e0618264827f043427383f10e7e31fc2ee85df0e4612aa001c0030a9903c60788aaf143204fc5a5419d863a02520c6c01d1e01061664d82fd19f505b600e8c2481c7038c289851114a9058e0ab81ac829704343d0414782da0b42031c063029610fc50a41118b82322a083c2810b7e3df2078c8d1024e0632076c01f0ce9038e529850f14a1031600f806d89b60c4426c4045825626a200fc6690fae007c31780450cde1f3c33887c30cd21da43fa87a7078a06f43d98fd510a210443a9879b099e1e041248cf0803f0114337801f06a23a5200fc7b30cde1f3c33887c31faa1d5c35287510d961d4c37c87550de613a40e485a9008a129c33482ef01a6009c3d3801f054a1e6c0858fb90542051c11182250f2201b41858772808b1c5c06280450221031633487d7008a03143dd86710f86038c16b87910f36384427d40e38ce21f0c07185db021a1e42071c66f0f9e19c43e184e507321d4436587a70dba1e6c0d88dfc818b19bc3e785a90ce21f0c2c983eb0f76139437082a906f6179437486ed06c613bc0e083970a2a30a4379807f01e23ee40ce8dac8187135458682011419019e51e89f104c228aa029c25f1cfe2a6201bc63b078e024c13981e6804319ac010824f1afe173401b8309063635346358d850ab209dc0e28e7b03b60cc4357862b069e154201bc6730ba2175c2e6866f0cd60084083825b0c76009402985591cd2058c73b8067006e136c41583ad087a072a033c0531cd219ac0838673004200942e885cd00ce030425b8cd280cf35fc127805304ee1abc3358021096216cc21d4053849e0cd4182828f1cde05d40c2827c806f100c2844021849e008415a80c3020e18ec60981a88043175c02983090ce606e412780c30386014c01b8067005a008407140678372093c0e18337006f00d40ba8714804315fc31d81b901f206fc33782ad050216240618037051e15646c380c50042) (q (ReplayFast.packedGroup 6 0x38627087c30f22003428381011eb203843df8645068e1cca080c24b042605a414d40ff82da0032019c03307f2017a000c5c5000101c603887ce804300843e74037806e1f3a07dc1e70f9d03c60bf87ce805300a43e740ed831e1f3a003c0070f9d03ae1a487ce81c70cfc3e7402380461f3a06fcef30f9d037619687ce81b30ca43e740cd98561f3a05dc5350f9d02d62f587ce815b0a0c3e740a98a561f3a052c26b0f9d027611787ce80d717443e740618b6e1f3a02ec59f0f9d00ce1fd87ce800b19ac000c0a5013a141404e866d009600047b3825705ea39940df85c1018a36dc216806b044202ec12c4001813a19b46bf85c105ea1f3c1898315000a0c3c16487c300d60d0c3c08e7500020f4401980c500c236dc349805d014e11d2019c5050139000600082f51caa0bd4164866d062a03141f68617006501fe12a807e814b007c3e7409181b603740158090800717e4001408d858e05ba025c63b009501de0a1814080df106c06f406d883a0762035c2f902210086163802080131814004405b819a112202bc4f30e120e7a025c2c906d500ce7cf8cb51e6500a633985d70f8608d4183831d006603ac11e8057018a18e4014804b1da200cc3e18313046a1dcc11e8241060e0c7405984b30b3a01bc16c831900b60b2c054405b8f220bac06c806c809700a411e823504860c1c18e805700ee031405980a50c721674025807280af00cc3e18235060e0c7419e4033805208d4183831d093600cc233850101fa096457083ec80670c1c01487c3062608f411a824104860c7402780b103322b840de82c3063207a43c08dc101ce05ac05680fb0de20314059801b06fe0232014c313063200cc1838029053a08f411a831d1cd219cc3e183390d263084062403380520ebc2da824104860c1c18e803300ae338c02d834d0632082405a80a7058a0b0c0ae405b863a0c1c1218241046a00a414e83af006615d42fc805b055e175c291405b80520a7418e8307048609041d7803307ee11fa02bc029053a0c741838243048208d41d7803308020d2c02d85230aea14042fc80fe806700cc05685b500d61d0c28084771cd208243f2886100ad01ae2da80ad0e8639a410483e30fce161465580579cde0472014c06b063a00343358057005203c407680e30ce60092071c23d060e39bc6e08781046a090c18e81b5034a1fec18c85d7017e046409680e281e308f40148ae506223212014c057001a08f418382b101da31ec188802881db0034183805700d608f47378dc1046a09047a380a9867202fa014c307001a0ac4159823d0aee015c11a8c7b01960074062803d00520a4a02bc00d060e015c05380a880af0c1c035800d065619cc3e182351cfe0c741048e690cd618ec11e80c90202015c062831101da03040378339035103b60d280eb867208ca035c23d04820c1c18c806b001a39bc127817504ed01ae0358319047a09041838e6f108e05d471e406b846a1dcc33987c3053a173c33585d7063208f4120830704461e4403580eb04f2057c09480d90bf2153c17182870f9903ae11a8773053a0c1c18e84450d260b9c3eb406b8f22055c696831100d61e6c17280d913b5039e1da8b5504be039a072c01d1815034e1278276817f08dc13a87808177068c05685f902c21b3442684e31a6d011e05f80f702a6023c18480bb008e2fe452b8139165502fe18480bb017e1f0c66b83bd09ce3cac27587aa817f02ec05f83bd18da0ee205fc00d0f8633ec3fb83bc8177070407e81850019025e66f8096813f02ec0b74071812601c408b4099811e3574048c00f00e502361eb82ce80cf171c075825f14762e740fe8baa8077019c01d883c8113065c1e880be810f15641818d8480e30ab4117406983da226c7384061809232da02dc4011fa1003600687b2808f011c509813d1495011e0a2813b1645009e0138b09144a04ec5bc402786be10d2006c027001900fe2d28d4500c2006a013c12905de13d430f8fa10ca900363eb856502521e4401f877300b60c043c0845501321da4169804705da034c17084eb004e1e9c2828af11a2e0c1c3cd800d15a5016e3c8803f0aca04a43b987bb027e0bb201fc12901a61e44170824d05ee19b403481170f8613ac22a87bb021a00fc02d8aa480d30bdc33687c309d6034c3c882e108aa14143fe809e80b70ae415e80470f0100361f58593003e016c111877302521e4416f824d0e361e04169806917b6042c04387470e7e1bac608800d036602343dd80710f4d021e6a7812880d304a43a6874b1a9d007e02d80870f021dcc094860f003e0e3c03487c301121cfc144874f0fae000417a8c351caa3cac08587bb03621182034c12901221dca00fc79b010e1e04094805b1c6a1cfc034801e812319b47ec87d6810f016c03ecd4d05ba355c3eb8e610ea219e40dc863b0252155410587c90d6e1e6a038c4191fc1016e3b4800b801608943b9401f9822003622f87d6801702642e2801f013205cc2e2800b0572003402d807d063201c404887fb038501c60e482b901ca1e040928e6f00e23704078825d010d03960e4885d05720e2c12c408796662b0c0938a2880fb003404c8173177d016e006800b057202640b981c90b8a0c7418d8ba701da14dc29c81510252070c02d8bbd17761fec160807d02e100361848307001901c615c8070801b) (ReplayFast.packedGroup 6 0x494062817c804b00140708157002200c41b84005802a00940888005002202447cf81bf0db10016002802d082e00540088d87005606fc17982b70116008c2f8846b089e31ec2e1809307620d62002c025024a00ac0628025002a1f0c19c8111004a001400a82ff00be11b40358036805b00940028015005603f41dc8b791656048c17f8bf8804b001414a8015002200c46c3802b009e0b741838025005a03f401383b903e62f345bc8a9b16562fb40b789e501d2028c0e8811f0ebe1d8c3b681090c4210da012c015002200ac7cf8d77056a00940dc80c4805b00540278305002a013c1838cc3000a00440188d870056065401d82b5005e001c02f8577005a03ec06280268077352400880311b0e00ac2f8825706e20b5402d809303960ccc04b8310805f005400880311b0e06540278307000a0ad4003805f0aee15fc432802f008a00dc07c8075103e1e0401d80d0808b00bc15a85890062001c07681f3040900560088015062a0c241034035858e021a00ac01101ee011c01880e102ae00542fb8417062d005601580110062011c07b81791ae632ec31f80e1006a0c7406d80d7002a02bc72d8187008a085c0a38772808b0c0c17e8390806b01140ab8d871056041c1ef8d6d089e035c10d8093001e00d2022c157040500c631d802b006223cc3c8803f821a1eea018c637005f00ac1dc4011808a00c418e8d73005e0044070806d00560c2418d8019011e0f24361827904ea31ec0658093066600fc0bd4045862a00c6017801101c201b4015804100620c1c02582ff02aa07cc05e8041008a1694482889b03ee0122025c155002217cc2fe87c301620f34243800c808b05540f98045018e07443b44049877601340db403181260162008c011000e00c201ec2ff056900c602c802b018900460088309005e010400c808f07921b0c23480d51b9203d2008c63b005600c46618011060e00f40aa81f302de031402c403d8062330c1848011809e006400887fa80630bfc18a8040805f00ac02380fd00b100ae0608387098a107c00640238c820adc00dc57f0b1206fc14083dc8033040c0314011801a00ac06d808f08b2026c3858133062a0ac415985f10bf2181412b85770afe16240e2816700360f8419180cb1aea02ca003c63b00221384092800500460064183816f03e6001c01781a700620efc03883608063006400884e1024a0014011830702de001c0dc80d9005f18ec0f9805f003a0d8465a816d077d001e31d801900221384092830702de07cc0118005037206840aa82b51c5602e47cf85f104ae19041b8800700be007417480cf0752019c1314007824a001a00cc0190047049400884e10339006600c804b000a049418f802900be007419c8c351b360044270838d00fe0144092804b005e08ec6908077063e18ec5778e7f196a381c05f864103aa0ba200cc04b186a049400884e1005e06e431d81e10632006418d8d2102de047402a4013870a3f1c6ae4011810a04940258053060e0044009803100fa008c27c8ef88063004c0298307024a0214017803d02de07b427c8ef902ee3a2c0258307024a00bc00e803118b6012201ec01300a6021401e80650612049401781b900d2308c37a406982da32d4092802f0f0213e4073406585560cd201ec05300260aac19a8125005e014c18380850096004c433801d0091004e0088053060e012c0028125010a00bc0dc80e5056a38ac2f8824704ae01fc011803d00d201bc03281e1002501be092802f037216946f681ee80d305343c0802d00620194064806f0fae069c310856d0ea633c43dd84130f4d00f609281b9056a095c715804b005e17bc0f6801d006206ac35780c90079008e017863b03e6075c039401180a60c1c0258125010a00bc0dc863b00220ad42fc806703e6008c03487a480cf012c0088307060a004e09281b9056a012c017863b003a17e42f8804903be004a024c781007a1abc0b54011801e00441838773024a00bc3c08049008600742f781ed006206ac35780c900cd014e0428c351b36014c00e80890092149412c84fd1969022612b84f90229014e6cd82570c0a04947378c35010a014c0c6811480a7012c19c812517c2366c12b8c35005e1e04024819d024209bc0298bd4810b0014042804b0ee502160fc802f0f0206e431d812500be017406c809d005202ec06680070126219c2b48f1b0d5e0784033407d854618ec0f9809e807b1e040338772805f3ce4017810f03720b34127863b066a0d5c03e805d015900be0dc82cd18d60c1c0028d7f049e3ce40e48ef919321c4c19a83090ab2361c0538867022a00fc011808d113600e402481a500be147429080890a1628d43b982270fca00bc01e836719ea02044df85af0336021468d899b03fa26ea090cd1d02420c14137412585a60b24070405580aa067a090c4930a89047603b8131028a27d208cca31027a2832088c2ff0115040618a8b0a81c31e443c081110252040407081a6822303842b241018f86084c3eb40e181c2040433687910f02092c0dd80830252183c2c887330dee1cfc7ac86211f05040607f80e182521e043c880e102020af42c8860f001a092c610810b01061bda080c7810f220c043b98b3f001903863e187810f2200340708129057a084c39983010e7e1dcc3a78c3b03021e343df40e18f221e0407082bd0251))) (q (q (ReplayFast.packedGroup 5 0x6c02f80130f22001c6bf87d702da04a427e800f0216002c0c187628027017c14a801309fa003a00dc01b01c200043eb401b82521e0400d81050e65006e07087810252001c00cc2c10ed100560038768802703fc08b4009822e0022008cf4304e204ac0978996801f00140d380090612004c004800f002204f409b8005002a14c4577401581c20c54012401380120c74002800f002204ec0c2866d002a30d400d81190032004c0df8773044a1db4279876280370054002800902a20c54225401180120c24002866d0036003c004801d17f204e40088a568037005400d80230269006e00480150032023c00780050572112c3c88297063a069c29c82688023006c041400f802a002400780190022071c002866d003a020c1bc4011804e003c0158005002a19b4004853700220c6c0ad8dc908c611fc1a6823901ea195c0704027802a003c00c80050cda00240a88149164a04042258082801f002400a800f01c20c54103400f801200446c3803502ae009c00280150cda0c7429b8dbd1aba003c057820d047218a4012830d024a09ec1338c47042e030c1728b2116262c3c58b8b1f141e26dc079819106b60fd2013c0150012006c0708023004b0c6c1c84023862a002200dc099037e004a00ac3090011004631b863b0012001400880150106238a00ac63b0f2218e401f40118c760034070831b0a6e0bf41c881f480130014004863b0bfe0dcc07082ff060a09e40068d8708e607d2004c005003a009c0048d87004900260048011000a11cc070816d02ae00746b6866d0fae04a43d3862108a61eea008c011001200541e68640802b0f34011801b00790046004800508e60ba2004c005002a00240028d7705d1002600480e1079a006c008802505e60242012c005002b007402c40119b660102004c0050012004429d800d049e005402081f70aee10ca00ac00d1afe0242008c00902ae0dc402c4009803a001600280e102ae00c4008802d041a009400a8d8700561f0c3c8800d001235b42ca8027005e0f3423e832700660ee459581dd029500ce2b281af01ad00be1e381f3001a03840ab820d1b0e00bc03c80df079a31a402f86671a3a115a017c3a703ee362c0194009801a1f0c0708157012603f40628417089e083c2d281cb07420e9443680490466198c03d8008805b009400280e102ae00540088d87005617e42fb802d005e009c0e5800d018a0b6c0b282fb024a02d2017c011005a009400280150062361c01585f70bf203840ab87c3001a0b6c17d8211042a00bc2ca83c700be0372017c09301fa07c4062402d8bee17e4012800501c2055c00a802b009e1f0c00682db0106) (ReplayFast.packedGroup 4 0x39b47cb80031cf1005e0058fa1073d0056007800b002200243e1862109da003400a87811afe1dcc2d8849e802b002c00487c309da00442cd860f1911004600780150019003e0058011001e1e440048320801f001c00080130022003c3c080170c42002a00bc60f001613cc31d8001182e042c00b8773037e330c04e82b9016e322200bc00b09e633643b4400f8022129c28580c5001618ec14a800102ae21ac6bf87730672015c2f0810b001e0734054879a802300040088013834e1f0a008c00b09da00046d187550ea21b2c33c80110f22001c00987811afe00843b98017016e38cc3d383ef0ed203c43e440178f020004010863b0052027400080e28027002c2768da30ea219e460f87688023002c3f687690f760044105879a8023000400580a50ee60fa40858c0d0bc61e9a005c0010aca1f5a004c1a7000300440058001001a189c33686370036055c2df850707ca00140048229058a32540d683ab107d00460058001001a189c3c8866d0c6e04a400d815700260bc4123825310da16fc7df85071b16185c1f28da50a8e001418283070012044c6748c95002e0b14369803901560f8c14c81af091e0e2c07781930236004405083630101004e005866d0166002c000800d0cda006c0b181170a0e0012005c00b001a006c6bf801e8017)) (q (ReplayFast.packedGroup 2 0x4c4f281d1039e2fb45ca82c7061e39d413f40139cfa010c13383608007000400980150572003c006800b0c9e000428580290006005c02e81b901d6025200bc50b000635cc00780150572003418d801701a6087c0ba401780321e02001c0010052005415c800f001a005c3b9806105e60d0c2b38e6f063e) (ReplayFast.packedGroup 1 0x4a400180090016193c0078509000a32d40048003001e003400380010052002c0ac864f0a1203145e68011000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23168 : (runProg 6 (evenMask 217) (s23168,get4 s23168 0) p23168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z358 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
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
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h14 h15 h46 h52 h60 h64 h78 h79 h91 h96 h103 h114 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4037 u14 14) u60 60) u78 78) u124 124)
  have u66 := (R (R (R (R Z4038 u14 14) u60 60) u78 78) u124 124)
  have u3 := (R (R (R (R Z4039 u14 14) u60 60) u78 78) u124 124)
  have u67 := (R (R (R (R Z4040 u14 14) u60 60) u78 78) u124 124)
  have u27 := (R (R (R (R (R Z4810 u14 14) u60 60) u78 78) u91 91) u124 124)
  have u50 := (R (R (R (R (R Z4891 u14 14) u60 60) u78 78) u114 114) u124 124)
  have u49 := (R u57 (R u53 (R u50 Z2512 50) 53) 57)
  have good : Claims4 f s23168 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z5339,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1146,Z6911,Z1146,Z1146⟩,⟨(R u103 Z2062 103),(R Z7833 u46 46),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u4 Z346 4),Z6006,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u27 Z1346 27),Z7107,(R u27 Z1346 27),(R u27 Z1346 27)⟩,Z2238,Z3352⟩,⟨⟨(R u68 Z587 68),Z6316,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1637 96),Z7296,(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u103 Z2438 103),Z3727⟩,⟨⟨(R Z940 u3 3),Z6654,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u117 Z1905 117),Z7513,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2747 117),(R (R (R (R Z4796 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5690 u60 60) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1181,Z6940,Z1181,Z1181⟩,(R u121 Z2123 121),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u1 Z389 1),Z6102,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1473,Z7177,Z1473,Z1473⟩,(R Z2292 u124 124),Z3418⟩,⟨⟨(R u15 Z707 15),(R Z6386 u46 46),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u1 Z1663 1),Z7365,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u128 Z2488 128),Z3789⟩,⟨⟨(R u68 Z999 68),Z6725,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1955,Z7602,Z1955,Z1955⟩,(R u117 Z2787 117),(R (R Z4860 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5801,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1226 96),(R Z6997 u46 46),(R u96 Z1226 96),(R u96 Z1226 96)⟩,Z2176,(R Z3180 u64 64)⟩,⟨⟨(R (R Z466 u2 2) u14 14),Z6186,(R (R Z466 u2 2) u14 14),(R (R Z466 u2 2) u14 14)⟩,⟨Z1518,Z7205,Z1518,Z1518⟩,Z2345,Z3582⟩,⟨⟨(R u15 Z723 15),Z6474,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1765,Z7428,Z1765,Z1765⟩,(R u121 (R u117 Z2551 117) 121),Z3874⟩,⟨⟨(R u117 Z1065 117),Z6784,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1976,Z7657,Z1976,Z1976⟩,(R u117 Z2847 117),(R (R Z4884 u14 14) u78 78)⟩⟩,⟨⟨⟨Z264,(R (R Z5863 u60 60) u124 124),Z264,Z264⟩,⟨Z1302,Z7047,Z1302,Z1302⟩,Z2215,(R u128 Z3245 128)⟩,⟨⟨(R u4 Z548 4),Z6258,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u27 (R u15 Z1565 15) 27),Z7249,(R u27 (R u15 Z1565 15) 27),(R u27 (R u15 Z1565 15) 27)⟩,Z2401,Z3642⟩,⟨⟨(R u65 Z851 65),Z6578,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1833 4),Z7453,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2721 53),(R (R Z4759 u14 14) u78 78)⟩,⟨⟨Z1115,(R Z6870 u46 46),Z1115,Z1115⟩,⟨(R u103 Z2026 103),Z7738,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u57 Z2921 57),Z5114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5548 u60 60) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1161,Z6917,Z1161,Z1161⟩,Z2072,Z2946⟩,⟨⟨(R u4 Z353 4),Z6034,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u27 Z1353 27),(R Z7114 u46 46),(R u27 Z1353 27),(R u27 Z1353 27)⟩,Z2242,Z3359⟩,⟨⟨Z595,Z6330,Z595,Z595⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z7303 u46 46),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,(R Z2450 u79 79),Z3735⟩,⟨⟨(R (R Z968 u67 67) u91 91),Z6662,(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z7525,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u117 Z2751 117),(R (R Z4816 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z5705 u60 60) u124 124),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨(R Z1203 u32 32),Z6950,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2131,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z421 65),Z6122,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1484,(R Z7184 u46 46),Z1484,Z1484⟩,(R Z2316 u46 46),Z3471⟩,⟨⟨(R u15 Z711 15),Z6418,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u65 Z1700 65),(R Z7388 u46 46),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u128 Z2492 128),Z3826⟩,⟨⟨(R u68 Z1010 68),Z6748,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1963,Z7637,Z1963,Z1963⟩,(R u53 Z2808 53),(R (R Z4867 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5815 u60 60) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z7004,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,Z2183,(R u128 Z3198 128)⟩,⟨⟨(R (R Z487 u66 66) u78 78),Z6210,(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,⟨(R u96 Z1528 96),Z7228,(R u96 Z1528 96),(R u96 Z1528 96)⟩,Z2376,Z3589⟩,⟨⟨Z758,Z6502,Z758,Z758⟩,⟨(R (R Z1790 u3 3) u39 39),Z7434,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,(R u52 Z2623 52),Z3878⟩,⟨⟨Z1076,(R Z6789 u46 46),Z1076,Z1076⟩,⟨(R u103 Z2008 103),(R Z7674 u46 46),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u52 Z2878 52),(R (R (R (R Z4895 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),Z5958,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1319,Z7068,Z1319,Z1319⟩,Z2223,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨(R u4 Z557 4),Z6270,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u15 Z1569 15),Z7254,(R u15 Z1569 15),(R u15 Z1569 15)⟩,Z2407,Z3651⟩,⟨⟨(R Z885 u2 2),Z6606,(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R u52 (R u4 Z1838 4) 52),Z7458,(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,(R u53 Z2729 53),(R (R (R (R Z4765 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨Z1121,Z6885,Z1121,Z1121⟩,⟨Z2030,(R Z7759 u46 46),Z2030,Z2030⟩,(R u121 Z2930 121),(R (R Z5205 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5571,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1169,Z6927,Z1169,Z1169⟩,(R u57 Z2086 57),(R u57 (R u50 Z2954 50) 57)⟩,⟨⟨(R u68 Z366 68),Z6054,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1432 96),Z7128,(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R Z2267 u60 60),Z3378⟩,⟨⟨Z645,Z6350,Z645,Z645⟩,⟨(R u96 Z1646 96),Z7333,(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2463,Z3741⟩,⟨⟨(R u4 Z976 4),Z6680,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1937,Z7540,Z1937,Z1937⟩,(R u53 Z2755 53),(R (R (R (R Z4823 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5771 u60 60) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1210 96),Z6973,(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R Z2157 u46 46),(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u65 Z428 65),Z6142,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1496,Z7192,Z1496,Z1496⟩,Z2322,Z3496⟩,⟨⟨(R u15 Z715 15),Z6450,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R Z1734 u2 2),Z7401,(R Z1734 u2 2),(R Z1734 u2 2)⟩,(R u128 Z2496 128),Z3835⟩,⟨⟨(R u53 Z1032 53),Z6758,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1967,Z7645,Z1967,Z1967⟩,(R u53 Z2821 53),(R (R Z4872 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5832 u60 60) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1270 121),Z7022,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2187,(R Z3232 u64 64)⟩,⟨⟨Z493,Z6222,Z493,Z493⟩,⟨Z1535,(R Z7234 u46 46),Z1535,Z1535⟩,Z2385,Z3596⟩,⟨⟨(R u96 Z804 96),(R Z6518 u46 46),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u103 Z1808 103),Z7439,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R Z2662 u116 116),Z3882⟩,⟨⟨Z1090,Z6819,Z1090,Z1090⟩,⟨(R u103 Z2012 103),Z7691,(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u128 Z2899 128),(R (R Z4899 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u103 Z323 103),Z5974,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1330,Z7076,Z1330,Z1330⟩,Z2228,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨(R u4 Z564 4),Z6282,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u15 Z1573 15),Z7262,(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R u15 Z2414 15),Z3691⟩,⟨⟨Z901,Z6618,Z901,Z901⟩,⟨(R u68 Z1857 68),Z7468,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2738 117),(R (R Z4780 u14 14) u78 78)⟩,⟨⟨Z1125,Z6898,Z1125,Z1125⟩,⟨(R Z2053 u39 39),(R Z7783 u46 46),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u121 Z2934 121),(R (R Z5282 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5669 u60 60) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1177,Z6935,Z1177,Z1177⟩,(R u121 Z2115 121),(R u121 Z2982 121)⟩,⟨⟨(R u68 Z373 68),Z6078,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1469,Z7142,Z1469,Z1469⟩,Z2272,Z3412⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z6370,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z7350,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,(R u128 Z2483 128),Z3762⟩,⟨⟨(R u52 (R u4 Z986 4) 52),Z6715,(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R Z1949 u46 46),Z7568,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u53 Z2761 53),(R (R Z4842 u14 14) u78 78)⟩⟩,⟨⟨⟨Z175,Z5789,Z175,Z175⟩,⟨Z1221,Z6983,Z1221,Z1221⟩,Z2169,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z440,(R Z6154 u46 46),Z440,Z440⟩,⟨Z1500,Z7197,Z1500,Z1500⟩,Z2334,Z3540⟩,⟨⟨(R u15 Z719 15),Z6458,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R Z1761 u66 66) u114 114),Z7411,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,(R u128 Z2500 128),Z3861⟩,⟨⟨(R u117 Z1058 117),Z6776,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1972,Z7649,Z1972,Z1972⟩,(R u117 Z2843 117),(R (R Z4879 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),(R (R Z5844 u60 60) u124 124),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨(R Z1282 u91 91),Z7037,(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2196,Z3237⟩,⟨⟨(R (R Z543 u67 67) u91 91),Z6238,(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨Z1544,Z7242,Z1544,Z1544⟩,(R Z2397 u78 78),Z3620⟩,⟨⟨(R u1 Z825 1),Z6550,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u4 Z1825 4),Z7447,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u52 (R u50 Z2670 50) 52),(R (R Z4752 u14 14) u78 78)⟩,⟨⟨Z1108,Z6836,Z1108,Z1108⟩,⟨(R u103 Z2021 103),(R Z7727 u46 46),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R Z2908 u116 116),(R (R Z4903 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z339 4),Z5990,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1337,Z7086,Z1337,Z1337⟩,Z2234,Z3331⟩,⟨⟨(R u68 Z580 68),Z6302,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1594,(R Z7283 u46 46),Z1594,Z1594⟩,(R u103 Z2429 103),Z3719⟩,⟨⟨(R (R Z915 u66 66) u114 114),Z6634,(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,⟨Z1871,(R Z7483 u46 46),Z1871,Z1871⟩,(R u117 Z2742 117),(R (R Z4789 u14 14) u78 78)⟩,⟨⟨Z1129,Z6906,Z1129,Z1129⟩,⟨(R u103 Z2058 103),(R Z7791 u46 46),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u121 Z2938 121),(R (R Z5304 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5379 u60 60) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1151,Z6912,Z1151,Z1151⟩,⟨(R u103 Z2064 103),(R Z7837 u46 46),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z347 4),Z6010,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u27 Z1347 27),Z7108,(R u27 Z1347 27),(R u27 Z1347 27)⟩,Z2239,Z3353⟩,⟨⟨(R u68 Z589 68),Z6318,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1638 96),Z7297,(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2439,Z3729⟩,⟨⟨(R (R Z964 u67 67) u91 91),Z6656,(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,⟨(R u117 Z1907 117),Z7516,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2748 117),(R (R Z4797 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z5698,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1182,Z6941,Z1182,Z1182⟩,(R u121 Z2125 121),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u1 Z392 1),Z6110,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1476,Z7178,Z1476,Z1476⟩,(R Z2293 u124 124),Z3420⟩,⟨⟨(R u15 Z708 15),Z6390,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u65 Z1689 65),(R Z7366 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2489,Z3799⟩,⟨⟨(R u68 Z1002 68),Z6728,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1959,(R Z7627 u46 46),Z1959,Z1959⟩,(R u117 Z2788 117),(R (R Z4863 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5808 u60 60) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1228 96),Z6998,(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2177,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z469,Z6190,Z469,Z469⟩,⟨(R (R Z1521 u14 14) u32 32),Z7206,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,Z2346,Z3583⟩,⟨⟨(R u15 Z724 15),(R Z6478 u46 46),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R (R Z1787 u3 3) u39 39),Z7429,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,(R u52 (R u50 Z2576 50) 52),Z3875⟩,⟨⟨(R u117 Z1067 117),Z6785,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2004 103),Z7661,(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u117 (R u103 Z2848 103) 117),(R (R (R (R Z4886 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),(R (R Z5866 u60 60) u124 124),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1304,Z7050,Z1304,Z1304⟩,Z2217,(R u128 Z3246 128)⟩,⟨⟨(R u4 Z551 4),Z6260,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u27 Z1566 27),Z7250,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2402,Z3644⟩,⟨⟨Z859,Z6590,Z859,Z859⟩,⟨(R u52 (R u4 Z1834 4) 52),Z7455,(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,(R u53 Z2724 53),(R (R Z4760 u14 14) u78 78)⟩,⟨⟨Z1116,(R Z6874 u46 46),Z1116,Z1116⟩,⟨(R u103 Z2027 103),Z7754,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u57 Z2922 57),(R (R Z5184 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5556 u60 60) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1163,Z6919,Z1163,Z1163⟩,Z2073,(R u57 (R u50 Z2951 50) 57)⟩,⟨⟨Z358,Z6038,Z358,Z358⟩,⟨(R u27 Z1358 27),Z7119,(R u27 Z1358 27),(R u27 Z1358 27)⟩,Z2243,Z3373⟩,⟨⟨Z599,(R Z6334 u46 46),Z599,Z599⟩,⟨(R u96 Z1643 96),Z7304,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2454,Z3737⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z6664,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u117 Z1914 117),(R Z7527 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2752 117),(R (R Z4819 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5758 u60 60) u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1205,Z6956,Z1205,Z1205⟩,Z2136,(R (R Z3050 u91 91) u124 124)⟩,⟨⟨(R u65 Z422 65),Z6126,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1485,Z7185,Z1485,Z1485⟩,(R Z2318 u46 46),Z3489⟩,⟨⟨(R u15 Z712 15),Z6426,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1706,(R Z7392 u46 46),Z1706,Z1706⟩,Z2493,Z3829⟩,⟨⟨(R u68 Z1013 68),Z6749,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1964,(R Z7639 u46 46),Z1964,Z1964⟩,(R u53 Z2810 53),(R (R Z4868 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5820 u60 60) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1242 57),(R Z7005 u46 46),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2184,(R u128 Z3200 128)⟩,⟨⟨(R (R Z488 u66 66) u78 78),Z6212,(R (R Z488 u66 66) u78 78),(R (R Z488 u66 66) u78 78)⟩,⟨(R u96 Z1530 96),Z7229,(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2379,Z3591⟩,⟨⟨(R u15 Z765 15),Z6506,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u103 Z1796 103),Z7435,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R Z2639 u49 49),Z3879⟩,⟨⟨Z1082,Z6790,Z1082,Z1082⟩,⟨(R u103 Z2009 103),(R Z7678 u46 46),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R Z2883 u64 64),(R (R Z4896 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),Z5962,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1325,Z7070,Z1325,Z1325⟩,Z2224,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R u4 Z560 4),Z6272,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u27 (R u15 Z1570 15) 27),Z7257,(R u27 (R u15 Z1570 15) 27),(R u27 (R u15 Z1570 15) 27)⟩,(R u15 Z2408 15),Z3675⟩,⟨⟨Z891,Z6608,Z891,Z891⟩,⟨(R u68 Z1848 68),Z7461,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2735 53),(R (R Z4766 u14 14) u78 78)⟩,⟨⟨Z1122,Z6886,Z1122,Z1122⟩,⟨Z2044,Z7760,Z2044,Z2044⟩,(R u121 Z2931 121),Z5228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5581 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1172,(R Z6928 u46 46),Z1172,Z1172⟩,(R u57 Z2089 57),(R u57 (R u50 Z2955 50) 57)⟩,⟨⟨(R u68 Z367 68),Z6066,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1444 u91 91) u124 124),Z7131,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,(R Z2268 u60 60),Z3382⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z6354,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z7334,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,Z2472,Z3756⟩,⟨⟨(R u52 (R u4 Z980 4) 52),(R Z6690 u46 46),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R Z1945 u46 46),(R Z7553 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u53 Z2756 53),(R (R Z4824 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5783 u60 60) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1212,Z6976,Z1212,Z1212⟩,(R Z2161 u46 46),(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z430 65),Z6146,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1497,Z7193,Z1497,Z1497⟩,Z2325,Z3498⟩,⟨⟨(R u15 Z716 15),Z6454,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1743,Z7402,Z1743,Z1743⟩,(R u128 Z2497 128),Z3837⟩,⟨⟨(R u53 Z1038 53),Z6761,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1968,Z7646,Z1968,Z1968⟩,(R u117 Z2833 117),(R (R (R (R Z4873 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨Z225,(R (R Z5835 u60 60) u124 124),Z225,Z225⟩,⟨(R u121 Z1271 121),Z7024,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2188,(R Z3233 u64 64)⟩,⟨⟨(R u27 (R u15 Z512 15) 27),Z6224,(R u27 (R u15 Z512 15) 27),(R u27 (R u15 Z512 15) 27)⟩,⟨(R u96 Z1537 96),Z7235,(R u96 Z1537 96),(R u96 Z1537 96)⟩,Z2386,Z3599⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z6534,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1815 u67 67),(R Z7440 u46 46),(R Z1815 u67 67),(R Z1815 u67 67)⟩,Z2665,Z3883⟩,⟨⟨Z1093,Z6823,Z1093,Z1093⟩,⟨(R u103 Z2013 103),(R Z7693 u46 46),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u128 Z2900 128),(R (R Z4900 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),Z5978,(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨Z1331,(R Z7078 u46 46),Z1331,Z1331⟩,Z2230,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨(R u4 Z566 4),Z6284,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1581 96),Z7269,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u15 Z2417 15),Z3696⟩,⟨⟨(R Z911 u66 66),Z6620,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u68 Z1859 68),(R Z7475 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2739 117),(R (R (R (R Z4781 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨Z1126,Z6901,Z1126,Z1126⟩,⟨(R Z2055 u39 39),Z7784,(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u121 Z2935 121),(R (R Z5289 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z5675,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1178,Z6936,Z1178,Z1178⟩,(R u121 Z2117 121),Z2999⟩,⟨⟨(R u68 Z378 68),Z6082,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1470,(R Z7167 u46 46),Z1470,Z1470⟩,(R Z2289 u124 124),Z3413⟩,⟨⟨(R Z650 u78 78),Z6374,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z7353,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,Z2484,Z3763⟩,⟨⟨(R u4 Z987 4),Z6716,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1950 u46 46),Z7575,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u53 Z2762 53),(R (R (R (R Z4846 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5793 u60 60) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1222 96),(R Z6988 u46 46),(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2173,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R Z461 u2 2) u14 14),Z6160,(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨Z1505,(R Z7198 u46 46),Z1505,Z1505⟩,Z2336,Z3546⟩,⟨⟨(R u15 Z720 15),Z6462,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R (R Z1762 u66 66) u114 114),Z7423,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,Z2502,Z3866⟩,⟨⟨(R u117 Z1059 117),Z6780,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1973,Z7654,Z1973,Z1973⟩,(R u117 (R u103 Z2844 103) 117),(R (R (R (R Z4880 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R (R Z253 u2 2) u14 14),(R (R Z5847 u60 60) u124 124),(R (R Z253 u2 2) u14 14),(R (R Z253 u2 2) u14 14)⟩,⟨Z1288,Z7038,Z1288,Z1288⟩,Z2198,(R u128 Z3242 128)⟩,⟨⟨(R (R (R Z544 u67 67) u79 79) u91 91),Z6242,(R (R (R Z544 u67 67) u79 79) u91 91),(R (R (R Z544 u67 67) u79 79) u91 91)⟩,⟨(R Z1551 u78 78),Z7243,(R Z1551 u78 78),(R Z1551 u78 78)⟩,(R Z2398 u78 78),Z3632⟩,⟨⟨(R u65 Z840 65),(R Z6554 u46 46),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1827 4),Z7448,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u52 (R u50 Z2678 50) 52),(R (R Z4754 u14 14) u78 78)⟩,⟨⟨Z1110,Z6839,Z1110,Z1110⟩,⟨(R u103 Z2023 103),Z7733,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u57 Z2914 57),(R (R Z5085 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z340 4),Z5994,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1338,Z7089,Z1338,Z1338⟩,Z2235,Z3337⟩,⟨⟨(R u68 Z581 68),Z6304,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1605 u79 79) u91 91),Z7284,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,Z2430,Z3722⟩,⟨⟨(R (R Z916 u66 66) u114 114),(R Z6638 u46 46),(R (R Z916 u66 66) u114 114),(R (R Z916 u66 66) u114 114)⟩,⟨(R u53 Z1879 53),Z7501,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2743 117),(R (R Z4792 u14 14) u78 78)⟩,⟨⟨Z1134,Z6907,Z1134,Z1134⟩,⟨(R u103 Z2059 103),Z7803,(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u121 Z2939 121),(R (R Z5307 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5387 u60 60) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1155,(R Z6913 u46 46),Z1155,Z1155⟩,⟨(R u103 Z2066 103),(R Z7843 u46 46),(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z351 4),(R Z6014 u46 46),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u27 Z1349 27),Z7110,(R u27 Z1349 27),(R u27 Z1349 27)⟩,Z2240,Z3355⟩,⟨⟨(R u68 Z590 68),Z6322,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z7298,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,(R u103 Z2441 103),Z3732⟩,⟨⟨(R Z966 u67 67),(R Z6658 u46 46),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z7518 u46 46),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u117 Z2749 117),(R (R Z4798 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z5699 u60 60) u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1186,(R Z6942 u46 46),Z1186,Z1186⟩,(R u121 Z2126 121),(R u121 Z3036 121)⟩,⟨⟨(R u65 Z415 65),Z6114,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1479,Z7179,Z1479,Z1479⟩,(R Z2294 u124 124),Z3465⟩,⟨⟨(R u15 Z709 15),Z6402,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u65 Z1692 65),Z7367,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u128 Z2490 128),Z3806⟩,⟨⟨(R u68 Z1004 68),Z6736,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1961,Z7633,Z1961,Z1961⟩,(R u117 Z2789 117),(R (R Z4864 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5811 u60 60) u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1231,Z7001,Z1231,Z1231⟩,Z2180,(R Z3183 u46 46)⟩,⟨⟨Z476,Z6202,Z476,Z476⟩,⟨(R (R Z1523 u14 14) u32 32),Z7209,(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,Z2347,Z3585⟩,⟨⟨(R u15 Z725 15),Z6482,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z7430 u46 46),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,(R u50 (R Z2585 u49 49) 50),Z3876⟩,⟨⟨(R u117 Z1069 117),Z6786,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2005 103),Z7667,(R u103 Z2005 103),(R u103 Z2005 103)⟩,Z2859,(R (R Z4887 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),(R (R Z5869 u60 60) u124 124),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1305,Z7053,Z1305,Z1305⟩,Z2220,(R u128 Z3247 128)⟩,⟨⟨(R u4 Z554 4),Z6262,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u15 Z1567 15),Z7251,(R u15 Z1567 15),(R u15 Z1567 15)⟩,Z2404,Z3645⟩,⟨⟨Z864,Z6592,Z864,Z864⟩,⟨(R u4 Z1836 4),Z7456,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2725 53),(R (R Z4761 u14 14) u78 78)⟩,⟨⟨Z1118,(R Z6878 u46 46),Z1118,Z1118⟩,⟨(R u103 Z2028 103),(R Z7755 u46 46),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u57 Z2928 57),(R (R Z5190 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z5563 u60 60) u124 124),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1164,Z6920,Z1164,Z1164⟩,Z2076,(R u57 Z2952 57)⟩,⟨⟨(R u68 Z361 68),Z6042,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1420 u32 32) u60 60),Z7122,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,Z2264,Z3375⟩,⟨⟨(R u15 Z615 15),Z6338,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 Z1644 96),Z7320,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2459,Z3738⟩,⟨⟨Z970,(R Z6674 u46 46),Z970,Z970⟩,⟨(R u117 Z1917 117),Z7528,(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z2753,(R (R Z4821 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5760,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1207 u32 32),Z6968,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2145,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z424 65),Z6130,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1487,Z7190,Z1487,Z1487⟩,(R Z2319 u46 46),Z3493⟩,⟨⟨(R u15 Z713 15),Z6430,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1712,Z7399,Z1712,Z1712⟩,(R u128 Z2494 128),Z3830⟩,⟨⟨(R Z1018 u116 116),Z6752,(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z1965,Z7643,Z1965,Z1965⟩,(R u53 Z2817 53),(R (R Z4869 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5822,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z7006,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,Z2185,Z3209⟩,⟨⟨(R (R Z491 u66 66) u78 78),Z6214,(R (R Z491 u66 66) u78 78),(R (R Z491 u66 66) u78 78)⟩,⟨Z1531,Z7230,Z1531,Z1531⟩,Z2380,Z3594⟩,⟨⟨(R u15 Z767 15),Z6510,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u103 Z1802 103),Z7436,(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R Z2660 u116 116),Z3880⟩,⟨⟨Z1087,Z6800,Z1087,Z1087⟩,⟨(R u103 Z2010 103),(R Z7682 u46 46),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u128 Z2893 128),(R (R Z4897 u14 14) u78 78)⟩⟩,⟨⟨⟨Z281,Z5966,Z281,Z281⟩,⟨Z1328,Z7071,Z1328,Z1328⟩,Z2225,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u4 Z561 4),Z6274,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u27 Z1571 27),Z7259,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u15 Z2411 15),Z3677⟩,⟨⟨Z892,Z6610,Z892,Z892⟩,⟨(R u68 Z1851 68),Z7462,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 (R Z2736 u49 49) 53),(R (R Z4767 u14 14) u78 78)⟩,⟨⟨Z1123,Z6892,Z1123,Z1123⟩,⟨Z2050,(R Z7763 u46 46),Z2050,Z2050⟩,(R u121 Z2932 121),(R (R Z5232 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5584 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1175,Z6929,Z1175,Z1175⟩,(R u57 Z2095 57),(R u121 Z2978 121)⟩,⟨⟨(R u68 Z371 68),Z6070,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1447,(R Z7133 u46 46),Z1447,Z1447⟩,Z2269,Z3385⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z6358,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z7340,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,(R (R Z2475 u46 46) u64 64),Z3758⟩,⟨⟨(R u4 Z982 4),(R Z6692 u46 46),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1946 u46 46),(R Z7561 u46 46),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u53 (R u50 Z2758 50) 53),(R (R Z4825 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5786 u60 60) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1217 96),(R Z6978 u46 46),(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2163,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z431 65),Z6148,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1498,Z7194,Z1498,Z1498⟩,Z2328,Z3505⟩,⟨⟨(R u15 Z717 15),Z6455,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1749,Z7405,Z1749,Z1749⟩,Z2498,Z3840⟩,⟨⟨(R u117 Z1053 117),Z6764,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1970,Z7647,Z1970,Z1970⟩,(R u117 (R u103 Z2835 103) 117),(R (R Z4875 u14 14) u78 78)⟩⟩,⟨⟨⟨Z228,(R (R Z5836 u60 60) u124 124),Z228,Z228⟩,⟨(R u121 Z1279 121),Z7028,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2189,(R Z3234 u64 64)⟩,⟨⟨Z523,Z6234,Z523,Z523⟩,⟨(R u96 Z1539 96),Z7238,(R u96 Z1539 96),(R u96 Z1539 96)⟩,Z2388,Z3601⟩,⟨⟨(R u1 Z814 1),Z6538,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,Z7441,Z1818,Z1818⟩,(R u52 (R u50 Z2667 50) 52),Z3884⟩,⟨⟨Z1103,Z6826,Z1103,Z1103⟩,⟨(R u103 Z2014 103),Z7702,(R u103 Z2014 103),(R u103 Z2014 103)⟩,Z2901,(R (R (R (R Z4901 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨Z334,Z5982,Z334,Z334⟩,⟨Z1335,Z7079,Z1335,Z1335⟩,Z2232,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨(R u68 Z574 68),Z6294,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1583 96),(R Z7279 u46 46),(R u96 Z1583 96),(R u96 Z1583 96)⟩,(R u15 Z2420 15),Z3710⟩,⟨⟨(R (R Z913 u66 66) u114 114),Z6630,(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,⟨(R u68 Z1862 68),(R Z7479 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2740 117),(R (R Z4783 u14 14) u78 78)⟩,⟨⟨Z1127,Z6902,Z1127,Z1127⟩,⟨Z2056,(R Z7787 u46 46),Z2056,Z2056⟩,(R u121 Z2936 121),(R (R Z5295 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),(R (R Z5677 u60 60) u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1179,Z6937,Z1179,Z1179⟩,(R u121 Z2119 121),(R u57 Z3010 57)⟩,⟨⟨(R u68 Z379 68),(R Z6086 u46 46),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1471,Z7173,Z1471,Z1471⟩,Z2290,Z3415⟩,⟨⟨(R Z651 u79 79),Z6378,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z7359,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R u128 Z2486 128),Z3778⟩,⟨⟨(R u52 (R u4 Z989 4) 52),Z6719,(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨Z1952,(R Z7584 u46 46),Z1952,Z1952⟩,(R u117 Z2782 117),(R (R Z4848 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5795,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1223 96),Z6989,(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2174,Z3158⟩,⟨⟨(R (R Z462 u2 2) u14 14),Z6170,(R (R Z462 u2 2) u14 14),(R (R Z462 u2 2) u14 14)⟩,⟨Z1507,Z7199,Z1507,Z1507⟩,Z2342,Z3547⟩,⟨⟨(R u15 Z721 15),Z6466,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R (R Z1763 u66 66) u114 114),Z7424,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,(R u121 (R u117 Z2544 117) 121),Z3868⟩,⟨⟨(R u117 Z1062 117),Z6781,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1974,Z7655,Z1974,Z1974⟩,(R u117 Z2845 117),(R (R Z4881 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),(R (R Z5850 u60 60) u124 124),(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨Z1299,Z7042,Z1299,Z1299⟩,Z2207,(R u128 Z3243 128)⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u91 91),Z6246,(R (R (R Z545 u67 67) u79 79) u91 91),(R (R (R Z545 u67 67) u79 79) u91 91)⟩,⟨Z1553,Z7245,Z1553,Z1553⟩,(R Z2399 u78 78),Z3633⟩,⟨⟨(R u65 Z843 65),Z6570,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u52 (R u4 Z1828 4) 52),(R Z7449 u46 46),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,(R u52 (R u50 Z2679 50) 52),(R (R Z4756 u14 14) u78 78)⟩,⟨⟨Z1113,Z6845,Z1113,Z1113⟩,⟨(R u103 Z2024 103),Z7735,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u57 Z2917 57),Z5087⟩⟩,⟨⟨⟨(R u4 Z341 4),Z5998,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1339,(R Z7091 u46 46),Z1339,Z1339⟩,Z2236,Z3341⟩,⟨⟨(R u68 Z583 68),Z6306,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1635 96),(R Z7287 u46 46),(R u96 Z1635 96),(R u96 Z1635 96)⟩,(R u103 Z2432 103),Z3725⟩,⟨⟨Z917,Z6642,Z917,Z917⟩,⟨(R u117 (R u103 Z1900 103) 117),Z7502,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u117 Z2744 117),(R (R Z4794 u14 14) u78 78)⟩,⟨⟨Z1135,Z6908,Z1135,Z1135⟩,⟨(R u103 Z2060 103),(R Z7804 u46 46),(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u121 Z2940 121),(R (R Z5310 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5417,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1158,Z6914,Z1158,Z1158⟩,Z2068,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z352 4),Z6018,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u27 Z1350 27),Z7112,(R u27 Z1350 27),(R u27 Z1350 27)⟩,Z2241,Z3357⟩,⟨⟨(R u68 Z592 68),Z6326,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z7302,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,(R u103 Z2444 103),Z3733⟩,⟨⟨(R (R Z967 u67 67) u91 91),(R Z6660 u46 46),(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z7522,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u117 Z2750 117),(R (R Z4814 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5702 u60 60) u124 124),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1189,Z6943,Z1189,Z1189⟩,(R u121 Z2128 121),(R u121 Z3037 121)⟩,⟨⟨(R u65 Z418 65),Z6118,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1481,Z7182,Z1481,Z1481⟩,Z2295,Z3470⟩,⟨⟨(R u15 Z710 15),Z6406,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u65 Z1694 65),Z7385,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2491,Z3823⟩,⟨⟨(R u68 Z1008 68),Z6745,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1962,Z7634,Z1962,Z1962⟩,(R Z2805 u114 114),(R (R (R (R Z4865 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5814 u60 60) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1235,Z7003,Z1235,Z1235⟩,Z2181,(R u128 Z3195 128)⟩,⟨⟨Z482,Z6206,Z482,Z482⟩,⟨(R u96 Z1527 96),Z7227,(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2375,Z3586⟩,⟨⟨(R u15 Z731 15),Z6494,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1789 u3 3),Z7431,(R Z1789 u3 3),(R Z1789 u3 3)⟩,Z2613,Z3877⟩,⟨⟨Z1070,Z6787,Z1070,Z1070⟩,⟨(R u103 Z2007 103),Z7673,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u52 Z2865 52),(R (R Z4888 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z277 u66 66),Z5954,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1316,Z7065,Z1316,Z1316⟩,Z2222,Z3263⟩,⟨⟨(R u4 Z555 4),Z6266,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1568,(R Z7253 u46 46),Z1568,Z1568⟩,(R u15 Z2405 15),Z3649⟩,⟨⟨Z869,Z6602,Z869,Z869⟩,⟨(R u52 (R u4 Z1837 4) 52),(R Z7457 u46 46),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,(R u53 Z2728 53),(R (R Z4764 u14 14) u78 78)⟩,⟨⟨Z1119,Z6884,Z1119,Z1119⟩,⟨(R u103 Z2029 103),Z7756,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u57 (R Z2929 u49 49) 57),Z5192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5569 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1165,Z6923,Z1165,Z1165⟩,Z2082,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z365 68),Z6046,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1431 96),(R Z7124 u46 46),(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R Z2266 u60 60),Z3376⟩,⟨⟨Z644,Z6340,Z644,Z644⟩,⟨(R u128 (R u96 Z1645 96) 128),Z7323,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,Z2461,Z3739⟩,⟨⟨(R u4 Z973 4),Z6678,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1924,Z7536,Z1924,Z1924⟩,(R u53 (R u50 Z2754 50) 53),(R (R Z4822 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5765 u60 60) u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1208 u32 32),Z6972,(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2151,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z427 65),Z6138,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1495,Z7191,Z1495,Z1495⟩,(R Z2320 u46 46),Z3495⟩,⟨⟨(R u15 Z714 15),(R Z6434 u46 46),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u50 Z1729 50),Z7400,(R u50 Z1729 50),(R u50 Z1729 50)⟩,Z2495,Z3833⟩,⟨⟨(R u53 Z1027 53),Z6755,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1966,Z7644,Z1966,Z1966⟩,(R u53 Z2819 53),(R (R Z4871 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5829 u60 60) u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1268 121),Z7013,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2186,Z3211⟩,⟨⟨(R (R Z492 u66 66) u78 78),(R Z6218 u46 46),(R (R Z492 u66 66) u78 78),(R (R Z492 u66 66) u78 78)⟩,⟨Z1533,Z7232,Z1533,Z1533⟩,Z2382,Z3595⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z6514,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u103 Z1803 103),Z7438,(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R Z2661 u116 116),Z3881⟩,⟨⟨Z1088,Z6803,Z1088,Z1088⟩,⟨(R u103 Z2011 103),Z7688,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u128 Z2894 128),(R (R (R (R Z4898 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R (R Z304 u3 3) u39 39),Z5970,(R (R Z304 u3 3) u39 39),(R (R Z304 u3 3) u39 39)⟩,⟨Z1329,Z7072,Z1329,Z1329⟩,Z2226,(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨(R u4 Z563 4),(R Z6278 u46 46),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u27 (R u15 Z1572 15) 27),(R Z7261 u46 46),(R u27 (R u15 Z1572 15) 27),(R u27 (R u15 Z1572 15) 27)⟩,Z2413,Z3690⟩,⟨⟨Z895,(R Z6614 u46 46),Z895,Z895⟩,⟨(R u68 Z1853 68),Z7465,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2737 117),(R (R Z4774 u14 14) u78 78)⟩,⟨⟨Z1124,(R Z6897 u46 46),Z1124,Z1124⟩,⟨(R Z2052 u39 39),Z7782,(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u121 Z2933 121),(R (R Z5274 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5586,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1176,Z6934,Z1176,Z1176⟩,(R u121 Z2112 121),(R u121 Z2979 121)⟩,⟨⟨(R u68 Z372 68),Z6074,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1450,Z7139,Z1450,Z1450⟩,Z2270,Z3393⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z6362,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 Z1649 96),Z7344,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R Z2478 u46 46) u64 64),Z3759⟩,⟨⟨(R u4 Z984 4),Z6714,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1948 u46 46),Z7567,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u53 (R u50 Z2759 50) 53),(R (R Z4840 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R Z5787 u60 60) u124 124),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨(R u96 Z1219 96),Z6979,(R u96 Z1219 96),(R u96 Z1219 96)⟩,Z2164,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z436,Z6150,Z436,Z436⟩,⟨Z1499,Z7196,Z1499,Z1499⟩,Z2330,Z3506⟩,⟨⟨(R u15 Z718 15),Z6456,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R Z1760 u66 66),(R Z7407 u46 46),(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R u128 Z2499 128),Z3854⟩,⟨⟨(R u117 Z1056 117),Z6770,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1971,(R Z7648 u46 46),Z1971,Z1971⟩,(R u117 Z2836 117),(R (R Z4876 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z5837,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨(R u121 Z1280 121),(R Z7031 u46 46),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2194,(R Z3235 u64 64)⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),Z6236,(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91)⟩,⟨(R u96 Z1541 96),Z7239,(R u96 Z1541 96),(R u96 Z1541 96)⟩,Z2391,Z3613⟩,⟨⟨(R u1 Z817 1),Z6546,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1822 4),Z7444,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u52 (R u50 Z2669 50) 52),Z3885⟩,⟨⟨Z1105,Z6833,Z1105,Z1105⟩,⟨(R u103 Z2018 103),Z7706,(R u103 Z2018 103),(R u103 Z2018 103)⟩,(R u128 Z2905 128),(R (R (R (R Z4902 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 Z335 4),Z5986,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1336,Z7083,Z1336,Z1336⟩,Z2233,Z3319⟩,⟨⟨(R u68 Z577 68),Z6298,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1588 96),Z7280,(R u96 Z1588 96),(R u96 Z1588 96)⟩,Z2428,Z3712⟩,⟨⟨(R (R Z914 u66 66) u114 114),Z6632,(R (R Z914 u66 66) u114 114),(R (R Z914 u66 66) u114 114)⟩,⟨(R Z1865 u116 116),Z7480,(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u117 Z2741 117),(R (R Z4785 u14 14) u78 78)⟩,⟨⟨Z1128,Z6905,Z1128,Z1128⟩,⟨(R u103 Z2057 103),Z7788,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u121 Z2937 121),Z5297⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R (R Z5684 u60 60) u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1180,Z6938,Z1180,Z1180⟩,(R u121 Z2121 121),(R u57 Z3011 57)⟩,⟨⟨Z387,Z6090,Z387,Z387⟩,⟨Z1472,Z7176,Z1472,Z1472⟩,(R Z2291 u124 124),Z3417⟩,⟨⟨(R u15 Z706 15),Z6382,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1653 96),Z7363,(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2487,Z3780⟩,⟨⟨(R u52 (R u4 Z990 4) 52),Z6722,(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨Z1954,(R Z7593 u46 46),Z1954,Z1954⟩,(R u117 Z2783 117),(R (R Z4859 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5799 u60 60) u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1224,Z6992,Z1224,Z1224⟩,Z2175,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R Z464 u2 2),Z6174,(R Z464 u2 2),(R Z464 u2 2)⟩,⟨Z1509,Z7204,Z1509,Z1509⟩,Z2344,Z3550⟩,⟨⟨(R u15 Z722 15),Z6470,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R Z1764 u66 66) u114 114),Z7425,(R (R Z1764 u66 66) u114 114),(R (R Z1764 u66 66) u114 114)⟩,(R u121 (R u117 Z2550 117) 121),Z3873⟩,⟨⟨(R u117 Z1064 117),Z6782,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1975,(R Z7656 u46 46),Z1975,Z1975⟩,(R u117 (R u103 Z2846 103) 117),(R (R Z4882 u14 14) u78 78)⟩⟩,⟨⟨⟨Z257,(R (R Z5851 u60 60) u124 124),Z257,Z257⟩,⟨Z1300,Z7044,Z1300,Z1300⟩,Z2212,(R u128 Z3244 128)⟩,⟨⟨Z546,Z6250,Z546,Z546⟩,⟨(R u27 Z1564 27),Z7248,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R Z2400 u78 78),Z3641⟩,⟨⟨(R u65 Z845 65),Z6574,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1831 4),Z7450,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R (R u52 Z2691 52) u60 60),(R (R Z4758 u14 14) u78 78)⟩,⟨⟨Z1114,Z6853,Z1114,Z1114⟩,⟨(R u103 Z2025 103),(R Z7737 u46 46),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u57 Z2918 57),(R (R Z5112 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z345 4),Z6002,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1340,(R Z7103 u46 46),Z1340,Z1340⟩,Z2237,Z3351⟩,⟨⟨(R u68 Z586 68),Z6314,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u128 (R u96 Z1636 96) 128),Z7295,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,(R u103 Z2435 103),Z3726⟩,⟨⟨(R u27 Z935 27),Z6644,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u117 Z1903 117),Z7509,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2745 117),(R (R Z4795 u14 14) u78 78)⟩,⟨⟨Z1137,Z6909,Z1137,Z1137⟩,⟨(R u103 Z2061 103),(R Z7812 u46 46),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u121 Z2941 121),(R (R Z5311 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23168 ok23168)
