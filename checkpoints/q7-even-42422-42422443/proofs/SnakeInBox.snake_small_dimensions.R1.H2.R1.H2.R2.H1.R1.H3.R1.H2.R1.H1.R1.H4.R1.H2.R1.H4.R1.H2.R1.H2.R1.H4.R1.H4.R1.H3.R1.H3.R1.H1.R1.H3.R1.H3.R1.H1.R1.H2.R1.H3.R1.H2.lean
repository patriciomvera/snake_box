import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s25884 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 927843783054671900) (lf 155653) (lf 155653)) (node (lf 3959808043) (lf 963882476886474828) (lf 3959808043) (lf 3959808043)) (node (lf 1728595) (lf 8191327224318187470862) (lf 1728595) (lf 1728595)) (lf 139105000063164)) (node (node (lf 1812045835) (lf 1144039658134208540) (lf 1812045835) (lf 1812045835)) (node (lf 12349374612) (lf 1035953265466703968) (lf 12349374612) (lf 12349374612)) (node (lf 6107537437) (lf 1153025968546758682) (lf 6107537437) (lf 6107537437)) (lf 3260709)) (node (node (lf 14161207443) (lf 139646433230892) (lf 14161207443) (lf 14161207443)) (node (lf 11806208975238779568176) (lf 124808529707088) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1117020816129425608) (lf 1153025970023153712) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3375461)) (node (node (lf 12819062927) (lf 963872581281824826) (lf 12819062927) (lf 12819062927)) (node (lf 13758980235) (lf 720660612170072076) (lf 13758980235) (lf 13758980235)) (lf 974965) (lf 6040158213))) (node (node (node (lf 1335435) (lf 7516717084) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 9371981929517390020684) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 1153018271562596372) (lf 1761367) (lf 1761367)) (lf 9445881521099197104318)) (node (node (lf 81000833945388945089052676) (lf 95663551791148) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1405189058262794264) (lf 9298276031209849946212) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 69825364451407) (lf 999895885037682736) (lf 69825364451407) (lf 69825364451407)) (lf 3277113)) (node (node (lf 14429642899) (lf 1135002771931004974) (lf 14429642899) (lf 14429642899)) (node (lf 125907840311491) (lf 1022431475763118118) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056429) (lf 1153025970560024632) (lf 2056429) (lf 2056429)) (lf 3375473)) (node (node (lf 11208532131) (lf 927853678659469376) (lf 11208532131) (lf 11208532131)) (node (lf 8707800064226900869260) (lf 1153011673955860492) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8523817079) (lf 1035941173053407310))) (node (node (node (lf 319495) (lf 113256140750876) (lf 319495) (lf 319495)) (node (lf 131403519221903) (lf 9371981930616901648462) (lf 131403519221903) (lf 131403519221903)) (node (lf 135804250415255) (lf 1153022669743390742) (lf 135804250415255) (lf 135804250415255)) (lf 3211529)) (node (node (lf 11745239183) (lf 6442975276) (lf 11745239183) (lf 11745239183)) (node (lf 1548349) (lf 1022425976460066828) (lf 1548349) (lf 1548349)) (node (lf 1892579) (lf 140750777221190) (lf 1892579) (lf 1892579)) (lf 3342661)) (node (node (lf 12416458905) (lf 9371909855430677545006) (lf 12416458905) (lf 12416458905)) (node (lf 8486430125394151096454) (lf 140754334220348) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584194637) (lf 1153049060572987452) (lf 7584194637) (lf 7584194637)) (lf 3391869)) (node (node (lf 11745435815) (lf 1135024762163740736) (lf 11745435815) (lf 11745435815)) (node (lf 122609573945543) (lf 8191291194421656813580) (lf 122609573945543) (lf 122609573945543)) (lf 2039929) (lf 1035953267681312868))) (node (node (node (lf 1253511) (lf 125351037190172) (lf 1253511) (lf 1253511)) (node (lf 62126769446957) (lf 9372081014206750490710) (lf 62126769446957) (lf 62126769446957)) (node (lf 12691792317210438467608) (lf 936836693758705690) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3178773)) (node (node (lf 11879456911) (lf 113257214492716) (lf 11879456911) (lf 11879456911)) (node (lf 69823350956079) (lf 1022439171136667668) (lf 69823350956079) (lf 69823350956079)) (node (lf 9076870068535266394310) (lf 1153018272770555942) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178841)) (node (node (lf 1946329101) (lf 963872580610555962) (lf 1946329101) (lf 1946329101)) (node (lf 14027399367) (lf 1044959922079203408) (lf 14027399367) (lf 14027399367)) (node (lf 8523735119) (lf 8191291226307494019142) (lf 8523735119) (lf 8523735119)) (lf 102263641554972)) (node (node (lf 7046832169) (lf 125351842578496) (lf 7046832169) (lf 7046832169)) (node (lf 62127843434573) (lf 140748226936846) (lf 62127843434573) (lf 62127843434573)) (lf 1153058410315186360) (lf 139646432804892)))) (node (node (node (node (lf 286731) (lf 1035930175722176540) (lf 286731) (lf 286731)) (node (lf 12550758563) (lf 112157702963276) (lf 12550758563) (lf 12550758563)) (node (lf 1728659) (lf 720660612706942996) (lf 1728659) (lf 1728659)) (lf 14093884496544902398014)) (node (node (lf 10403029131) (lf 1144040757645852700) (lf 10403029131) (lf 10403029131)) (node (lf 12416508055) (lf 126451354222688) (lf 12416508055) (lf 12416508055)) (node (lf 8389402653) (lf 1153040262198132762) (lf 8389402653) (lf 8389402653)) (lf 3227943)) (node (node (lf 10182728842672787832836) (lf 139646433361964) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1597507) (lf 17181728928) (lf 1597507) (lf 1597507)) (node (lf 1117020816129196200) (lf 1153030368069730352) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3359079)) (node (node (lf 14966513807) (lf 102262098313274) (lf 14966513807) (lf 14966513807)) (node (lf 44535388921869) (lf 738678309214519308) (lf 44535388921869) (lf 44535388921869)) (lf 974899) (lf 95666571837486))) (node (node (node (lf 1597603) (lf 927853678659469340) (lf 1597603) (lf 1597603)) (node (lf 25841409253391) (lf 963883577471844430) (lf 25841409253391) (lf 25841409253391)) (node (lf 52232641372183) (lf 7969849205141493235732) (lf 52232641372183) (lf 52232641372183)) (lf 141304291885304)) (node (node (lf 79174300680324) (lf 102258876825644) (lf 79174300680324) (lf 79174300680324)) (node (lf 34638576115755) (lf 9372081032898448162936) (lf 34638576115755) (lf 34638576115755)) (node (lf 17114587351) (lf 999900283084193848) (lf 17114587351) (lf 17114587351)) (lf 3391803)) (node (node (lf 3825410071) (lf 918829987938271278) (lf 3825410071) (lf 3825410071)) (node (lf 8412634141899923931268) (lf 1022425978875985968) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056431) (lf 1153043562746331192) (lf 2056431) (lf 2056431)) (lf 3482023)) (node (node (lf 1351717) (lf 1144026463994478656) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 7969786150348663422988) (lf 1695823) (lf 1695823)) (lf 8523800663) (lf 117656804606038))) (node (node (node (lf 1368199) (lf 1117005965339246620) (lf 1368199) (lf 1368199)) (node (lf 8781505959783715651750) (lf 1135024762163773526) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804116066455) (lf 8191246163922941165590) (lf 135804116066455) (lf 135804116066455)) (lf 3326217)) (node (node (lf 113811198697611) (lf 927853678659469356) (lf 113811198697611) (lf 113811198697611)) (node (lf 33539064438813) (lf 1044959917515800588) (lf 33539064438813) (lf 33539064438813)) (node (lf 107598678076773038304280644) (lf 140751448309840) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359055)) (node (node (lf 32437539397651) (lf 1116988373153300526) (lf 32437539397651) (lf 32437539397651)) (node (lf 1646665) (lf 1022431477776384068) (lf 1646665) (lf 1646665)) (node (lf 8389500973) (lf 1153035866567475262) (lf 8389500973) (lf 8389500973)) (lf 3359103)) (node (node (lf 127005338427555) (lf 126450683035712) (lf 127005338427555) (lf 127005338427555)) (node (lf 131405666967695) (lf 7969660050658608447502) (lf 131405666967695) (lf 131405666967695)) (lf 13872496543862660726840) (lf 102258474057756))) (node (node (node (lf 1253509) (lf 138546787336220) (lf 1253509) (lf 1253509)) (node (lf 97318457376912) (lf 136347495694426) (lf 97318457376912) (lf 97318457376912)) (node (lf 16711885015) (lf 140748227035162) (lf 16711885015) (lf 16711885015)) (lf 3293461)) (node (node (lf 14026940557) (lf 1144031961552699436) (lf 14026940557) (lf 14026940557)) (node (lf 17114325179) (lf 124805308432410) (lf 17114325179) (lf 17114325179)) (node (lf 1908841) (lf 6936804530807277813808) (lf 1908841) (lf 1908841)) (lf 3359067)) (node (node (lf 10805797007) (lf 1135009369000771642) (lf 10805797007) (lf 10805797007)) (node (lf 14564270277) (lf 140752723837016) (lf 14564270277) (lf 14564270277)) (node (lf 16040911055) (lf 8191327260602071187536) (lf 16040911055) (lf 16040911055)) (lf 9060433948)) (node (node (lf 12416524455) (lf 1117019159478976576) (lf 12416524455) (lf 12416524455)) (node (lf 62128917192777) (lf 7010555459613533536270) (lf 62128917192777) (lf 62128917192777)) (lf 1040507) (lf 927837185984806940)))) (node (node (node (node (lf 1138821) (lf 1144016568389681180) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 1035940071327137868) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564352149) (lf 846764700808478740) (lf 14564352149) (lf 14564352149)) (lf 141304358953183)) (node (node (lf 11476787339) (lf 1135043453861691420) (lf 11476787339) (lf 11476787339)) (node (lf 16577257623) (lf 136347495825504) (lf 16577257623) (lf 16577257623)) (node (lf 53332690034775) (lf 140748495519780) (lf 53332690034775) (lf 53332690034775)) (lf 3457325)) (node (node (lf 1253525) (lf 837765195719196718) (lf 1253525) (lf 1253525)) (node (lf 13624729795) (lf 1022424878559035428) (lf 13624729795) (lf 13624729795)) (node (lf 892971) (lf 1153035865627951152) (lf 892971) (lf 892971)) (lf 3539303)) (node (node (lf 999887088542466190) (lf 1026922976333529146) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 5167947789) (lf 855771899526365196) (lf 5167947789) (lf 5167947789)) (lf 2023635) (lf 102263641866298))) (node (node (node (lf 303109) (lf 1026932871938015260) (lf 303109) (lf 303109)) (node (lf 97318524510375) (lf 1117005965339344974) (lf 97318524510375) (lf 97318524510375)) (node (lf 103367511432038389123694614) (lf 1153043560330412052) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17249042680)) (node (node (lf 1171471) (lf 102261024309292) (lf 1171471) (lf 1171471)) (node (lf 94905178115550791936065562) (lf 1022401787203895308) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510338129) (lf 972880884343177276) (lf 6510338129) (lf 6510338129)) (lf 3350935)) (node (node (lf 5973155865) (lf 927837187193028654) (lf 5973155865) (lf 5973155865)) (node (lf 98531217785703672605851654) (lf 1022439173015715888) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859755) (lf 1153030368875036732) (lf 1859755) (lf 1859755)) (lf 3375481)) (node (node (lf 15369314469) (lf 1035941170838618176) (lf 15369314469) (lf 15369314469)) (node (lf 52232104534087) (lf 7674692288364302270476) (lf 52232104534087) (lf 52232104534087)) (lf 16712130775) (lf 1144031962157006934))) (node (node (node (lf 335879) (lf 117654187327516) (lf 335879) (lf 335879)) (node (lf 8781505959233624260750) (lf 117655261151318) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076770979996205891734) (lf 1153040261929697302) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260685)) (node (node (lf 1140973581) (lf 1035940071326973996) (lf 1140973581) (lf 1140973581)) (node (lf 68723839311917) (lf 1022413881966198798) (lf 68723839311917) (lf 68723839311917)) (node (lf 1062975421309026468) (lf 1044957170078908510) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3178833)) (node (node (lf 12550627467) (lf 95665028595758) (lf 12550627467) (lf 12550627467)) (node (lf 7047028807) (lf 140752723673156) (lf 7047028807) (lf 7047028807)) (node (lf 16980484301) (lf 8560289153779092930622) (lf 16980484301) (lf 16980484301)) (lf 3473791)) (node (node (lf 1384489) (lf 139646433181760) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125297862) (lf 6936669404126758780942) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 141303956299961) (lf 117653515894812))) (node (node (node (lf 1384593) (lf 7516979228) (lf 1384593) (lf 1384593)) (node (lf 97318457376912) (lf 1144039658134208602) (lf 97318457376912) (lf 97318457376912)) (node (lf 1117012018962432152) (lf 1153018271965249562) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3277079)) (node (node (lf 1204243) (lf 7516930092) (lf 1204243) (lf 1204243)) (node (lf 1564847) (lf 124805576917028) (lf 1564847) (lf 1564847)) (node (lf 66528037642343) (lf 7674692308155511570480) (lf 66528037642343) (lf 66528037642343)) (lf 3490139)) (node (node (lf 12819112087) (lf 918836585008037946) (lf 12819112087) (lf 12819112087)) (node (lf 15638143177) (lf 140753059471464) (lf 15638143177) (lf 15638143177)) (node (lf 16040714415) (lf 1153049062854688862) (lf 16040714415) (lf 16040714415)) (lf 136347495137287)) (node (node (lf 15637749925) (lf 1135043453861691456) (lf 15637749925) (lf 15637749925)) (node (lf 101553901350691461164236816) (lf 1153018271159943182) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2089211) (lf 1026916379263352860)))) (node (node (node (node (lf 1204359) (lf 6040322076) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 1144026463994642508) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14497235092) (lf 1044923084413141012) (lf 14497235092) (lf 14497235092)) (lf 141304358756543)) (node (node (lf 7453250302387237781643) (lf 95661806960684) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135252279607446) (lf 1144050653250650208) (lf 135252279607446) (lf 135252279607446)) (node (lf 69825498701911) (lf 846773497706807344) (lf 69825498701911) (lf 69825498701911)) (lf 3457327)) (node (node (lf 1252047977019793414) (lf 95663551938606) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1613893) (lf 140752723410980) (lf 1613893) (lf 1613893)) (node (lf 614443) (lf 8560289146082511536176) (lf 614443) (lf 614443)) (lf 3457387)) (node (node (lf 999903581216882830) (lf 1135009369001033786) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 130306155323533) (lf 999887087602483212) (lf 130306155323533) (lf 130306155323533)) (lf 137455464104146) (lf 927853682484691020))) (node (node (node (lf 1351813) (lf 1135019264605519900) (lf 1351813) (lf 1351813)) (node (lf 97318524477583) (lf 113257214640206) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804653084887) (lf 140748227002390) (lf 135804653084887) (lf 135804653084887)) (lf 3514795)) (node (node (lf 81605370723237347941498886) (lf 112155286831148) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1126004373065261210) (lf 1022413881831981068) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1859683) (lf 999903581619077182) (lf 1859683) (lf 1859683)) (lf 3506497)) (node (node (lf 14563877015) (lf 963865983809404974) (lf 14563877015) (lf 14563877015)) (node (lf 118211393151171) (lf 1022424879901212728) (lf 118211393151171) (lf 118211393151171)) (node (lf 9224444023323630321834) (lf 8560262131081817030716) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3473785)) (node (node (lf 88859811084653856798556166) (lf 1144027563506122816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929465358) (lf 8191210129628363997196) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2089207) (lf 138547525812314))) (node (node (node (lf 598033) (lf 1117010363385823260) (lf 598033) (lf 598033)) (node (lf 62125695688749) (lf 8486529212276024311894) (lf 62125695688749) (lf 62125695688749)) (node (lf 53332287348809) (lf 792721505682587674) (lf 53332287348809) (lf 53332287348809)) (lf 3244303)) (node (node (lf 5435957261) (lf 1144026463994478636) (lf 5435957261) (lf 5435957261)) (node (lf 16912982202) (lf 140752723230734) (lf 16912982202) (lf 16912982202)) (node (lf 108203214782563847118798886) (lf 1153024869706203172) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359063)) (node (node (lf 1946378261) (lf 9371981913024715604014) (lf 1946378261) (lf 1946378261)) (node (lf 5973352521) (lf 972891875365814352) (lf 5973352521) (lf 5973352521)) (node (lf 7584210991) (lf 8191291225207982391364) (lf 7584210991) (lf 7584210991)) (lf 2953019399)) (node (node (lf 7046766631) (lf 136347495694400) (lf 7046766631) (lf 7046766631)) (node (lf 8781650092566125265038) (lf 891800696679612430) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 141303956185273) (lf 126450682658844))) (node (node (node (lf 1646761) (lf 1035953265466703900) (lf 1646761) (lf 1646761)) (node (lf 12416491669) (lf 138546787516506) (lf 12416491669) (lf 12416491669)) (node (lf 6510305357) (lf 7674692296060883664922) (lf 6510305357) (lf 6510305357)) (lf 3244315)) (node (node (lf 10134659219) (lf 126450683084844) (lf 10134659219) (lf 10134659219)) (node (lf 35738356260921) (lf 124807187529788) (lf 35738356260921) (lf 35738356260921)) (node (lf 136904835916005) (lf 7674701315354766327856) (lf 136904835916005) (lf 136904835916005)) (lf 3375457)) (node (node (lf 14966841505) (lf 927843784262795322) (lf 14966841505) (lf 14966841505)) (node (lf 6107553867) (lf 1152999579327774732) (lf 6107553867) (lf 6107553867)) (lf 13577312605488510992432) (lf 9060220972)) (node (node (lf 1400875) (lf 8412643151291691417676) (lf 1400875) (lf 1400875)) (node (lf 941365585509941392) (lf 1153025967741452302) (lf 941365585509941392) (lf 941365585509941392)) (lf 141304224653501) (lf 1135002771930857500))))) (node (node (node (node (node (lf 548869) (lf 963872580610506780) (lf 548869) (lf 548869)) (node (lf 11745452195) (lf 963882477960216652) (lf 11745452195) (lf 11745452195)) (node (lf 6107619411) (lf 1153040261392826382) (lf 6107619411) (lf 6107619411)) (lf 2089087)) (node (node (lf 1812062219) (lf 126451354222620) (lf 1812062219) (lf 1812062219)) (node (lf 12617810068) (lf 125351842578528) (lf 12617810068) (lf 12617810068)) (node (lf 8389353501) (lf 8191291202118238208026) (lf 8389353501) (lf 8389353501)) (lf 3309861)) (node (node (lf 14161240211) (lf 1144039658134208556) (lf 14161240211) (lf 14161240211)) (node (lf 1441187619047702584) (lf 124809066578008) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1117020816129425576) (lf 1153029268558086192) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3391845)) (node (node (lf 14966546575) (lf 9298122885732774887482) (lf 14966546575) (lf 14966546575)) (node (lf 13893198019) (lf 6493947545257412608012) (lf 13893198019) (lf 13893198019)) (lf 958547) (lf 6040158215))) (node (node (node (lf 1597579) (lf 136347495432220) (lf 1597579) (lf 1597579)) (node (lf 34637904994343) (lf 1144026463994773580) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232775721031) (lf 7674692292762348781588) (lf 52232775721031) (lf 52232775721031)) (lf 9408965512754617893054)) (node (node (lf 81000834017446539126980612) (lf 95663954444332) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2039993) (lf 9372063007504822370404) (lf 2039993) (lf 2039993)) (node (lf 69825364418639) (lf 140749300826160) (lf 69825364418639) (lf 69825364418639)) (lf 3309881)) (node (node (lf 1761431) (lf 1144009971319963694) (lf 1761431) (lf 1761431)) (node (lf 13758963909) (lf 1044959919260631078) (lf 13758963909) (lf 13758963909)) (node (lf 1941707) (lf 8191291218610912624696) (lf 1941707) (lf 1941707)) (lf 3408241)) (node (node (lf 11476967587) (lf 112156226453568) (lf 11476967587) (lf 11476967587)) (node (lf 1062963875027697804) (lf 6936768482219049484300) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8121147495) (lf 113258624057422))) (node (node (node (lf 581639) (lf 1026933971449659420) (lf 581639) (lf 581639)) (node (lf 96218744414351) (lf 1144027563506401358) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609976631495) (lf 7674692293861860409366) (lf 122609976631495) (lf 122609976631495)) (lf 3227913)) (node (node (lf 13892722831) (lf 7516717100) (lf 13892722831) (lf 13892722831)) (node (lf 35738222026797) (lf 1022431474018287628) (lf 35738222026797) (lf 35738222026797)) (node (lf 1859779) (lf 972891879459455056) (lf 1859779) (lf 1859779)) (lf 3211591)) (node (node (lf 14563942553) (lf 95663954804782) (lf 14563942553) (lf 14563942553)) (node (lf 8486466154191170060422) (lf 1022424880303865918) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194605) (lf 1153029269497610302) (lf 7584194605) (lf 7584194605)) (lf 3416479)) (node (node (lf 127005338443943) (lf 1144031961552699456) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858267791) (lf 1153035863212032012) (lf 114912858267791) (lf 114912858267791)) (lf 66527500640313) (lf 139647037456496))) (node (node (node (lf 1384583) (lf 126450683035676) (lf 1384583) (lf 1384583)) (node (lf 62126769446953) (lf 125351037239386) (lf 62126769446953) (lf 62126769446953)) (node (lf 12691900403601495359512) (lf 972865490777735194) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3195157)) (node (node (lf 14026940559) (lf 117653784674348) (lf 14026940559) (lf 14026940559)) (node (lf 69823216705583) (lf 124805308399638) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870068535266394278) (lf 8191210143922015158310) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227993)) (node (node (lf 4093878293) (lf 102261024358458) (lf 4093878293) (lf 4093878293)) (node (lf 14564270279) (lf 140752723771472) (lf 14564270279) (lf 14564270279)) (node (lf 8523735087) (lf 1153035867104346182) (lf 8523735087) (lf 8523735087)) (lf 9060220956)) (node (node (lf 7046897705) (lf 1117018059967332416) (lf 7046897705) (lf 7046897705)) (node (lf 62128917192783) (lf 8191102044336818536462) (lf 62128917192783) (lf 62128917192783)) (lf 1153058410315055288) (lf 837765192095219740)))) (node (node (node (node (lf 548875) (lf 102262098051100) (lf 548875) (lf 548875)) (node (lf 12550758539) (lf 1135019264605634636) (lf 12550758539) (lf 12550758539)) (node (lf 14430134467) (lf 8191048004439824875540) (lf 14430134467) (lf 14430134467)) (lf 14093884496544365527102)) (node (node (lf 11476770955) (lf 136347495825436) (lf 11476770955) (lf 11476770955)) (node (lf 16577405095) (lf 1117019159478976608) (lf 16577405095) (lf 16577405095)) (node (lf 8389238813) (lf 1153043560733065242) (lf 8389238813) (lf 8389238813)) (lf 3309863)) (node (node (lf 1243006692703223812) (lf 1144052852273938476) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 4765294659) (lf 17181925536) (lf 4765294659) (lf 4765294659)) (node (lf 1117020815994978472) (lf 7969930285327948841008) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3408231)) (node (node (lf 14966841495) (lf 1116994970223067194) (lf 14966841495) (lf 14966841495)) (node (lf 5436448837) (lf 792721504743063564) (lf 5436448837) (lf 5436448837)) (lf 811059) (lf 963865986829303854))) (node (node (node (lf 7158066364012550996100) (lf 963882476215304220) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34637770711055) (lf 9371909873022863589454) (lf 34637770711055) (lf 34637770711055)) (node (lf 103367511432038939215151174) (lf 1153025968144105492) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141304291885304)) (node (node (lf 918813498284261508) (lf 918836583665713196) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 94905178124558541550665770) (lf 1022395190134030348) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17114587343) (lf 140749837697080) (lf 17114587343) (lf 17114587343)) (lf 3473723)) (node (node (lf 5972893719) (lf 918829989012013102) (lf 5972893719) (lf 5972893719)) (node (lf 1630279) (lf 1022431476434206768) (lf 1630279) (lf 1630279)) (node (lf 1958091) (lf 7969849227131725791292) (lf 1958091) (lf 1958091)) (lf 3506545)) (node (node (lf 10773096719422698307588) (lf 113255738097728) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 52232238784583) (lf 1153018271025725452) (lf 52232238784583) (lf 52232238784583)) (lf 7986798679) (lf 117654187327493))) (node (node (node (lf 1630343) (lf 1135020364117164060) (lf 1630343) (lf 1630343)) (node (lf 8781442908838841073806) (lf 1144031961552732246) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076798002144061571270) (lf 8191291199919214952470) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178765)) (node (node (lf 13892968591) (lf 963882476215304236) (lf 13892968591) (lf 13892968591)) (node (lf 68723570860077) (lf 140752723214348) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307766132901) (lf 999917875270238296) (lf 130307766132901) (lf 130307766132901)) (lf 3440975)) (node (node (lf 50031738724379) (lf 1135002771931217966) (lf 50031738724379) (lf 50031738724379)) (node (lf 4899528773) (lf 1022435875822960708) (lf 4899528773) (lf 4899528773)) (node (lf 7315497005) (lf 8191327250706466537534) (lf 7315497005) (lf 7315497005)) (lf 3383707)) (node (node (lf 15503515811) (lf 7516930112) (lf 15503515811) (lf 15503515811)) (node (lf 122609439694991) (lf 6936651389728249266190) (lf 122609439694991) (lf 122609439694991)) (lf 13872496542763149099064) (lf 4295327772))) (node (node (node (lf 1384581) (lf 139646433181724) (lf 1384581) (lf 1384581)) (node (lf 11879694504) (lf 138546787385434) (lf 11879694504) (lf 11879694504)) (node (lf 14564384921) (lf 6936768489915630878746) (lf 14564384921) (lf 14564384921)) (lf 3162391)) (node (node (lf 11879587985) (lf 6443188268) (lf 11879587985) (lf 11879587985)) (node (lf 12819325103) (lf 1022413882771505178) (lf 12819325103) (lf 12819325103)) (node (lf 62129454243941) (lf 8191183127821809025072) (lf 62129454243941) (lf 62129454243941)) (lf 3391835)) (node (node (lf 12819112091) (lf 1144016568389730362) (lf 12819112091) (lf 12819112091)) (node (lf 15638012101) (lf 1044959923018727518) (lf 15638012101) (lf 15638012101)) (node (lf 16040911023) (lf 8560262142076933308496) (lf 16040911023) (lf 16040911023)) (lf 9060483100)) (node (node (lf 15637749927) (lf 1144040757645852736) (lf 15637749927) (lf 15637749927)) (node (lf 101553310987325458780586000) (lf 7674638246268285353998) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1007707) (lf 963865983540641820)))) (node (node (node (node (lf 1204357) (lf 112155286831132) (lf 1204357) (lf 1204357)) (node (lf 33538393350157) (lf 112157703012428) (lf 33538393350157) (lf 33538393350157)) (node (lf 14161584277) (lf 855771900063236116) (lf 14161584277) (lf 14161584277)) (lf 141304358953151)) (node (node (lf 13624270987) (lf 1144050653250650140) (lf 13624270987) (lf 13624270987)) (node (lf 104465954029718) (lf 138546787516512) (lf 104465954029718) (lf 104465954029718)) (node (lf 53332690034767) (lf 936839992696242214) (lf 53332690034767) (lf 53332690034767)) (lf 3522861)) (node (node (lf 1237015) (lf 918829986595995694) (lf 1237015) (lf 1237015)) (node (lf 14161600707) (lf 1022425978070679588) (lf 14161600707) (lf 14161600707)) (node (lf 909387) (lf 8191327243009885143088) (lf 909387) (lf 909387)) (lf 3309929)) (node (node (lf 999903581619568790) (lf 1035930175722487866) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 114912724082829) (lf 882793497290637324) (lf 114912724082829) (lf 114912724082829)) (lf 2056419) (lf 9060614208))) (node (node (node (lf 565253) (lf 1035940071326973980) (lf 565253) (lf 565253)) (node (lf 105015240155307) (lf 1135020364117262414) (lf 105015240155307) (lf 105015240155307)) (node (lf 122610110882003) (lf 1153049057888632852) (lf 122610110882003) (lf 122610110882003)) (lf 3195139)) (node (node (lf 43433863553039) (lf 102262098051116) (lf 43433863553039) (lf 43433863553039)) (node (lf 105016045559963) (lf 124805308317708) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690018385) (lf 140750106132540) (lf 53332690018385) (lf 53332690018385)) (lf 3375425)) (node (node (lf 10268893333) (lf 8486430111093989425198) (lf 10268893333) (lf 10268893333)) (node (lf 113812943986883) (lf 1044959919931719728) (lf 113812943986883) (lf 113812943986883)) (node (lf 2056395) (lf 8191291220809935880252) (lf 2056395) (lf 2056395)) (lf 3408249)) (node (node (lf 1026913085091496068) (lf 113257214492736) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 52232104534031) (lf 1153024868095590412) (lf 52232104534031) (lf 52232104534031)) (lf 2040055) (lf 9060483162))) (node (node (node (lf 598023) (lf 1026938369496236060) (lf 598023) (lf 598023)) (node (lf 1450033) (lf 1117010363385905238) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061472918) (lf 1153043560464629782) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326221)) (node (node (lf 3288473615) (lf 112157702848556) (lf 3288473615) (lf 3288473615)) (node (lf 68723839311901) (lf 1022424877082640398) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892455) (lf 140752387833950) (lf 1892455) (lf 1892455)) (lf 3244369)) (node (node (lf 102264984453258) (lf 1116988373153349678) (lf 102264984453258) (lf 102264984453258)) (node (lf 5436416069) (lf 1022431477910601798) (lf 5436416069) (lf 5436416069)) (node (lf 7584211047) (lf 1153043563148984382) (lf 7584211047) (lf 7584211047)) (lf 3506559)) (node (node (lf 2751782949) (lf 125351037239360) (lf 2751782949) (lf 2751782949)) (node (lf 8191291231262545068174) (lf 7969687072256372719630) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 136905775456473) (lf 6040158236))) (node (node (node (lf 1646737) (lf 136347495694364) (lf 1646737) (lf 1646737)) (node (lf 11879645328) (lf 126451354222682) (lf 11879645328) (lf 11879645328)) (node (lf 6376087579) (lf 6936804518712649908250) (lf 6376087579) (lf 6376087579)) (lf 3293463)) (node (node (lf 1543675923) (lf 138546787336236) (lf 1543675923) (lf 1543675923)) (node (lf 17114325167) (lf 124805711134758) (lf 17114325167) (lf 17114325167)) (node (lf 66527500754985) (lf 8191201142220318539824) (lf 66527500754985) (lf 66527500754985)) (lf 3539291)) (node (node (lf 14966595735) (lf 918836586081779770) (lf 14966595735) (lf 14966595735)) (node (lf 1663051) (lf 720654015100207116) (lf 1663051) (lf 1663051)) (lf 62129722695761) (lf 138547525812252)) (node (node (lf 12416589993) (lf 1144052852273938496) (lf 12416589993) (lf 12416589993)) (node (lf 114912858317001) (lf 1153022669206519822) (lf 114912858317001) (lf 114912858317001)) (lf 2056379) (lf 1035923578652311580)))) (node (node (node (node (lf 1335431) (lf 6442975260) (lf 1335431) (lf 1335431)) (node (lf 90673421184014633310388236) (lf 8486529206778466173004) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 118761350267028) (lf 140748226986004) (lf 118761350267028) (lf 118761350267028)) (lf 9445881521099734106334)) (node (node (lf 1155085) (lf 918829986595848236) (lf 1155085) (lf 1155085)) (node (lf 135252682260630) (lf 1144052852273938528) (lf 135252682260630) (lf 135252682260630)) (node (lf 69825498701903) (lf 855780696961564720) (lf 69825498701903) (lf 69825498701903)) (lf 3522863)) (node (node (lf 1252047976952643590) (lf 95663954591790) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 11953832472922519257092) (lf 1022413883576811558) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 109412288176133264657432618) (lf 1153043562209460272) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3506539)) (node (node (lf 10805772432) (lf 1144016568389992506) (lf 10805772432) (lf 10805772432)) (node (lf 130305886822541) (lf 1044923083876270092) (lf 130305886822541) (lf 130305886822541)) (lf 8389599349) (lf 963883579015348302))) (node (node (node (lf 1613957) (lf 1144026463994478620) (lf 1613957) (lf 1613957)) (node (lf 131403519221927) (lf 1117005965339394126) (lf 131403519221927) (lf 131403519221927)) (node (lf 122610110881943) (lf 6936768487716607623190) (lf 122610110881943) (lf 122610110881943)) (lf 3547567)) (node (node (lf 9961593105863934074886) (lf 113254932676652) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 9224227824150619963546) (lf 1022418279878557708) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 827491) (lf 140750240350270) (lf 827491) (lf 827491)) (lf 3522881)) (node (node (lf 10805780629) (lf 963865984212058158) (lf 10805780629) (lf 10805780629)) (node (lf 127007486173379) (lf 1022439173552586808) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941613) (lf 1153040264479834172) (lf 1941613) (lf 1941613)) (lf 3187075)) (node (node (lf 10847144904496058220550) (lf 117653784674368) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100949364644900102929432590) (lf 1153025967607234572) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16577781975) (lf 126452897726560))) (node (node (node (lf 598057) (lf 1135024762163740700) (lf 598057) (lf 598057)) (node (lf 62126769446959) (lf 1144031961552912470) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526963769431) (lf 828750302701617178) (lf 66526963769431) (lf 66526963769431)) (lf 3260687)) (node (node (lf 5436219409) (lf 113255738097708) (lf 5436219409) (lf 5436219409)) (node (lf 1564735) (lf 140754333843470) (lf 1564735) (lf 1564735)) (node (lf 108203214782563297027211302) (lf 1153025969217847332) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3424599)) (node (node (lf 33537051025421) (lf 1135002771931398190) (lf 33537051025421) (lf 33537051025421)) (node (lf 7047094345) (lf 1022435876628267088) (lf 7047094345) (lf 7047094345)) (node (lf 8523735143) (lf 8560226106682844512324) (lf 8523735143) (lf 8523735143)) (lf 9060057116)) (node (node (lf 3825541157) (lf 138546787385408) (lf 3825541157) (lf 3825541157)) (node (lf 8781650092016033906830) (lf 936836692953399310) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 141303956054201) (lf 7516553244))) (node (node (node (lf 7379454317793767374980) (lf 125351842578460) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12684927125) (lf 139646433362010) (lf 12684927125) (lf 12684927125)) (node (lf 8389402715) (lf 1153024869035114522) (lf 8389402715) (lf 8389402715)) (lf 3277083)) (node (node (lf 10403094675) (lf 7516979244) (lf 10403094675) (lf 10403094675)) (node (lf 35738356260913) (lf 124807321747518) (lf 35738356260913) (lf 35738356260913)) (node (lf 136904835915945) (lf 7969849220534656024624) (lf 136904835915945) (lf 136904835915945)) (lf 3473761)) (node (node (lf 10403111055) (lf 927843785336537146) (lf 10403111055) (lf 10403111055)) (node (lf 5302214667) (lf 720657313635139596) (lf 5302214667) (lf 5302214667)) (lf 13577312605488510795824) (lf 112155286667269)) (node (node (lf 3154485291) (lf 9150512914241415659596) (lf 3154485291) (lf 3154485291)) (node (lf 114912791199888) (lf 1153030365788028942) (lf 114912791199888) (lf 114912791199888)) (lf 140754468946156) (lf 1144009971319816220))))) (node (node (node (node (node (lf 90119) (lf 102260621656092) (lf 90119) (lf 90119)) (node (lf 12550791339) (lf 112156629221452) (lf 12550791339) (lf 12550791339)) (node (lf 1761491) (lf 1153043559927758862) (lf 1761491) (lf 1761491)) (lf 14093884496544902529118)) (node (node (lf 2885804043) (lf 1117019159478976540) (lf 2885804043) (lf 2885804043)) (node (lf 12819308695) (lf 1117018059967332448) (lf 12819308695) (lf 12819308695)) (node (lf 8389402701) (lf 8560226083593100328986) (lf 8389402701) (lf 8389402701)) (lf 3162407)) (node (node (lf 945840594210685075) (lf 1144040757645852716) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1441187619047702576) (lf 124809469231198) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1049465172316979368) (lf 7674737344151785357360) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3424613)) (node (node (lf 14966841499) (lf 102261024571450) (lf 14966841499) (lf 14966841499)) (node (lf 13893197963) (lf 6936669403027247153164) (lf 13893197963) (lf 13893197963)) (lf 958515) (lf 7516553223))) (node (node (node (lf 1335443) (lf 138546787123228) (lf 1335443) (lf 1335443)) (node (lf 26941189316623) (lf 963883575995449422) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232775720983) (lf 1153024868632461332) (lf 52232775720983) (lf 52232775720983)) (lf 141304359002361)) (node (node (lf 81000834017453136196747268) (lf 1135002771930857516) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16711622809) (lf 9298276032309361573990) (lf 16711622809) (lf 16711622809)) (node (lf 140202699579599) (lf 936849888300892216) (lf 140202699579599) (lf 140202699579599)) (lf 3326265)) (node (node (lf 1253401) (lf 7600977388355065577518) (lf 1253401) (lf 1253401)) (node (lf 125907840344261) (lf 855780692867924016) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941675) (lf 1153040264211398712) (lf 1941675) (lf 1941675)) (lf 3441009)) (node (node (lf 11476983971) (lf 112156629106752) (lf 11476983971) (lf 11476983971)) (node (lf 1062962225558880396) (lf 7010555458514021908492) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8121147479) (lf 113258758275150))) (node (node (node (lf 1171591) (lf 1035941170838618140) (lf 1171591) (lf 1171591)) (node (lf 131403384938639) (lf 117654187360342) (lf 131403384938639) (lf 131403384938639)) (node (lf 118211661586583) (lf 1153024868766679062) (lf 118211661586583) (lf 118211661586583)) (lf 3260681)) (node (node (lf 11745222795) (lf 138546787123244) (lf 11745222795) (lf 11745222795)) (node (lf 35738222026781) (lf 1022435872064864268) (lf 35738222026781) (lf 35738222026781)) (node (lf 1859747) (lf 999913477223727184) (lf 1859747) (lf 1859747)) (lf 3260743)) (node (node (lf 14564139161) (lf 1026916379263713326) (lf 14564139161) (lf 14564139161)) (node (lf 8486466157489772093574) (lf 1130525565012131902) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8389501029) (lf 8191291221909447508030) (lf 8389501029) (lf 8389501029)) (lf 3441021)) (node (node (lf 15503532199) (lf 6443188288) (lf 15503532199) (lf 15503532199)) (node (lf 131406606508239) (lf 1153043559793541132) (lf 131406606508239) (lf 131406606508239)) (lf 13872496543863466164312) (lf 1144050653250650119))) (node (node (node (lf 1646727) (lf 7516930076) (lf 1646727) (lf 1646727)) (node (lf 62126769446929) (lf 126450683084890) (lf 62126769446929) (lf 62126769446929)) (node (lf 12691900407449987383320) (lf 999887088542007322) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3227925)) (node (node (lf 10805715085) (lf 117654187327532) (lf 10805715085) (lf 10805715085)) (node (lf 12819325103) (lf 1022413882503069718) (lf 12819325103) (lf 12819325103)) (node (lf 9076843046387410583718) (lf 1153025969352065062) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277145)) (node (node (lf 4093878285) (lf 102262098100282) (lf 4093878285) (lf 4093878285)) (node (lf 15638012103) (lf 1022439175700070488) (lf 15638012103) (lf 15638012103)) (node (lf 7449731119) (lf 8191327255104513048646) (lf 7449731119) (lf 7449731119)) (lf 112159246352412)) (node (node (lf 11342766245) (lf 1144039658134208576) (lf 11342766245) (lf 11342766245)) (node (lf 62127843418185) (lf 1153012773601722382) (lf 62127843418185) (lf 62127843418185)) (lf 1121531562716496056) (lf 95661806960668)))) (node (node (node (node (lf 548883) (lf 1116994970222805020) (lf 548883) (lf 548883)) (node (lf 837765199679471754) (lf 1144026463994593356) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14430134419) (lf 1153006176934510612) (lf 14430134419) (lf 14430134419)) (lf 115457101795695841518534718)) (node (node (lf 13624254603) (lf 138546787516444) (lf 13624254603) (lf 13624254603)) (node (lf 12819161239) (lf 1135033558256894048) (lf 12819161239) (lf 12819161239)) (node (lf 1567320846488928284) (lf 1153049058291286042) (lf 1567320846488928284) (lf 1567320846488928284)) (lf 3375405)) (node (node (lf 1243008891927830532) (lf 837765194242801710) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 13356277955) (lf 1022408385884373028) (lf 13356277955) (lf 13356277955)) (node (lf 909421) (lf 8191291214212866113584) (lf 909421) (lf 909421)) (lf 3424615)) (node (node (lf 14966841487) (lf 1135009369000984634) (lf 14966841487) (lf 14966841487)) (node (lf 44535388872717) (lf 828750301762093068) (lf 44535388872717) (lf 44535388872717)) (lf 679987) (lf 95666572230702))) (node (node (node (lf 106501) (lf 112156226453532) (lf 106501) (lf 106501)) (node (lf 91277957943850287122169894) (lf 113256140849230) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103367511432038939215151126) (lf 8191291198819703324692) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249059068)) (node (node (lf 112159649513604) (lf 927843783054671916) (lf 112159649513604) (lf 112159649513604)) (node (lf 94905178124558541550665754) (lf 1022398488668962828) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139652943757518) (lf 855787294031331388) (lf 139652943757518) (lf 139652943757518)) (lf 3506491)) (node (node (lf 3825410069) (lf 7896134300734210031662) (lf 3825410069) (lf 3825410069)) (node (lf 56630687948871) (lf 1022435874480783408) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958059) (lf 1153025970828460092) (lf 1958059) (lf 1958059)) (lf 3539313)) (node (node (lf 10773348921001831055364) (lf 113256140750912) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535523106831) (lf 6936804511016068513804) (lf 44535523106831) (lf 44535523106831)) (lf 17114800375) (lf 117654187327495))) (node (node (node (lf 139271) (lf 1144027563506122780) (lf 139271) (lf 139271)) (node (lf 8781505959783715651726) (lf 1026938369496318038) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8191327264458147414166) (lf 8560226081394077073430) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195149)) (node (node (lf 7600842263877932630150) (lf 112156226453548) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723570860061) (lf 1022398488803180558) (lf 68723570860061) (lf 68723570860061)) (node (lf 1062977070778040516) (lf 1044953871544025176) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3457359)) (node (node (lf 10404368996933625331722) (lf 1144009971320176686) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 5436416071) (lf 1022439174357893188) (lf 5436416071) (lf 5436416071)) (node (lf 16980484325) (lf 8560262132181328658494) (lf 16980484325) (lf 16980484325)) (lf 3408255)) (node (node (lf 15503581351) (lf 136347495645248) (lf 15503581351) (lf 15503581351)) (node (lf 122609439662223) (lf 8191029986742780477454) (lf 122609439662223) (lf 122609439662223)) (lf 141303956300009) (lf 112155286667292))) (node (node (node (lf 1646725) (lf 125351037239324) (lf 1646725) (lf 1646725)) (node (lf 97318457376912) (lf 139646433230938) (lf 97318457376912) (lf 97318457376912)) (node (lf 16711885001) (lf 7010555466210603302938) (lf 16711885001) (lf 16711885001)) (lf 3211543)) (node (node (lf 14027071633) (lf 125351037190188) (lf 14027071633) (lf 14027071633)) (node (lf 140200551866543) (lf 1022424877887946778) (lf 140200551866543) (lf 140200551866543)) (node (lf 66527500755045) (lf 1153022671488221232) (lf 66527500755045) (lf 66527500755045)) (lf 3440987)) (node (node (lf 14966595739) (lf 7600977394952135344186) (lf 14966595739) (lf 14966595739)) (node (lf 14564335817) (lf 140752723886174) (lf 14564335817) (lf 14564335817)) (node (lf 17114718415) (lf 8560289163674697580624) (lf 17114718415) (lf 17114718415)) (lf 126450682527751)) (node (node (lf 11879653541) (lf 138546787516480) (lf 11879653541) (lf 11879653541)) (node (lf 101553901283135817486237712) (lf 8191147080333092323342) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1007675) (lf 95663551791132)))) (node (node (node (node (lf 1597573) (lf 113254932676636) (lf 1597573) (lf 1597573)) (node (lf 33538124849165) (lf 1117004865827766348) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564237461) (lf 936836693356052500) (lf 14564237461) (lf 14564237461)) (lf 141304358887647)) (node (node (lf 11476885643) (lf 1144052852273938460) (lf 11476885643) (lf 11476885643)) (node (lf 135252682408102) (lf 139646433362016) (lf 135252682408102) (lf 135252682408102)) (node (lf 69825498701915) (lf 972868789715271718) (lf 69825498701915) (lf 69825498701915)) (lf 3359023)) (node (node (lf 1252013892092182534) (lf 927837185984954414) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 14161633475) (lf 1022439172210409508) (lf 14161633475) (lf 14161633475)) (node (lf 909355) (lf 8560262124484747264048) (lf 909355) (lf 909355)) (lf 3359083)) (node (node (lf 999903581619568782) (lf 102262098362426) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 112713566560397) (lf 936836692819181580) (lf 112713566560397) (lf 112713566560397)) (lf 2056403) (lf 136347495432199))) (node (node (node (lf 1155205) (lf 112157702848540) (lf 1155205) (lf 1155205)) (node (lf 97318524510351) (lf 1144027563506221134) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311441748167) (lf 6936669408524805292054) (lf 119311441748167) (lf 119311441748167)) (lf 3326211)) (node (node (lf 9961448974183116652550) (lf 1135009369000722476) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103916399583387) (lf 1022407284762116108) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510288977) (lf 936853186835775550) (lf 6510288977) (lf 6510288977)) (lf 3408193)) (node (node (lf 10805780631) (lf 927837188266770478) (lf 10805780631) (lf 10805780631)) (node (lf 118211393167559) (lf 140752723509296) (lf 118211393167559) (lf 118211393167559)) (node (lf 2056363) (lf 8560226102284798001212) (lf 2056363) (lf 2056363)) (lf 3424633)) (node (node (lf 1368103) (lf 1117005965339246656) (lf 1368103) (lf 1368103)) (node (lf 52232104501263) (lf 7674701295563557027852) (lf 52232104501263) (lf 52232104501263)) (lf 17114783975) (lf 9060614234))) (node (node (node (lf 204817) (lf 1035945568885194780) (lf 204817) (lf 204817)) (node (lf 26941189365801) (lf 1135024762163822678) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076798001593970114710) (lf 1153049058022850582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162383)) (node (node (lf 5435957263) (lf 1117004865827602476) (lf 5435957263) (lf 5435957263)) (node (lf 68723570745373) (lf 1022431474152505358) (lf 68723570745373) (lf 68723570745373)) (node (lf 57731273252903) (lf 140753058922600) (lf 57731273252903) (lf 57731273252903)) (lf 3260753)) (node (node (lf 15944730714125) (lf 1135002771931267118) (lf 15944730714125) (lf 15944730714125)) (node (lf 5973286981) (lf 1022439174492110918) (lf 5973286981) (lf 5973286981)) (node (lf 8523751535) (lf 1153049060707205182) (lf 8523751535) (lf 8523751535)) (lf 3539327)) (node (node (lf 3288670247) (lf 126450683084864) (lf 3288670247) (lf 3288670247)) (node (lf 8781587041621250719886) (lf 747685508603494414) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 136905775325369) (lf 6442811420))) (node (node (node (lf 1384601) (lf 138546787385372) (lf 1384601) (lf 1384601)) (node (lf 12685090981) (lf 1135033558256894042) (lf 12685090981) (lf 12685090981)) (node (lf 6107521051) (lf 1153022670011826202) (lf 6107521051) (lf 6107521051)) (lf 3326231)) (node (node (lf 1812111379) (lf 139646433181740) (lf 1812111379) (lf 1812111379)) (node (lf 2089151) (lf 124806382223408) (lf 2089151) (lf 2089151)) (node (lf 66528037642341) (lf 8560136023695180660784) (lf 66528037642341) (lf 66528037642341)) (lf 3277149)) (node (node (lf 12819112079) (lf 9371864826031473524794) (lf 12819112079) (lf 12819112079)) (node (lf 5302231115) (lf 6936615359831718608908) (lf 5302231115) (lf 5302231115)) (lf 62129454063665) (lf 139647037456412)) (node (node (lf 15637815465) (lf 927853679464792140) (lf 15637815465) (lf 15637815465)) (node (lf 114912858316945) (lf 1153024868229808142) (lf 114912858316945) (lf 114912858316945)) (lf 2072701) (lf 95665028186140)))) (node (node (node (node (lf 1597575) (lf 125351036977180) (lf 1597575) (lf 1597575)) (node (lf 90673421238059478307651596) (lf 9150611993433217990732) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14094467220) (lf 7010555462912068419604) (lf 14094467220) (lf 14094467220)) (lf 9445881521099734106302)) (node (node (lf 42334217805837) (lf 927837185984806956) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515577) (lf 9298194966416557129828) (lf 1515577) (lf 1515577)) (node (lf 52232909938767) (lf 936845490254381104) (lf 52232909938767) (lf 52232909938767)) (lf 3178801)) (node (node (lf 1253527) (lf 1026916379263500334) (lf 1253527) (lf 1253527)) (node (lf 11953940561512800755716) (lf 1022424878693253158) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1958125) (lf 1153049059767681072) (lf 1958125) (lf 1958125)) (lf 3539307)) (node (node (lf 1335331) (lf 9298276008120105762874) (lf 1335331) (lf 1335331)) (node (lf 1062963875027697860) (lf 140748226920460) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 8121131109) (lf 113258758094926))) (node (node (node (lf 122887) (lf 963883575726948380) (lf 122887) (lf 122887)) (node (lf 105015240155279) (lf 1135020364117311566) (lf 105015240155279) (lf 105015240155279)) (node (lf 135804250415303) (lf 7674638250666331865110) (lf 135804250415303) (lf 135804250415303)) (lf 3383707)) (node (node (lf 9961593105863866925062) (lf 117653516058668) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1126003273486385306) (lf 1022421578413490188) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 843875) (lf 936856485370658884) (lf 843875) (lf 843875)) (lf 3547567)) (node (node (lf 12416393365) (lf 963865985285799982) (lf 12416393365) (lf 12416393365)) (node (lf 127008023109831) (lf 1130517868296405052) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584194661) (lf 8560289152679581302844) (lf 7584194661) (lf 7584194661)) (lf 3219847)) (node (node (lf 10847144907794660253702) (lf 117654187327552) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 100949364644899552838074382) (lf 8191237151226128269324) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2023655) (lf 138547525812320))) (node (node (node (lf 79791760605869320014184452) (lf 1144031961552699420) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 35737416605737) (lf 9298276023513268551766) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287348761) (lf 846764701211131930) (lf 53332287348761) (lf 53332287348761)) (lf 3293455)) (node (node (lf 9731956877) (lf 113256140750892) (lf 9731956877) (lf 9731956877)) (node (lf 35738356244527) (lf 124805308383252) (lf 35738356244527) (lf 35738356244527)) (node (lf 128108608413863) (lf 8191147093527231856678) (lf 128108608413863) (lf 128108608413863)) (lf 3473751)) (node (node (lf 1946378253) (lf 1144009971320356910) (lf 1946378253) (lf 1946378253)) (node (lf 7047159881) (lf 972891876976427088) (lf 7047159881) (lf 7047159881)) (node (lf 7449927759) (lf 1153035866970128452) (lf 7449927759) (lf 7449927759)) (lf 95666437472284)) (node (node (lf 7046766629) (lf 139646433230912) (lf 7046766629) (lf 7046766629)) (node (lf 1712209) (lf 972865489972428814) (lf 1712209) (lf 1712209)) (lf 136904835801273) (lf 136347495268380))) (node (node (node (lf 1138699) (lf 1117018059967332380) (lf 1138699) (lf 1138699)) (node (lf 12617973924) (lf 1135043453861691482) (lf 12617973924) (lf 12617973924)) (node (lf 6510305309) (lf 7674701303260138422298) (lf 6510305309) (lf 6510305309)) (lf 3195173)) (node (node (lf 14161191059) (lf 136347495694380) (lf 14161191059) (lf 14161191059)) (node (lf 35738356228145) (lf 124807724400708) (lf 35738356228145) (lf 35738356228145)) (node (lf 136904835899593) (lf 8191210149419573297200) (lf 136904835899593) (lf 136904835899593)) (lf 3490145)) (node (node (lf 12819062935) (lf 9150512904345811009594) (lf 12819062935) (lf 12819062935)) (node (lf 13893214411) (lf 8191020978444014092300) (lf 13893214411) (lf 13893214411)) (lf 13577312605488242360368) (lf 112155286667271)) (node (node (lf 3020251171) (lf 9371873843126332932172) (lf 3020251171) (lf 3020251171)) (node (lf 114912791167120) (lf 8191291195521168441358) (lf 114912791167120) (lf 114912791167120)) (lf 1153060609606910140) (lf 102258876825628))))) (node (node (node (node (node (lf 155655) (lf 102261024309276) (lf 155655) (lf 155655)) (node (lf 11745452171) (lf 1026932871938129996) (lf 11745452171) (lf 11745452171)) (node (lf 1728707) (lf 1153049057485979662) (lf 1728707) (lf 1728707)) (lf 14093884496544902529086)) (node (node (lf 9597722763) (lf 1135033558256893980) (lf 9597722763) (lf 9597722763)) (node (lf 16577454265) (lf 1144039658134208608) (lf 16577454265) (lf 16577454265)) (node (lf 6510190621) (lf 1153035864151556122) (lf 6510190621) (lf 6510190621)) (lf 3211559)) (node (node (lf 1220629) (lf 138546787516460) (lf 1220629) (lf 1220629)) (node (lf 1441187618913452080) (lf 127558583844968) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 9150634525732254580904) (lf 7969885249331675054128) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457381)) (node (node (lf 12819030159) (lf 1035930175722438714) (lf 12819030159) (lf 12819030159)) (node (lf 1679437) (lf 8191048000041778364428) (lf 1679437) (lf 1679437)) (lf 974947) (lf 9060614188))) (node (node (node (lf 1597587) (lf 139646432968732) (lf 1597587) (lf 1597587)) (node (lf 34637904994319) (lf 963883576398102606) (lf 34637904994319) (lf 34637904994319)) (node (lf 48934106488855) (lf 7674701299961603538964) (lf 48934106488855) (lf 48934106488855)) (lf 141304291885304)) (node (node (lf 81000834017453136398098436) (lf 1144009971319816236) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1531963) (lf 9372063008604333998182) (lf 1531963) (lf 1531963)) (node (lf 14967038159) (lf 972878685319921720) (lf 14967038159) (lf 14967038159)) (lf 3359035)) (node (node (lf 1677910037) (lf 918829987535618094) (lf 1677910037) (lf 1677910037)) (node (lf 15369609413) (lf 1022424879364341808) (lf 15369609413) (lf 15369609413)) (node (lf 1958115) (lf 8560289150480558047288) (lf 1958115) (lf 1958115)) (lf 3457393)) (node (node (lf 1017906985415508131) (lf 112157702848576) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 1062963875027648652) (lf 7231916387398939181068) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 8523800679) (lf 1144027564110495822))) (node (node (node (lf 1237127) (lf 113257214492700) (lf 1237127) (lf 1237127)) (node (lf 7010555477762724118670) (lf 117655261102166) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609976533143) (lf 1153025968278323222) (lf 122609976533143) (lf 122609976533143)) (lf 3293449)) (node (node (lf 13892706443) (lf 139646432968748) (lf 13892706443) (lf 13892706443)) (node (lf 68723839311931) (lf 1022439170599796748) (lf 68723839311931) (lf 68723839311931)) (node (lf 57731139018789) (lf 1044949473497514064) (lf 57731139018789) (lf 57731139018789)) (lf 3342663)) (node (node (lf 1269787) (lf 95665028546606) (lf 1269787) (lf 1269787)) (node (lf 8486466157489704943750) (lf 1022425980218163268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315693613) (lf 8560226103384309628990) (lf 7315693613) (lf 7315693613)) (lf 3473789)) (node (node (lf 11745419427) (lf 125351037190208) (lf 11745419427) (lf 11745419427)) (node (lf 122609573945487) (lf 1153049057351761932) (lf 122609573945487) (lf 122609573945487)) (lf 13872496543863466164280) (lf 95660598984732))) (node (node (node (lf 1187973) (lf 136347495645212) (lf 1187973) (lf 1187973)) (node (lf 91882494649641645491159056) (lf 7516979290) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14564384969) (lf 1044923084815794202) (lf 14564384969) (lf 14564384969)) (lf 3277077)) (node (node (lf 11879456909) (lf 117655261069356) (lf 11879456909) (lf 11879456909)) (node (lf 1564859) (lf 1022424877619511318) (lf 1564859) (lf 1564859)) (node (lf 9076870067985174806694) (lf 8560226090190170095654) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342681)) (node (node (lf 10805797015) (lf 1116994970222854202) (lf 10805797015) (lf 10805797015)) (node (lf 14027399365) (lf 1044959922616074328) (lf 14027399365) (lf 14027399365)) (node (lf 17114718439) (lf 1153043563685855302) (lf 17114718439) (lf 17114718439)) (lf 113258757996572)) (node (node (lf 11879653543) (lf 126451354222656) (lf 11879653543) (lf 11879653543)) (node (lf 62128917192781) (lf 6936768483318561112078) (lf 62128917192781) (lf 62128917192781)) (lf 1024123) (lf 918829986595848220)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135009369000722460) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538393350181) (lf 1026932871938179148) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564352197) (lf 792721505279934484) (lf 14564352197) (lf 14564352197)) (lf 141304358953199)) (node (node (lf 10403045515) (lf 139646433361948) (lf 10403045515) (lf 10403045515)) (node (lf 16577454231) (lf 1144040757645852768) (lf 16577454231) (lf 16577454231)) (node (lf 1826911) (lf 855774099891798052) (lf 1826911) (lf 1826911)) (lf 3391789)) (node (node (lf 1220755) (lf 837765194645454894) (lf 1220755) (lf 1220755)) (node (lf 13624713411) (lf 1022413883442593828) (lf 13624713411) (lf 13624713411)) (node (lf 893003) (lf 8560226095687728234544) (lf 893003) (lf 893003)) (lf 3457383)) (node (node (lf 855771900466610318) (lf 1144016568389943354) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 5436448781) (lf 846764700271607820) (lf 5436448781) (lf 5436448781)) (lf 2023651) (lf 1116988373152940039))) (node (node (node (lf 172037) (lf 112156629106716) (lf 172037) (lf 172037)) (node (lf 91277957943850287122169870) (lf 113257214591054) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 103367511432038939215052822) (lf 1153035863748902932) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 17249059064)) (node (node (lf 112159850864772) (lf 102260621656108) (lf 112159850864772) (lf 112159850864772)) (node (lf 94905178124558541550600218) (lf 1022399588180606988) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510338137) (lf 936852087324147772) (lf 6510338137) (lf 6510338137)) (lf 3522875)) (node (node (lf 5972893717) (lf 927837186790375470) (lf 5972893717) (lf 5972893717)) (node (lf 98530627489893313900199942) (lf 999895880944042032) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859787) (lf 1153029269363392572) (lf 1859787) (lf 1859787)) (lf 3252619)) (node (node (lf 15369281699) (lf 1026933971449659456) (lf 15369281699) (lf 15369281699)) (node (lf 52232238784527) (lf 7010609501709550452748) (lf 52232238784527) (lf 52232238784527)) (lf 16712130791) (lf 117656804655190))) (node (node (node (lf 204807) (lf 117653784674332) (lf 204807) (lf 204807)) (node (lf 8781505959783715618958) (lf 1035945568885276758) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9076798002144061571222) (lf 1153035863883120662) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3244301)) (node (node (lf 1187857) (lf 112156629106732) (lf 1187857) (lf 1187857)) (node (lf 35738221912093) (lf 124805308334094) (lf 35738221912093) (lf 35738221912093)) (node (lf 1062977070778040484) (lf 140751985180760) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3490127)) (node (node (lf 12550627475) (lf 1035923578652721198) (lf 12550627475) (lf 12550627475)) (node (lf 5973286983) (lf 1044959921273897028) (lf 5973286983) (lf 5973286983)) (node (lf 15906676941) (lf 1153040264614051902) (lf 15906676941) (lf 15906676941)) (lf 3441023)) (node (node (lf 8486285992611741450374) (lf 138546787336256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131406606491791) (lf 1153003977508569102) (lf 131406606491791) (lf 131406606491791)) (lf 141303956299993) (lf 113254932512796))) (node (node (node (lf 1253521) (lf 126450683084828) (lf 1253521) (lf 1253521)) (node (lf 11879694480) (lf 125351842578522) (lf 11879694480) (lf 11879694480)) (node (lf 16711884953) (lf 7969786158045244817434) (lf 16711884953) (lf 16711884953)) (lf 3227927)) (node (node (lf 14027202705) (lf 126450683035692) (lf 14027202705) (lf 14027202705)) (node (lf 17114325179) (lf 140752723329050) (lf 17114325179) (lf 17114325179)) (node (lf 57731273498665) (lf 7010609521500759752752) (lf 57731273498665) (lf 57731273498665)) (lf 3473755)) (node (node (lf 10805764239) (lf 918836584605384762) (lf 10805764239) (lf 10805764239)) (node (lf 15638077641) (lf 140754334498910) (lf 15638077641) (lf 15638077641)) (node (lf 17114718383) (lf 1153043564356943952) (lf 17114718383) (lf 17114718383)) (lf 7516422149)) (node (node (lf 12416524453) (lf 139646433361984) (lf 12416524453) (lf 12416524453)) (node (lf 101553901350691461298454544) (lf 8560081961807954444302) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2072827) (lf 95663954444316)))) (node (node (node (node (lf 1138823) (lf 117653516058652) (lf 1138823) (lf 1138823)) (node (lf 90671650296583557193433100) (lf 1135019264605683788) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14497235140) (lf 999887088139354132) (lf 14497235140) (lf 14497235140)) (lf 141304358887615)) (node (node (lf 13624369291) (lf 837765192095219756) (lf 13624369291) (lf 13624369291)) (node (lf 135252682408086) (lf 1135043453861691488) (lf 135252682408086) (lf 135252682408086)) (node (lf 53332690001999) (lf 999890387479543846) (lf 53332690001999) (lf 53332690001999)) (lf 3408175)) (node (node (lf 10256777027746147745798) (lf 963865983540789294) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8338874188302428700867) (lf 1044959919126413348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811051) (lf 1153040263674527792) (lf 811051) (lf 811051)) (lf 3391851)) (node (node (lf 999903581619536014) (lf 1116994970223116346) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 114912724033677) (lf 972865489838211084) (lf 114912724033677) (lf 114912724033677)) (lf 1859795) (lf 139646903238720))) (node (node (node (lf 1220741) (lf 1117004865827602460) (lf 1220741) (lf 1220741)) (node (lf 105015240155303) (lf 1035941170838765646) (lf 105015240155303) (lf 105015240155303)) (node (lf 122610110881991) (lf 999887088273571862) (lf 122610110881991) (lf 122610110881991)) (lf 3416479)) (node (node (lf 9961593089371192508422) (lf 1144016568389681196) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1126004373065261226) (lf 1022408384273760268) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1585320401457315920) (lf 972881983854805054) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3473729)) (node (node (lf 12416393367) (lf 9150512897748741242926) (lf 12416393367) (lf 12416393367)) (node (lf 127008023060679) (lf 140754334122032) (lf 127008023060679) (lf 127008023060679)) (node (lf 1663147) (lf 1153035866433257532) (lf 1663147) (lf 1663147)) (lf 3449251)) (node (node (lf 10846892702916925472774) (lf 1135020364117164096) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 100949364644900102929465414) (lf 7969849200743446724620) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17114783959) (lf 136347495645191))) (node (node (node (lf 335889) (lf 117655261069340) (lf 335889) (lf 335889)) (node (lf 35737416622125) (lf 1144031961552781398) (lf 35737416622125) (lf 35737416622125)) (node (lf 1777753) (lf 738678310154043418) (lf 1777753) (lf 1777753)) (lf 3211535)) (node (node (lf 3288473613) (lf 1135019264605519916) (lf 3288473613) (lf 3288473613)) (node (lf 16980091067) (lf 1044959917650018318) (lf 16980091067) (lf 16980091067)) (node (lf 108203214782563847118798918) (lf 1153018272636338212) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342673)) (node (node (lf 33537051025429) (lf 1144009971320225838) (lf 33537051025429) (lf 33537051025429)) (node (lf 7047028805) (lf 1044959921408114758) (lf 7047028805) (lf 7047028805)) (node (lf 7584211023) (lf 7969930296323065118788) (lf 7584211023) (lf 7584211023)) (lf 2953019397)) (node (node (lf 3825541159) (lf 7516979264) (lf 3825541159) (lf 3825541159)) (node (lf 8781650092566125297806) (lf 792721504877281294) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 141303956185305) (lf 125351036813340))) (node (node (node (lf 1646745) (lf 139646433230876) (lf 1646745) (lf 1646745)) (node (lf 12685090965) (lf 136347495825498) (lf 12685090965) (lf 12685090965)) (node (lf 104576584825607806998102042) (lf 7010609509406131847194) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3162395)) (node (node (lf 1812127763) (lf 125351037239340) (lf 1812127763) (lf 1812127763)) (node (lf 17114325167) (lf 124806919094328) (lf 17114325167) (lf 17114325167)) (node (lf 108807751488355205353373736) (lf 1153024870511509552) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3318163)) (node (node (lf 14966595727) (lf 927843783860142138) (lf 14966595727) (lf 14966595727)) (node (lf 6107537483) (lf 7969633027961332547596) (lf 6107537483) (lf 6107537483)) (lf 13577312605488510992464) (lf 95666571690028)) (node (node (lf 15637881001) (lf 927853679867445324) (lf 15637881001) (lf 15637881001)) (node (lf 114912791199944) (lf 8191210130727875624974) (lf 114912791199944) (lf 114912791199944)) (lf 14020088513050675347516) (lf 1116988373152940060)))) (node (node (node (node (lf 1204363) (lf 126450682822684) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307602444) (lf 9150621000632472748108) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14497120404) (lf 7969786154746709934100) (lf 14497120404) (lf 14497120404)) (lf 9445881521099733975230)) (node (node (lf 80999653353768227677749252) (lf 963865983540641836) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1405158271937216536) (lf 9371981942711529554020) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 69825364451415) (lf 972874287273410608) (lf 69825364451415) (lf 69825364451415)) (lf 3211577)) (node (node (lf 1237139) (lf 95665028333614) (lf 1237139) (lf 1237139)) (node (lf 13758931139) (lf 1022425978204897318) (lf 13758931139) (lf 13758931139)) (node (lf 1941731) (lf 7674692312553558081592) (lf 1941731) (lf 1941731)) (lf 3285391)) (node (node (lf 2617548835) (lf 9372080998813587701818) (lf 2617548835) (lf 2617548835)) (node (lf 936861435992506508) (lf 7231862344203410636812) (lf 936861435992506508) (lf 936861435992506508)) (lf 8389566565) (lf 113258758144078))) (node (node (node (lf 188423) (lf 113255738097692) (lf 188423) (lf 188423)) (node (lf 131404458762415) (lf 1144027563506270286) (lf 131404458762415) (lf 131404458762415)) (node (lf 119311441649815) (lf 1153018271696814102) (lf 119311441649815) (lf 119311441649815)) (lf 3178761)) (node (node (lf 96216999387275) (lf 6040322092) (lf 96216999387275) (lf 96216999387275)) (node (lf 1126004372998013082) (lf 1022424876948422668) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876195) (lf 999907979665588294) (lf 1876195) (lf 1876195)) (lf 3195205)) (node (node (lf 14563877013) (lf 9298122879135705120814) (lf 14563877013) (lf 14563877013)) (node (lf 7896134315035445444742) (lf 1022439173821022268) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389533805) (lf 1153043563014766652) (lf 8389533805) (lf 8389533805)) (lf 3375485)) (node (node (lf 96218610196643) (lf 117655261069376) (lf 96218610196643) (lf 96218610196643)) (node (lf 114912858300559) (lf 1153029266142167052) (lf 114912858300559) (lf 114912858300559)) (lf 2023639) (lf 139647037456480))) (node (node (node (lf 1187975) (lf 6443188252) (lf 1187975) (lf 1187975)) (node (lf 35737416605713) (lf 9372062999808240975958) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526963769369) (lf 855771900465889306) (lf 66526963769369) (lf 66526963769369)) (lf 3326223)) (node (node (lf 10805715087) (lf 1035941170838618156) (lf 10805715087) (lf 10805715087)) (node (lf 69823350956091) (lf 1022424877485293588) (lf 69823350956091) (lf 69823350956091)) (node (lf 131407143297191) (lf 8560081975002093977638) (lf 131407143297191) (lf 131407143297191)) (lf 3490135)) (node (node (lf 4093878299) (lf 927843783054721082) (lf 4093878299) (lf 4093878299)) (node (lf 13490512069) (lf 1022439175163199568) (lf 13490512069) (lf 13490512069)) (node (lf 7449927727) (lf 8560262135479863541828) (lf 7449927727) (lf 7449927727)) (lf 95666571690012)) (node (node (lf 3825606697) (lf 1035953265466703936) (lf 3825606697) (lf 3825606697)) (node (lf 53331750412365) (lf 999887087736700942) (lf 53331750412365) (lf 53331750412365)) (lf 1153058410315186392) (lf 138546786959388))) (node (node (node (lf 1006739467) (lf 1135032458745249820) (lf 1006739467) (lf 1006739467)) (node (lf 12617973908) (lf 1144052852273938522) (lf 12617973908) (lf 12617973908)) (node (lf 8389353549) (lf 7969849208440028119066) (lf 8389353549) (lf 8389353549)) (lf 3227941)) (node (node (lf 10403111059) (lf 138546787385388) (lf 10403111059) (lf 10403111059)) (node (lf 35738222010417) (lf 124807858618438) (lf 35738222010417) (lf 35738222010417)) (node (lf 136904835899561) (lf 8560145030894435418160) (lf 136904835899561) (lf 136904835899561)) (lf 3514795)) (node (node (lf 14966546583) (lf 963872580879171642) (lf 14966546583) (lf 14966546583)) (node (lf 13758980291) (lf 6936651388628737638412) (lf 13758980291) (lf 13758980291)) (lf 13577312604388730732592) (lf 112159246352428)) (node (node (lf 3959791659) (lf 963882476483821644) (lf 3959791659) (lf 3959791659)) (node (lf 114912656949392) (lf 1153035863346249742) (lf 114912656949392) (lf 114912656949392)) (lf 140754468946108) (lf 918836583665713180))))))
set_option maxRecDepth 524288 in
private def p25884 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bf2155c5ed05550ab62f682ac856317b4158460d8bd2183223bc5eb08ed1d062f887409b63039c0544d9d809636da6b9c5711b9d2e862b08de093db07946d8495b83ee36720e7c049039d0d0e0258342868f012c1a3434180960d0219fc04b067d0d1602583448c3f17c430f461d8be21872310c5f10c41186e2f8861a8c4717c431149218be235ca0d9c039036517fe2f785fe815b00d405641a7898a069a18bc4c3062d033602280cc89cf130427340ab806a02aa057c035015d133e25f84ce89cb130427244e38982138a270c4c109c10ca601d8328857717cc15d42bd8be60af2268c4bf09a118062f786008bfb17bc2fe45fb8bde17ea483c0491bd5083e109820f1741024e0498538914b241c452892104b22312452c25b04c22292483c9ed12b6095c4834e858686130c1898598881b16640828e828817102c206802a9d0714c429780991bc5393e72782949d03156c26c45df8b1e177a118c23304620a5273fc2e71bf51136025844c99cb2fe41128ce49caf008c1c28e568e030e140638098854b050c0cd411d8b660a9408e82968d4f35e438045e78bce1a9a2a2c59f0a8a17de2f385f69cfb16b46f746918e521a4273dc15515d139e61968b549b7b306c5ce815518d11a9e2fb8dbd0d4d1b3639486cc9cef127c3024435886a1662736c2571cd939d634c86aa9ce700dc01c8e708d2b1d2c34a4e7185460a02737c1d31645397e02e8e5f014d39b60fd822c8e1b1c3439b86ca8e0f1ca43834655807a1cec32a80b69cd7156c26b46438e5e190c02e4e3d9c7a0172734c237039d399e21b843f032d1b86370866b8e7619aa732c70f0ddd392e0a08e4a9cc70eb4730c4270f35198e39e86629cbf19343204e5d81e6045a515ce5d0922124c24a8a2a9cbb397451f849d14ad397624f84a1144d292e51684a3148928d652584971469289624c849b1449396e4ee89c5093e26f272cca6b093e295272bc34307b53956023804905351b8e39786e29ca71cec32a4e518b4e156c1eb83d5091e0cac3068de509ad193639e864c9c9f062c14c4e4d82460a62725c0eb00f5392602380490531391e076807a9c8b0504721c0ed0335191602e86450dc938f671e86429c8303ac71fc141033538f639786d29c7717cc16c4e39808a094233fc72f0cfd38de071807a9c6b051403d4e3388d2113a6dfc5630b5236fa718c129026210b2357c2af0d5e11da717c313061a105a6f7c5f10ade37ba357c6af0d7a1bca716c5f10b6a159c30e46db8e6e1b6a367c6ff0d9d35ee2aa849f0b5235ea715c6bd0d5d1c3e394870e8e93095c11746a78e921a9c303c5e90c0e16241554e298a42147417a8d729c4f03bc1ff8e2580f209ca364c74b0d91370625e8dc09c47169c2ad86049c430cb426b4e1f84ae0c1270ec37d073919de39d86769c37191402e4e1983e21422351c6f70d45385e201842c9c2b047403d4e138aaa181238cc7190a351d062db861a8c6f18dc3a04e1187c215ea707c2050a7138361bf85389c17032c1eb4e09864e0e726fbcdf70db51ba63a586e88c1717a43054e07867a35d237ec5610c1518e631c86fc9b0317cc6c04e0584160544701c2e7057d0ae62f982e7057138062f982b884df101c204802a84d709bc038826a9bff17cc1748d729bfb17cc17486229bf716fc091829a8c7b1ba431e8df98e4215ea0dfc1bf04a1114e091844d88a616442264df78e6e1d3a6fac385070600aa6f9c5e90b4e156c30344db897a136a6f8c4c10ad20cf42dd84e69bdf0bb430e4ded85e618726f5c4c1098a073a6bdcd7b0c091c5631e87150a351bc631c86f09bd31d0c37542b78be60ada1bfc38106fe00aa1fdc3fb0dd50c5604b8315020600aa6f3c23704e137966e3874e9bc7130c262802a857f17cc15f4de18b52128c3024ddf8e821d0c3914ddd9af21c826edc5431b8615e46ecc6950e961c826ebc5551bab17a43034dd384c215ea6e8c4bf0a9a133a6e7c0cb1b9b0814175824c9b9708141264dc98b7e048c14b469b9b7a1d2231dc63b0d35371e39b870c9b8b08041164dc383f6096411647178e2e146a6e0c32d09b50ade17382b69b7f17ac10082e3029636466c8860c8c0b17a43024dbd8e961cfa34cc7290d3136ee17e829e8c8b1c7c3224db98b32040414b4db7861a0d026dac0eb033535d62de8d74886710cc21c85989b6700dc09e807a9b6306840d9431180960c441be833e9b5f2bfc1a68b009b5b06941064dab86be0d841ce4da9828a0dc46d14da78ad236961be85389b4701240f4807a9b4333542ba8cc89b3f13042f885b50b3136761b785d90a1102a601a80a88cfb1cf433e4d9b8bde15342fe4d8f86de01ea539cd8f14e536662b883da9b2f1d2c35343fb8c6e1d321fbc3f700e60fea6cac1230331364e19c802a9b23361c1574d8f88fa220a6c6c193047a0642266c4bf0999362e2df85989b131d5418286bb8c761aea37ccd790df10c86190802a9b0712fc19384d09aff17cc15b46a98bd2360c31e873f1afe1aa431b874d0c12182c2c0850d0bed35fe15685851afd361e3a68d858e861aa26c1c5e90d4e1d2415685890c11360610282b69aff0abc28885f69afb195439d86d09af7146c3a687178e861c5a6bcc74b0e9135de167809d171d35d6260856b039a139a6b9c5b90c45140e037807504e5140628080790a05) (q (ReplayFast.packedGroup 6 0x3e3c20487ed08f21f9c725832709d213440d481af04320dfc349839d0e5a0f742bf4f8f8be216e42cc4f8d85ea188a7bccf7908f21fb27c5c5550a820f9c2bb4f8985be3e0e0ff82aa9ef33e0c3a685810fea15547bc4f838fce3e0c3f64f8784c21f927c1cd851ec21fe42a88601058216147c187e50fc60b7c1558f8583fe1f1a7c1c4790fce3e062a88eac9eff13a47254f7d8b7a16627bdc5b905293de63028f51892a1fb2751cf511d460af27bbc3270a9e134413d841c9eeb09ec20f4f739ec23dc624189428dff1bfc3914eff9dfe1d3a7b7c40508e13db627a84c89ed71bfc3994e9b9d361ce227fc6930e5913f62a7839d074a133407484ff09fa01ea7b4c7050af13d9e2c885e49ecb16cc15182969ec737743024efd89323bf27b0c4891ebf11ec3f64f5d864e1072539ca7315113d6e1fb83ff01c60f6a7acc15d1e19040608085989eaf1b1c32f4f55840607247a9c56b04913d2e7a58634874f03cc085439f874e148c1cf4f5184120af27a7c109053e1a8c3344f4d89aa06e27a5c66b02293d26292853707450f661b783fe87a70f4c1ec4f478ace188a7a2cec504e13d0e18d86b10ca53d062848f3f80ea11c279ec0ef07fd3cee03784709e7303a41fe4ed980ea3b62791c5b91e453cde2c884189e6b050c7968f3380e6066a798c51d0a560e8a797c4b31a213cb60a18470925b24b42488497125d24b649c8493125935c62ba8d709e57394c05a4f2980f201c41fe465581061952793ccd309623322792c0eb04e201d40cd4f2385ea187a790c0e505493c7e07783fd00f209c278ec5bd0ad607342714f1b8e0a1ada1ccc393073214e278cc1db006200fc0948e1a9e2f103c2cc4f15824e03cc08480b70cca1962789c0f302113c4607a81550211111e1e08447067d3c3e04480aa9e1b01fc05b80a10caf193432b4f0b80de0fe2779cef30cb119e607b814d022e19bc33c46079af2365c30346b58d6a1acc6c28d790c0d3c262c782989e0f17b478387130d561d443034f078b0e162c6c9cdd51b0f361c155440b88163bc422581211b253c160f781b29e0716cc14a4f0188fe120c417400d9c36017433886c7022e00341974eff8dee171a77ec49512713bee2d2845b092210aa77cc26f083516262c482aa9def03dc08a4ef5810602da779c66f02291afe2de84e689ef190435f84f69de3102c2274eef840208ba6bdc35f1af53bb637b874e9dd7067c0d54d8b8be6362a6edcddb04993ba607280ae9dcf0424772c6630cd93b8e06e80ae9dc30f7c4954edf83ba386a767c2e91d9a3b3a76ec6510ccd3b6e16282cf11653b6603782709daf0b9410282be9dab158c4a84ed38b421822768c1cd053513be0e884ef0a0a2c1a4bdc2a304fd25ce4bd83df12e53b3e2dc82e90c393b3629682be9d8716cc7614ecb8ad216ec19e84e09d930dc42854ec78ac6182a762c5b90e4f15bc3934ec38546178a760c2a304f915962b782ed0c450ef61bc856507793afe6fb8e168d371a6c3044ebd810e00aa15dc20b05753aee27484e29d73190c32c4eb789d2133a75ac40508953ace20284189d630c7c20b4eaf80de0ffa756c2d70c013aae1618ea983fe0aba753c5710a7138f671e83ec9d4b0824751c20b04dd3a8604580a89d3f16d42b3861a9d3b152416885f69d371c1c2644e9989d20cac2704e9788ae171274ac69b0bed3a4e186833e9d23159c2da836306e21382747c5670b6a139c27081eb0a153a362028416817f081c05f824c9d170ca420b4e8986361ac402e4e878a9a17ea740c7350b8a39ae36c87309983333c660842718710c962a78325099939a610282509cbf15342664e5d83ee141272bc59d09da171a728c6330cad38262a78e089c97153c19384cc9c4315442fe4ded8aa217ea6f5c43708e137860fa85049bb7037c03d4dcf88b617126e1c1f50a1136ee2d68db78ada186a365c6cb0db610aa1e9c52b07a535ee18683428e9717a47284743805a397a357c5ed0d5d1cf62f48d7a8e77005c72b473784b2376a39ac5ab1c411cbe0ef8dba8e5312f474047278be237b238fc03f1cb91c7625e8e6a8e370124734471983e6392a384c5591b8506fe10181be8e07039c13942af8bda0aba264c4bb0991135e25e84d6835b00c40d641ab806206aa18dc0330635028e01680a2814b00b4052409f805a027a050c02d0141029e01680a6822f00fc08b411b807e046a08cc03f0231045601f8114821700bc08540b5807a02d205cc03d017102de01e80b6817b00f405e40bb807a02ea0dcc041037106ee02081ba836f01040db410d805e043218ec033063906f602081bc821300bc084433180860cc2197c043065d18262f4860889b312f426c468f8e861a3a37fc7430e051b663a587088dab1d2c36c46818e3e1a02328c71f0ca1196e38f865a8d8b1c7c36a46bd8e3e1b12344c72f0d1119be397866e8ccb1cbc33246938d7a1a4a36fc6ff0dbd1c4e39487188e0b1ca439346f78e6e1cd2360c7370e091ac635886c08dcf1ac437346d78d621b5a363c6b10d8d1afe37b87128d171bdc34546838dee1a0a319c73d0c651a1639e86be8c931cec342451b8e3a146a323c71b0a350176324805c8c83191c02e463f8c82017231ac63f00b9003e31a800e8c6718cc0074d9185c6158c2f4814b04023642375c74d0e861bac23b46fd8bd2) (ReplayFast.packedGroup 6 0x2a21fcc39707f1410606c838d014140fe2db84a5201d3ff635186729dcf049c7738ffca07b01fc06880b6a0770a3c2cc503986c60cfa81bc429065d0a1e1438598a06b0db42385033811202a2818c013003201ea817c011002e01ea816c06f00e63dba187c30f065140ae2d885af06853a26021830b1d1140a60fb8506a04f15a427150258206054a811c08b011a14e2810c22b0169407e1d680b6a03b089405a4ff9805e3fe280dc30b09aa0cc2051c07f071a028a80cc0dd0151405e2028454a02b00d4072807aa0270db41ff501186960c2c197831b0d0a1b0a807c56d0c4540362cd85f684830b7c0ff8606846b08d41208538a017109c08b451181ea042210fc2110145085e10b8511043d1a0e0cf868b0d461a0c0d581b704ae0a7a0ddc04106a21354320868b03753b7e018812b007e0d7476f40038d7a386c001832ea013024411a80cca00f0d7c1e68e929b1f03bc6c7500580660d5470d5003810602d27f4c08f1bc51ebe3d7886c979f3fa45e750018aea2c027ffc1271ffb03cc08a4ffb8b1e0a6c72a811f1d053fb62c7817502de0a6a4efc4f113bd39be38286ee943f13ac50f4b179fda2d3c1a98b60961b2c347378b169ff3386c33381089fef01dc7994ff58276066a7f9c17704a13fc609d8fef81ca066a586c1dd03b22c327f6c35b06ae2d227f5c83309da20c27f4c01700be02aa591c08701992c6e58d8b3303aa2c8a58dc1e103b22c6a7e4c3631f913f9e5818b0509662c027f2c671022d3f8e7e08b709fc32b745748b0702b23f0625f84c11f813f7e0b58167052d3f4e08b86e108c127a627589e89f833f047e9887989e213d443c4fdd81a2386a7edc4bf1fb62a0e27684f115053f6e25f84c1150213d45444fd98b2e105a7ebc4c715f93f562c785970982130c228844f07820d027e9c4bf09823f4644184ed10f53f3e06183d69f9b12fc26085009f9718643174fc98982130c21b83429c93163c7244c03806e300a7e3c19b00ea04d47e2c58f0982131414b829905e2073a7e1c58f05ea0a5a7e0c4bf098221f643e888b09d62212358c4ab09520c761b68f3b07f9017602e86b106393efe1b380e9072e0ffa156c74d1b0a0ab23ddc16f052d1ebe43784eb10e11e562c785270a5e165c2608047008a012c3dd845507b61ebc3ca879e9497180c5158a4a9cf312fc2608e5c980f165c20c4c0381f62f3e0448de295b712fc260807700ea14123e2c07103351ede0a58a688f2b128c73c478f81de0ff23b8c56d09562482352c5550b423752322c49f092a260209bc97f09322612027c03f009e2f3a029c64508c1014628e85250499013e0218bfb15b62b64224804117ca010c5fd8adb15b2014c027813702723f045f98c0309ba170c603404f80a60144027804117ca010c5fd804715b60a441448e8517e6137460385c308e2300a029c051009e01045f2804317f6011c56d828d05222fe474281cd1c5a1e3c3e282e10f290146027804117ca010c5fd8adb15b211247e2404f80822f940218bfb06c63efc0208be51f86010c5fd8365180e0d8c601804f00a601442e182a10ee21a9437387b708fa11927e2c04705220a242f084dd1d093f0e1448bf28893111422485989f8301dc1a18313052216627dfc2910512178a77dc4031df53ef62de82969f7708246bf4fb989a207c4266492587ce0f8c4924f6d8b3a3db27c3c0e701de0e827a8c047008a0662740c0eb0549369620184768d271a4c3fa467b8cb619ea6c5c2d70bf91d7e2d982968ebb11dc378875317411cd674a86048df712f439a46938fda1fbc7a887fb0d261fdc37d87e907c611ec3fc86250fca1f1c13582611a2237b41fb46fb8df616447a887fb0e7315b42558dfc8d271fbc37d8f510ff6362c3fc8fb90fd6169422d8e810d261fa42cb875d0ebe17cc23c87e71d4a15446d246938fca1a4c2ab84790fce3e1c2e287390f8e1c147cb4e818b4a1a4c2b685670fd23a043f94fb9880a1bea7dbce9d1bbe3e5a37dc6fb0ff23ed63f68d8b88f61fba37dc6fb1ea21fec3f287c704d6098459a85b91f4d1bee7a887fb0c4a3d443fd87e50f8e098413587ef1b161fac3fb845b0fda12447da86fb0fd212ac79a8d128df70f8c37d84b69f6b1f943e3826104d62bd47c74d8b9ea21fec2548f510ff616dc17486230a4e362a7c3c4e909ea3ed237dc54307c6155c37d87051f0e15ea7dace4b0fe13ece64e8cb505fa3292740c557097a13c47404fb18db21cfa73bc5a91ced3d467a887ee9f0316cc7d34f6189ea17127a8cf510b4e1fcc2d48fab0fd53d463f285551ea218143a887051ec21f9c1f385410af609843e34f619ec23e043fc4faf8aa218027d6c3e306f20eda7d5c4c11f5310146c54da78982369a7d3c5f30b313e9671587551ba93e8e0e782949f4313ac7cfc5531f2d114e25384529ed73dac2e24e6b8b8a39ac26b4f9d8b8e3e6e37b87249f33098410c4f978a8609842bc4f958e2a1a32349c6930fdd3e4e2aa82df1e0d3e4627c85e49ebf0cb45d084a30ea21b341db46938d263d7c3fc4f79880a1662349cf790ff61a4c28e85510a9a1f9c3e387f10fea16741f387f70b5a189430d87e504d6098468884ab07ed1a4e7bc87fb0d261fdc31285fa9b6f12ac6db46939ef21fec3ae875f0b3a1fc425f860105820b5c3fa87e50fc61f1c130854303fe))) (q (q (ReplayFast.packedGroup 6 0x45b616982c5133145ae0728e3ea2d30b441678874a2cf150c6e951658ac637528b1c5550a7e3a528b0c2e1121d457e0cb8193011e03328aec2df05ba255a8adc1e704d1440e25e83792205383e2f8856f1c1d4566254861ea2af0bd4850515586fa0e82490c2f51241454e130825b114545460c786190321403e255900ea2770b5c89d5025a0f640928a7c7710fd1453616282c30fa9452e3b883fca293159c270514784b643828a2c771126944de2db856f226d450e16e872d22831aec88f513f8a9a134289ec25b227944de2549136a27b15642bd513b85da360289cc56f226f0bdc311513585ea048c25481968c7b096c2ac863c995b0bc46565133897a15741bc87129c9b16fc72643018b860c02898c58f05ce380c0a88e55029e378a897d023015943ae87582b0a25b15a427045178a2e162c155512b89d2449a6a8c5751aa144a608981b50535449e2d982a30bc944962d784e0a24713a478e51218092012c273511f84b60c12552c553154944764788257128d446e6bd83d0a23306840e751178aa613c42d184d8a22b080c0d351138a9e1332888c4f10b46171a866c2e9219943162d584bd06f2127419690c50c8d443e0e38f02a21b052c883510b85e23b42884c2f11b91441e16e8201055d1c1e2a387070d22441c10e831901360e7a883c547099138560918190818306540c980c11c29441625e855d0e25440e2ae8714a203146415750ff8112054a87ec57107a11bfe79586ff0aed3aee2ac86990e0a1c2475d8f96a1f71a64382822d0af23aee0da8ebaa1f31aac6cb86990d6608b418081b5053a0a5287bc3790d5d43d613083048393080c0e481a6a1e715bc179892087130e242bd50f19b0a0aba877c2c505861f7a876c37d074543ae2c58712a1d302742a5821c983b307463681551749439e1bc84769c23155c7084aa589e215e21cdc4f515490e561ca839b0a71439607380aea1c71474295839ca0d341a415e50e18ab215e2267c5af09c50c862a784cd0642133a86fc2eb1b01434662c815b17152576607815918b124264ae90d1121137fe2b78dfea1bb03a4819424993da092412881ed218d1b6636c87209ea707347a950db83ea09ca4aec26104ae2572768c5bd1da143662788a9ea1af025c04483a2a1ab011c02281969f730d947dc50d381de09ca868c25b114d433e0e382469f733ee428484cca19b35fc2968920a197150c10e50c9873e0e8c01d837ea18f038413950c58dbe10c2190c1af0641430e38784da9c1715c470550c1811202b285fcf97217b1c5439050bb839a16f478e829509d20a742e340c381860f4a85cc203038e069a85bc1cb034d42d629e84f50e0e1c14795838b0aed42ce77f86a4a16335d478e90af86ca0cfa856c56304b636243054f9584b207ec7ca821c9f3b3e742bc50899dda1a9274ace951ba93e961628fa4800300fc000440b894e102a3a5c4bd0e9542060fa90808d07076c3414e8986963a22830c12920c106ee0ec81ba9e9f04b47a74e8580963a12829c35d211109061618240a09f07648274d658b42359280ec0d520a51916041901c826f191409b4f5981a23d627afc5611ebd3d061b88f408e6f156439b446586ba1192855c12d0219391e0238e468a2304b4288505581aa415210fc0d7043d407e06a901ea0370d5c80d50a9897e1662805c12b2015028e06a80a2979f00d45e74f0d81a23c327a6c1d91e99429e0ed81aa9e0311ec7804e578b46395a84fc5b5213d41ae073909a9edb0b5c8354013821e004a775c1d31dd53cae29e8f6c9e070a8c78146fb8aba1bea223c361088d1f8e0f681b28e53169c394471f824e1c7a38ec5a70e391c6e0f3871a8d3b07cc381426781a6099c795869c8d271a4c3f15019810e4062804c0e12011013e01e804e96470374591477185ea1dc27a3c5b51e8d3a4e1af8e929b3b0d7c6ce49ed807227b2852c57101960942851c2e91afd3e9616f814b1f4a0aba850c5b90c39427e2548f469c6b07cc71a509d8652008c055509b83da09ca1a2c0e9015d00361b083c10689000e20985988003003400180011fc9426603c807304e1425e01f812b0c85425626681b2a12701e4848c07304e5091610382450125423e29183d6a11b15c41ea508b81ea04bc0ac8108a113078c843c1310c85119609885c308c942160739032a10714b429b83daa1033cf46c1850aa0ff3a3c280507d81da0a926c7c1f51b1d41ee04b80950a7141e63278665021940968128598a0ef03b41ff505181d2414283ac3a91de9391e09a8e469bbf377c2bd444b898613042cb858f089641ce1b083409e773bd407b8ef2849f01cc79d4247849e14b412350718ab208ba837c4f91e3941b62a68600a0d735fc834c5250c011be670986f9096d419e07290329acb166c39a4c01980235a41d68d64a0cb02a41cf5063829a19dc3304ee781e63b9a81bc35306160eac81b4f13824e3c4a830c2a11ffa045282fc33f204e0d0a82ec1030b31416e03f905a9b07153c6c1504f8456413a3e2c0750f89416e06880a0a0b3067c0db505786c601ea82ac083203d414e1c78f58a0a30e5c055504f89aa06f2820c5cf02013d0e1c68f4320813c5603f8f149df319c408a401f8842045a009c01f0032004c0128ef8a09b3bcc801504b82864052824c3650685411e1b88470a08b0394055504381ca) (ReplayFast.packedGroup 6 0x171e2cd853f0aaa16842e386a505f20bec7ce46a58b8e166c29f85550b421a94859875105fe3da22e3c53f0b36171c8064ea984b63c6c89e4dc19b82126424f8a669b83294424a8a468e9307ec3a44a99808e012c22a47a38f4a1e8c0154a97871e0ebc7864a91894e064a53bc04b20ad222e4458a7695170b24754488b845a11f444545e78ac6179a542c5a9235929a616b8d8094a70a540be8298942b1c3c4a949d98806439a4cbcdf30e533794394498786c20d0a4a9c5ab1b8108b61168a6891fb169c306487383961afa154c40523c508b61548a53045a2a2c2dd84c1240e2a5c20291c8845b28544cb887313b208b454c855b0b4e23f40ff8fa48de30e1406383da855308b454c82a90de228544cb89d910e61c4e16f849f0b52100c162814b08ee46b4880422d845a23f2346c6b7223d146e25d917e845b27641168379241508b650a89970586481c54b85ef130e1c4c54886ab0b720bd43b8822d097612f428b8a8515160b7484f8953216235d418990a8845b16e41308543142a265c0ff85ed0a361a3485f863b150a13a42758a8b0ace3c742718953036a0b7411651eb85ba3402389c7050d2228544cb82c303fe2a442a187131f323e5c25d81a909d237445424987a43a2a42346c5ed03fe0b0c38a90bf0d1a13a44c38f989b0f07fc51dc543217d1ede26084bf0a0d1ae616f85e78bce1ae42c28d868d7337542c085e6856338b40e742a993b20aa43568a15132e23f40ff82c30f6e0ac2154ca15132e0aa44ec82c510e50aa650a89970d720aa490f858b152217b48f58a990ee228ec2ab921914d147ae35c8a1523d5487e548854311f91ae635c88fca43b155c90546b99522276435c90f4a43714fc2fb47b78f6e21ca90cc3790c8d485e37887530de638ac16f8588a42b12fc103826f1f1d484e0f881b28413082415f5211a04636c2907c6b7060928565348a1515320bbc9038f6d152d48366f7826a942b21cc301848309022a5c50a86e98c5e37b2289cd790dd2100c24f85131ced37062ae8dc09d6f17e475b8578a4171dc451d5209811200aa903c48310e548162b182e10c19480e301862e9f9f0fd47e74a35945628d2900c1af23c327b427391e109c547fe49085271f1d433616b90cc9e373c6c18249e78922125c51944ed89ea13b44f351fd8b1a11da735c5a5065a15747354dcf8b4a373a8fdc3650681157e2af84d6a3f314dc1ce51f79a06131c66b515b81c208e48ad433d8ad20cf48d3817b07b547d678e8808a11316848444e95858e0b7c74a5089a1123d82735c4ed1cd5171e2aa85a10e8e1d1439f87050dee35e42bc85c705fa1a928f9c0db01b2087234dc5a1058e0b7c34d85449ddb16848c98eed1ec13b1e1708ec6a3e30b1c40645898c16182428a8588a25344a421851ef8d021a828f6c113036a430e8618430a3d7265c16f89d8a3d31554305507184b241c28f3c4eb0df5479617a8e2ca3c7048c8d351e186ca07c428551df8ace24828eec0430082136a14fce1b0d420a7a77fc5a11dfe464a550c4f109d62a828edc3d123b30d8c1a151d78b6217928c3c0eb04e53b7676e8f129b7712ac6dd4e1184c23842856c6251bd93bc624c8e138b52384a6cac2e12159187e2d985e488a70bd42dc861e866b16843024095824616fc253857101960bc46ca81971326461c0e381c123ae3bc42298095066a093438c8296a3af050c03d836306da0f4a8c3c2f11bf5264e065857101da03ac8c3498783523742404c993101211f44c351d585823eba719c4051c650096010802502a5474e06583d4a3a316b431151cf80fe02d2138c0e104e13a6e1b4803b008a038471a4e579cae13b474d42bd815a430410582bc9d4f08147534f759b060c9c7ba51cd858a0b0c3f051cb81e63fe2881c5eb220547262f78598a1df0b1c877464581a619128e3c4bf1f4d136e2d384daa2b316dc8ac51318a6244c27a5c0411e954716038850aa387305c0b08b989f0b08047c251498b6a45228e0c0cb1b3146fe29e8f9b89ea3d847cd91bd8aae0f8c2bb51bb89ea22028dcc201055538462a08e10a34f16ec8d3430d861a0ca27f9c1791fe546de1f1857aa36b0f9c2a0857aa36715542bb4e979c960c9c2748e97082d3f4e0958fd2a35f105c20c8323235d46c629583a48e2717b40ff85430e253d862ce8f6093f30f8c1f389f8a35f044403d51ad9c561d5435686f10806127c30685138a2611da8d5c537049546a627886faa34f0cf422a51a59be629ca8d1c561094218328d0c15b1739467e19583b6a33b0b3440d46ff89ea1bfa8cdc51d1e620e941b383fca33307cc6d951978aaa158451c5195808e01140c74e9986ea15dc74c83b6a187430c36e4f6b89ea3dac7954d8b85ae35fc2928d8aa3271684709519187f639da8c7c5551ced463683d8152a1d70b240ff854321d5462e4f68298a25b16f48965045811241126c9c2e30ac608046c95189819615c48c3ce0b230b14dc1265183838e0a5226dc55b09b52a0627a8a80836306c414051818c6238b28bfc53d0e2545b68b6917f100d1aa616f86a8a2ff0b1c43a517d8b6e16628bdc2410d19187e318861ea2f309ac677516585c245928bac0ad2182082c7015169a2d245d28bbc62f0bfd45d647f82d30fa906c60d881af039d36561788d94a2e7032c1235171a2a645be47d825712a1)) (q (ReplayFast.packedGroup 6 0x7545a8804104e200bc0b58aed02e205d45738ad3024e3ae43224b43897e13141088b429c73390457e4b519692036c06a80d9164e2b4c71c8abe954f09c45a481e9120e2a9c06d80d5164e08e45694271869209c2553caa705122b9c0938f09005e386c3388ffe954f07a44838221097e13147d086710cb62d44593823915a602ec1d483ad0fc62d1c5888aa703ba2d3a5a8c4bf098207845a782a30a0107663368fa103b12c5e0fb85dd1f5109c625f84c116920d6458b8b4b0bba40a20eccb1d0d0e12fc2628f9f050a2d445a781d904e206dc0cf8b439e0a2c42138cb43044208ac1118ad3164e07cc1384f9f8cda3e7a7d1c4210982130c2128429169647645a34fa185123e7e7ff8ae69f0701040ec863e9e13010401f8b1d05122b9a5a8c4bf09822d442ec850083570a848f781aa9cf724145a34e39810e36c2146c5270a620a342644b35808a01241284b0f961e0124293853105d638e45874b33806e1314261808f01f600aa4f7c8c721b52426601805f20651eee48487bb13dd135626a8b5296332c6457f44d596c213545904b1995e613545834b0f92163b5a56dc1f321a5267e5b88b51098e2c624b5c6f1160d242e0a781511bc522de4b5890b0fc20b3445b496b92d6267c16a881092d70b2c4b54ad781ce2a8e81780a8953f38fc7e34a71957e0e3c5a44507897e13040fb836b0a0d29065598af504222bc2510c167053527ce1128af293d707ac0e749e59cf62b724dcc1e7120d25ae16189f292b30e5c19449238b2e1072482c4c1098610fc1a147978b1e130426282970e363c22378cfd715e1061e2d584d8807300e40c382a30c5d061e01c818700722dc488f82a314e1061e4638e3f161100e62c78039030e42fa360cb19166a084456544c983d6241a0c3c039154618b426084bf0a021324360872d0d761c946e3851f0c020b042eb84e91c92163c29384c3030e141403581eb052a0a6472782f1023e048c4848de320921e5c3788904830f39242c784c1098a01b403c8fc5023e378c4918187018a3e8a491c0791f8a048c01c836506de2a8c26084bf0a0218b428f860112061324360872d0d761c946e382c10bae13a4293852f0a620f5448287971fce24240c5824c920b295c54786fb147d240e4638adb0335231e25f84c1114f01cc84f47978b1e2cb42578b3115ea0c1416d8173052d1b0626084bf0a02175c2748e49223e163c2cb89030a7a1e5c46391470d8200ec1b584190a0a07ac14c80f91bc6229c5478959237a423c0648a40914f240c29e91470a5e147c2a98fa10aee229c1ee908f010e0e8a481c4bf0982240c7cf8a9e918f14bc28f84c10a7a1e5c360839d07ba15dc2bf855304c224123cbc53d0f2e2a3c48283e704c215fa3cbc53d0aa63e842bb83e712011b065108fa111b1132601c84bf098214042eb8597082e447c25f89e50a7a130401c85010c5a277446387970a3e180416085d7154613a4724858f0b2e0c641b584190a0a07ac14a829905b603e46f189230e4a1c8c3608d850992161416b8f8312d5248e26089eb0aa612fc4f2853d0af246f412c89b9124603248474aa78982130c8fd4aa3898212fc01c81f52122378201cd11f0b1e00e45534a7189822a8a01cc0390c5d1eee4918259118d00e65388b0f00722c1c2c781750f752a1e24889d08073163c2f284690b2613042368e8514e22c3c5ab8039223e14f422b85270a5e2b5c1ee8b3313d6270c4ee8553065a15dc4dc872b07b618e45434b33a23e00e42c785e508d2164c260846d1d0a29c45878ad70a4e14bc86c83fd07b62ccc13981e71c9d2cce5998909160e423c8bf50d981da2c1a56bcad716ae149c297851f07aa2d841d68a3f07ce27f4140841507392a1e24784b694e312fc54384bf110211f45384b0fa23e00e42c785e5098213ac4f5890504c243642638b0f1d022bc286cc261050210545938e8115f92a9e26085e116e22a8e55184f509d62a9a551c4bf0982436455150c58aea2cd201cc4bf098a1f8c01c90c503ca481a01cc0391612147c8d642ff95f22bdc17f8af4a41712fc26287e2a40f241c8bfc5270a620bc47e2816f049943162c7917e9fc3100c862403984f6163c25f803913da0a5414c817114a63f8201cc27b0072163c25f84c50bca06cc4f681ed0b2e163c14a8299083a01c41528063223e294c08f81871d063efc800cb0720022bd2146c28d0499478e3168b08a35b180431650bf961242fc8bfc29502e20a6288fc88f152a11f453d51018b2e439e1b484189fd303fc7f44ddb8a4e14c46ed8906a17f163c25f84c10a0207ac859c5e321530dc4282509f80e21412847c5270a620704125505786da0ff27d4c36f0f6d39fe634815d173937366e68c1a9c6f0db471b44db9c46379426d4c9199222e741088ca29b9b05845ce4c978a92403248cc91904b222fa008c01122623ea2033c02903960d0200ac51d211d004603485f3192e00442df8f791b6a2c22008c12305ce019c7688011002a01b42df85f31ae60d042028455030637346b1c5271ef1325e64b8067226e18b264bc06715230b5c86f406785ce39fc6e481e9120e3ea2008c06705ce37240918ed71c7e019c0088a91019a063a352c6a5192d2ffe5ff83b51ac5359e6b78d67075a30127cec56d06fa0f6a19ac56106693da62b385b522411a9666884d5197d) (ReplayFast.packedGroup 6 0x14bc041832b0a4e02c41ee83d5069a035425f84c109861b441c3838f065201cc1b5901f0cbe1b5c1f78843108a13ac0578ac88da30d3406a86d0800300140008afd15d22cfc1f68b0101aa056456e8415160612d41ac8b43070e195457f83ad0da30fac3688e5320a9195606a84c11b3a0ea432a4b43897e130c1948073015d2cfe574815d15652bf60028b1d15f92cee5b890c516c52ce6030819a95fb01bc799852f097e147c2618329074603b41528b3895c32bf45704b398b2e106428f852f097e130c1948511074501be01d8597097e130c03b807500c201bc0a191af06512cce23e8986881714c429780990076163c2cb8593098213140258d7b1d060484205841508192c9e6ce8d7b094e0f5a32ac3eb0caa1b4258ec00501ca0a9458e4b11962228b42418a3c963b0394774819b0076165c03a8061235d2c46244847d146525661528c0687db12fc261836712b1000600083ed20ce00142978597097e147c26191010652106483e83a295fb00e42c785970982367422a8a2b144b28945254ae195c205845634ad396c62db42598b6887db0fb400080b1000a149c2978b0515ba04cc1eb8b01075e13046ce8add02662c04582816109622b4c5594397808e0e5a569c58f0b2e2c743cf8455072f03fc1e64133897e130c1b38329072e04ca1f6c001000a12fc26183ed06ce0ca41cb816d043d0fb60b683ec953312fc2608de087db0004002852f097e147c26084c315ba2c0406a8a9906d23f240bf83291b5e2bfc57183870746435c1d6812701e636c456986d307da40045848ae78bae1402569c66502152a660008c06843f2b74099c1611565000605880050076163c293852f097e147c261841501f604cc000821f02da2c0c5808a991bc6300c86b8ab3065205941c7836b06be2be458383d515fe09dc1d68af70bca170c4fd4a9996022c0c05885270a5e011c0258ad315c60f547318afe843f000407d8415007a02c4293852f097e13042618b6516be0f5c25a835901aa36745aa83ad043e0ca45e7836b158e2dac016838f02ca0fac59f86d304ee414c59d421f8a5e147c48483a28003105425f84c109860d9c19483970002367410f85111609087e1c3803d02da2c0c5598aff00fe03440b2821f15f1112e03783fc843f05b413b8af702620d3c016817f04f62b8c578842703b63c6432186e50c9e118c10f85c10b862bd48408b06800312fc261836706520e5c20a80b10752112c1e0816d16062acc57f80d102ca2be413b8af702620d3c0bf827b15c62bc421381db0001112e20a858f0a4e14bc2cb84c1160a0f6c0b3844f1af504ce24780fb000a163c293852f0b2e04cc601808900962a64828815307a22b9c6fe879b0f3a127c01c4133800a2bf420a844b06ce12fc2618329091e105401e80b10076163c293852f0b2e14c426083db07ea012c6bd8421089e04cc03d81d102ce2c0c55984af005a03440b28af904ee09ec57b813100a60d745838d8f051a2bd4520824b15e60894451444b891e112c5888b1d891e163c2938a4b1f1a00e2588c4af0a222c0a57ec48f0a5e001420a80b10a4e147c26083d7074636745738aed095e12c45ad4aed93ee12045164ae7875e0ed45a94adf8cae027a33dc67b02992b4e2c78597008e012c2284abf808a3af2133c22704cd2a9e09f9034942f170431746459e02285c3224a71897e13047f54a1788fa120450b4a21845a11ec23e88908c8b3c0443a847910710016322800515be00dc57e813b02da066c0bb817900e601c402f80e501d6376c7fd4a0b90d2121441646c5890e122450546458a5e147c5a6864515da11cc3628abf074a057442f882d095e29c45a5907d15f91b1680c86c4930f2914427848914911b16293852f130e0f5c1ed83610d8a165c4828416930f2b4c5a685970d8a105c4c383af076a2d245a3836d1209261e5a6864515da11cc51684b115fa41f45a446c58c8a001456f8ff1032119162978597169a001456f858f0a4e03ec0ec8645157e300c044804700962a640a98ae707b637f47d18a2b0f5119160028adf03b2026c322852f0a3e0e945698b4d0a4e2d241eb8a7109620ebc4fb45118276390a0ecc045166500be26084c3130d001657e8005157e007e0728a9e800b076400f800502aa2bb457e858f1fbd007e0ec8b3903be076c593920b162100163228b4903b22ce4096800515ce03cc084801f01b61e5c593401f81e600fc5a481d9167204b401784c109861984333866b1c360d241a68b47003e0d0a002c1d9020e001414043cd898a130c01a9208800b19145a4800515a6149c29884bf098a482c593921313da2d3c58e824b0aea08943fa4005800a199c0ec8b390a2205ec57640058c8a2d44002400783ce08e448340058c8a2d2451081d9167204b4017858f1c36010c020803d168e2c74569800500f20d8c1b2890716962d3c2f282390b862c9c2ba888a800b00bc3228b491442076459c812d1c3600f45698043168e001432886c50982130c1a0890507520f345a58b4d09660fbc1f58387000e2a9c04f8ee3157d2a9e01e8ad300822c74130915b164d001e00381d91e9e2ce2510c34906b20d3473d8b4a8c8b2bf4138c0ed153d076657e8e4515fa38fc71c8b27154e09c40ec8b510c9a163c07280df157e2b4c5a1807f013e05545108aec84e32a9c58e8e39164e)))) (q (q (ReplayFast.packedGroup 6 0x170c2f2846283df07bc57b8b07021a163c20a8b030bca170c9058463a002222a0f7c4bf098a3c12086c0450076165c25f84c306ce038c194810d03de01ec0a291ae821b13042798aff06a20fb4559802d097e2bdc231920b13da2bd457980d704262be413d8add026604b408686631f05118e57b81e3098213cc57f8351008612fc261836706520e1c1f68ab3014a105456e920b026604b457a80a781ae1d0a052c4bf09860d9c194838707da2acc2cb84c1160610641ae81310b860764574815d0102029432786e308ca118c2578421160a35ec57f842703122b8a037c00100de2c22004c415097e130c1948387156600ec27786670ca21a0405380a501ae002457a90a71d362bda277cadd09823c4c8558ae315ee241409c8da316321f6225cc3ed06ce2a640f48ab315ea035c25f84c306520e1c20a8b1715ba2bdc099812d20f2029a0f4c4bf098a484c52041e1870e2c04583835b0982036c1f886d30cca04247898125025a2b8c03d8af7120a07a458c888280df00142c781e109de177c25c836b00dd12e656c817709de12e22efc0050b2e0784277841907da2b640ec8acb02ba2bba277c03b0b1e149c298841509de0fb42ef804502ee05bc0b484c90c362b843808de28bbf2b340b08aaa83c300140f081431c8613ba279c3c31b3913be20a865f007614bc28f83a3098a130c56c8045010e00ac264c59702de05a408241e1800a078425f836b0b1e13047e68e5d0bc512e62ef8b7115a6102e7ed822c817303b41fe406f9f9a39e42f14001800a00040378afd01710fbe29e86fe83ab14bc25f851f098609c40ea813b1fee0ca47f783a283ab165c20c852f0a3e12fc261836906523c841d141b78752126c52540bb95820ed456340b989820ea46ce858f0b2e12fc2618aff075a0ed45808b0506ce0fb41948ab3070e00b4068905b0c9e199437180b9082a2c0c1a780bb15c611442139097025621540e8846309e617043db8b0681771a2455980d1005a00f405884b9160e2a641468af515e608940ea81b709de067c57b827915e102e62c785270b2e2b7420c8f1315c604e421d817f08e22ba478884ad025a062c57b85db0c3901be000800500de02e457f80bb097e130c1af8329070e13046ce804b0162149c297859716020f5c7e48b0306b20a1420c8c03096a195457442858a5e147c1d140bb897e130c57f835f06520e1c1f68f0d156502e600284bf098602e41b383ed06520e1c05d8f0d158102ee25f84c306ce0ca42608d9d1af60e1c1f680b10816059c7868fd508d214047e08ac8817302c400280b90a5e149c05883d5097e001405d836b0982141405885270a6207d40f58b29163e092c11287e8817702c4293852f097e130405c83d501762d5a0f0c5df1fc502e6293852f09822c9a037c00101620014293852f097e130419583ef050a01bc05c83d516c202ee422884309d6211a05cc4bf09860d9c19483871e1a0fb401e80b115920d4405d8ab901a6078405c816707da2abc2648aad0c87049c8e544c987da2abc1b3832b0a4e14bc20a8ac51faa109c41e816d07b502e6069836707da00ec55880b9155e3bd432c86650cde1b4205ccab101060784069835101da00f405880471c8e04d474180f101f22ab47fc812d1576368c0f78ab7156a08940cf80b91e9a1a2c32e40bb87da0d9c058803b09922ac404180bb00aa02dc32c86650cde1b4455780471d061c6407c8abb025a2ab205dc3ed017608844dc8ab704562af40b88ab101062abc3218179158d190e23984290cf113261f6832b0b1e149c297859702ce05b4557845507b62b1c214883c81770fb4058803b1562020c05e86590cca19bc3688aaf008e3a0c07880f902122ab2037c32b06d602ec06880d300de0fb454c8ab8817712fc261836b06520e1c19586430c9e196482d806f07da2a6455c80bb044208942648ab680df0dac05885270a5e01ba321c4bf09860dac1948387065600f405885270a5e3c3436b806f87aa2b0c0378767202a07d40f586431656089459046d19e2603dc556900b0da11b5e1f68665097e0dac26085051cba07440f88abb156a00c485584ef155a1b4620a8ac48c870dac293852f0a620f54561876700de1fa4368901489df0d3c8434285897e13042618b0106ce0fb41948ab3070e00b403f80d10142193c3258e530172088414284c915e608946f08af4850b199401e8b0706a212e4581841515ba3c4c571828515ee04b40f18642850b0a24579822b050a2bea25cc3510d1200f42cb845720a6106457b827915e2077484b8ae3050a0a2457d904f15e50fbe195834d000200141f784ef0971197e2cb84bf0986194e873832889df14bc195852701620f741ea8005097e147c2618b1d07460ca44148369071e2b1425a8840897314bc29380b107ba0f5406a803d097e130457484b9072e2b8c42188450ece300c1e68add01e2049c603836909de3fe225cc0d507ba14bc25f851f09860e8c559832900fe0e3c05083690ca62c0c36b84b507d50fbe297832b0a4e02c41ee83d507de12e423d883e897314bc195852701620f741ea883f07de12d42f5847508f214bc195852701620f741ea851f10520e8c1918847097e210c42587cf0a8e026c28f86010582130442285270a6212e427585531f2a1fa432f85051bc21b460f5824a8cbf2d9c7908b0687df) (q (ReplayFast.packedGroup 6 0x1184370871e842b2fbc67f822b19bd07be29b83a083d333dc5d5821519ad078619f8e8e83ab303c0b08b8a83771ad418241b982aa31c20dbc2e30402179a082c7510e0a46ca036c5550af101a62aa8f9680770cac0da8104806f39cc0348037007601b420f8f6f0839043608683a4827b164420e41338c4a3b12086c37d07f9041606590832149031e03f80d115be473a059c049008a14dc2958250814f029c3cd849f0f39029e25184a10f5101be2df901680d70d7c1864059829e3b5a026c02d007a3f72007c4110b31001e0038ae3019e2a7a003c00f000e033c4ac400f80b2001e00380cf00d6031c57480f700de003a01ac48314c5003e5748007006a033c25f84c500aa2b3c069808315ea1f8c0868af1009a003c025802f06c204cc053404d898a0154260871b031d003e0008aff06162c1c026805700662bcc58c819f001e18cc3638687203602cc0dc40c7800e000418c84bf098213140638b01020a0f3402a804900962b3c0698af50fc604344b58b190f81041600080fb0209049600081058632248a063c0d501b62b3c57a81810bc501be2cb810f020901ae58080d5159e021c0544055806a13142618abe800f01ac06b806f000e029c01780c716522b9406b8b2d084e000418580d115a22bd42c78527180e076457580f702ee05d402a81b71661031e3cb8adb000d029e2c78597014e1142003c06b01ae034406c8b0115aa2cac003858f02ea0a6a037c06b00de036458080d71d022caa037c0cf054a0db403580d701a2033c5678af500de0494086800716322c1c57f8ae300020c642c78597097e130458284550852296490586f08177000418c8fd880d702ec5608ab300d63f240bb8aab01aa2b0c01780a786c23f52035c0bb15822acc2c785970982130c0dd844f014e0d8c1a0806b1556034c7408ab880d7012c55984c50986132406380cb005601ac09e41bb8b1e149c29785930982130c01783471d0a0f5c7058079027b241c7f640bb955e163c2cb832b014e2ab4079813d091e1154214848f00020c2c1958ab30b1e149c02a80bb155605d40dbc623036e00e209ecac7156604f40bb8aaa827b029c55980cf01a62ae40cd814124160a02053cab300b304ec067819a80ab015402c80a6826738d43cb4125878613042619072821b0dbc54c40a7814e045a084c30b065d03c602a8114814f19c435e832e814b12fc2608ae680df0f1c1fe4041897e131458d87e3161900162ce8e56800300140ea8000801303dc7e9400180de00040028597159e00241b580411532029c05284b90831029e2ec8506814b00140378001159e010425f800906d613042828af715ea2b7409684c3097e0dac1948045007614bc28f84c503d607c45798af10746021c01580f102161a0c3344041897e130c004836b0652011401d852f0a3e131402083a3010e043c0154041898612fc00481d915d21054581836b06520e1c26083ed09e6256c54c8ab30a0a2bfc57b8af503d205740e88043069e04c40534009808a01041b380e3001202948cc83ed15660764574815d082a2c0c26084f30012001c58c8b070b1e2bdc2f285c31109029608680410012165c20c8e9b050100261b380e307da043457885971482029456e841902660022052c3ed15662bd406b810d14822c1c26084f315fe0d4402184bf09860d9c194838701c62bc40ee803b082a076458180a515d22bdc0ae813d0e86368c0958b1915c623bc239818916090106583810d15e20774018804500762c041ad8109082a2c0c0208af52002118c06d81250cfe425c57180f91bc6021c52082891dd62bca092c0db0da6105458184b507e20e1c1c78ee3156501060848b01008a00ec26284c3008203645598087005603e43cb8109008a130c262803b1602010406c8ab3010e00ac07c8ae3082a2c0c25a800701c2163c2cb84c103e636cc1af8aff163211442138a4e80830434578800715e603840848415160607645838b0106b6077401880450076131426180411566021c01580f101f22b8c0958f4a80832bcc020841516062c1c580835b15e2077401881251c361b940dd8af7096a11920ddcb0715e22bcc0188125033e07cc6d9835f03762bfa092c415160604c457b81f31b660d7c58c832315d213041c7815d106504265838b0106b62b740848ab301b204940f0812d025e2bdc74d8b0283c30434578800715e6010458381dd006200ec31f866303c23c4457441e1800e2bcc02284c50986023c7f4802b15c603c47a541259602042455980d915ba2c1c1ad810d15e20774022803b200229043c281251fd22b8c0b08642824b2acc4f287da82132b745808045007612fc26284c301ba021c01580f1021204940968127025e2bdc5718b031fd20da474d85db15d20ca457a900102b20784258847108762c12084c0450986131401d8087005603c456e8b01160e0434578859709de036c57a800715e6067c2ef8221047a178c7f48ae902b2042433086491e9a07bc57f45e3800e163c14d45df800e011426184c50076021c015858f0b2e2c8c2ef810503020a6a2efc5270a5e13040c48121223513be583810d15e207740188b0106b613bc31f8663008a130c262803b010e00ac078810b15b913be2cb8043007e2bfc57181ef86be241420c410d960e14bc28f810d03de197c80c83a288c72bdc583858f08ae) (ReplayFast.packedGroup 6 0x15f60f681f3050114362bf850d0af9228648c826104b6228204fcb9d1836027c61c48ed923a23b2086c10d07fd2276130825b113922e647e87899136096c45c47798eee1e2412c8778981715ac8904c078b223da4900826e8347011404881a304dd3006103809304952fee1f089ac95bf249456f892887d30fa445c83e111750fa612c88fd07c224521f2c3e507d226925f7c7850a4e188a5efc43d1ef12dce06980d716e52e7e8a98b9e979f3a4c19f83130839033602280cd222a09ba48ec26104b224725dfcc3316d231523bbc26104b61dda5cfc8c104b2246a5c3c06303652df607483fe8e5f03dc3974b7186fe13f25b5c499092221aa5b4c47108421c7c7728f1296cf0d8c21f813908e119ae3358ffe96cb17bc2f8862c96c70eb482a8f5702110aee15d802a96c315347dc8e5e96bf33ac69185751a4d27ee44583e707c627ea343c34d07561a1a04fcedd013d2d6e0958f3a96ab2d541c7838b177d2d5e31285ad0bf6147430d4b559aba0e445e1461b8c3605e430e4b5397e20eb4684479d9ace0ebc1d58bfa841f076c0ef8cd683d307a4107879c837306e45d54b51892a213a5a7c5ed0402156485e913c969b204c5a5c47910312d2618f802a968f1fb43f784790fcd2d0e0b28b9c9533056460d470d95321c3259ac4c11ef900de02280369663175478b4b2da1e618ba004c35900112cae297852707a90cc61d690551eae0cc21fcc0e906ce0fe2594c36f07f92c9e24f8b23a42e1c4a590cf5f0aea2ab258fce3106052c762b891d2963732f41c88b94962f2f6c649822519392c3e28f85fa95cb180c4748ae491c30f7c4704ae595ca23aa586c851093e217a581c93b093e250a57ec481102123a647484950932238a474c8f5092223a2579c18f0326032c256497387ce25ca578c0e100f52bbe5778b7d02b22e1a577c15d02c2302a575c04700920a4a0cccf510332064c06f807a942313ac5084ae7809207ac03d4ae5893e2392570c3fb23452b7e4a883e112612b6625681770cf12b561f383df108d2b4e438882f07c221024b9c3e111b925b62d88e3286bf0d7c4b9899486bf0d7c4b883e312d92b466388c870aea3232515c5250a3a2cd2019c033006200b45cf4a259456289251ad02f2062054a512ca25146a29b227bc4c706ae13da565c2d720d113262648f0291db2b2c4764acd8546178247bc20105c60aba3ebc8ed11ee1f5a565c47d0fad105e2cc84170632000247bc47d11ed053e0a78e00871315540ff826105be0b0c1208abf1e0e1c841c446b985a207fc35c4ac98b5a38b485985e0958f01dc75741f783e207dc140454b8a96374a562c499093e29aa35fc1cd0d7d2b06234822c951716fc2de8d7a9257125477649138aaa39dc85a875091fb23f41308259122523f64d3825712551b3e4ad8e028d7f15a435f833b01960bc41288207040600ac08f910a8c67156c36f86cf065a18ca2adcac10ea6156a37ec14b1515156e24a855b23d229cc37e86090c1616a42b188fc958312543a98ed323d2222a47ec8fd126a24f425382a891fb07341788f028ab7156c47e4abf83fe1554130917b21952af63128f2295770804163855904b614fc87d86ab0e8e46e42c2921a9573079488c4ab785e2048c7684ab584b2438218bc26f062d2ac62ad8e76955f00b40188261042d2ab637d8de517412aae8d5908c8e5f04a408a8ffd0e5d03c607b8e530cd603c480146cb8b560cb42ae849d06f2100c36583b6953f19143628a6a806f00dc71b4a99806e2c3a485c037121529de01b921494b300dc53b4a4b806e44c2190c0370641030601b80c093cb00dc72349b9806e38d24adc0371d49256601b8ea289fb00dc27e440d806e1032491c0371d050c5601b8314920b00dc6fa437f806e0dfa137c03704dd1ea601b8da8805700dc015407b806e01ea3cecbb3042233623c2c5f122f9025601b80948ecf093c80947438ade159c0e742b19d8a0ac208ac12902290fae1d784b107d635f481e471b8aba3f82370c5590dc10c361ac830c867b129c19e47198b3a39aa227c3e1089d1c362f98ea68d8b11f4362464986fa3f3a1a5c56f0c9104261a5810881930e14064470185a2325a0e9c1d320b11bfe06891ce88a3101422846e5859243d2371c5ed21d51b862a18f948daf14ac8cd46d38b3a3daa368c5431f311a9e0198e888d0f049c079842900163f92186c4b30619192617a8203038e192412846838aa2369a340c62d19a519fe8c986a71e5519e628e852307a91146025804708d216c422846699d0e175c72f465f884e300232ecc49075a312a32ac04b008a33145ef83ad197d0f3e25a8cc487970f3c1e585388c9343cc2dc81890535190e01b8db91c1918fe1d283a306ce038c1fe46338ac2126c2018379085612d41db45e78b7e3de2005c65b0d7a02dc005832e8bc700b406c86408bbf01cc03885088bb316942ab832d09e2141e26b870d076d13ce01b85031b1d1156065857105d639a2090c12108a913be1b68f3c89930a8c4f68280897314f42d2845b1f3511962d2845b1ec1118e2ab87050d9a0f8474c444f86ea155c1db43f1811e1cea1f6c0db00a50e862a181fb04b20862013c023004e054a1b5ccbb05fa32aa18dc3550635045e09581168193081c064809886bf0f9c1f08978864700dc03d8e3503ea1782186c12f084a))) (q (q (ReplayFast.packedGroup 6 0xc3e1b4806b061e0f5209ec66b01ba04f41279032827b04f433580750956093c36b9156827b03740c2807501ba2b2450580271d0e17ec28e861d0b22194c09e4ac981ba01d40c28d8b141519ae03a866b06da2b246dd8f3895932cc42ee866b0b5a037403a84ab030a0fdc794861d15920c9c3654b318cd601d42d685e101ba17c4255818507ee18742938b310d9519ae73980dd030a01d433585ad0c3a149c6be4e738b5a01d406e81850c3a147454e4e6b82c6056462e4e69a1de1f24168880e9cc7049c0968c409cbb0df48464e47954e38e620a839e93e727cc5674a99953231a2358c15502ae2eca335d0e3027a18720d1c1a310f103762dc82f501ba3cd406e80751c5a3d0439386b10cd6199a6aec5751aa91b2e28e91b081bb11b425580dd07fa16b436585f11aba105471c4d5d81ba391c03a82f51ab9395e0318b489abb11bc236919500f624742ee81f10501037672380710b5a01d4365891d0bba03740c5861d1592360c6e98f7a81bb01d43658d5d00e211bc2d68037031a0374798861c9c8f01d42d686cb0c360a9471ac0ed01ca3cc2719cae705252fee5fd89a4972b2e540b28cae96872d0c6594d5d85ea063a365c0750d9617fc505491997562f1c2ba8bc28d971b2c6ae8da9049e24626d0c06500c211c26aecd5d0d9601d43b3866723ca3d026aec6cb1e69301e6038c20995717ec28e9156980f30cc2ba8c2e954309dc2f04a9d8bf6282a540d1f71a39246603a8f4491732e7c45ac8a108f222e243ec2d9238e3e9c2608b3b03ee1412365c2f50b5a01d430e852d0a3a17ec362c2bf05b1199e6d08ca280eb1dc403a45cb993205945c5457f973e229423d88a0873713ac3ec431d86fa15441d142499e1a2fb20f7c52503dd08de1c0809880eb08dc03a86c5049e40cc80c82a51c6508de3628075063a186412780a9015e0e048199019054a063c09c847106d20e742a88630842b057c0b28b80828b08dc135407580ea1b141279057073e0c6400085ca81270b1416982cf116901d603a80930289068e48c84890735051636284110c62180428f8f8e812701d420891ff00ea04fc13b86c508e2019408784110be218442cc8d351f8501d604980750d8a18c47148600812701d43628f35049e1d9c22b86311956024c0a2827507d211c487982f51ba23a448af82890346470c124817b042a2c5c36542498afe21f2049c2f50d8a01d46d485b90c463dec6e9828080eb024c30a86110c321b1479a87670c6232ac630860120da149403a8283049227b48f081a390f22a82049c1250c2a184430c86c51e6a1d9c2f88631195617e416b8c1901263574540814504ea199c6e88e910afe331a049cf4107d201d409c81250c2a18642f8818f153a107426881a30126301a54ec6111af92a062f88d5d1502049454e8f1713c537d678e88788d8b17c423685cf1bea1b1420a8e351e7238e60078e378a3e14bc1ce4e358d8a10546fa85cf0be2003c712c51f0a5e0e92362c5db0b9e18946fa86c51c4a09fc23685f11bfa474428e852b0a4e3c5c1d28f39073938963628e2520323c84719c2f5032938962e78df50d8a0bd48e885f10a4e3866295851d12593836485859896930dfc5a4831685773eec0a782ba9a4f04946934dfd85660b626fac6251417122c322c6451416217a6f5c25b04b21f2a5c3c5db04fd1b1630c8ddb0d892a7e29882be8d8b175c2ed85cf0c4a18642f88125170e25ea245c6c5153e122c2418a04970f0b6410482bf1f4e3c5c140852512b613345c34de38ade185c2b6915e9bb705fc7b24dd383421d0a6d9c6a715fd36be2f885989b5301e479f4da382c22e526cecaf902be2ba2595cfc916552f56111822717a9366640c881b1b1f11ec4124d7d8be23c5a677c25b05ba0b14677492d9e2e0e92365c92d126224ec4a786cb128535765cd895d0aea21f269ac17f0312248a687c4bf001d3216642815f1a692a865cd8b471542343a6a3c0fb02a53186630816302ca2dea448c82323e22242630cb8f02c2304250dc4f509e2286a60cc5f120492e6e5698ad507c620a243ecc1917360554633457f8afe318443cc87910f931866308c149a4f3c5c1cf4c6198c205545ca466b9db2426423845cb881e3e3a2e4c5c90b02172a330c66b0cc133ae65082fd1971339e123824d009214dc1018207062d337e48283d4994b0ba414b4adf85ea315218bc31700550fa62eb9046842b091c2bf8adf042a0fa45cf4aa19a8e088c6734a9d998e329465a8c9d05fa277a1cdcaa107362a724f4c3711c31278e72f83711895241e2cc8531120d01d61b8850b20fe01d464949df93d2277c4f14a819d222a0266ccf2921a532ae2818caa997b130428090009957093c712847087d3249412d83e8948325ac52087d6992f0f8c1f389a099270d8c6f54907849a241a646c52523f131562dc829693d313d44f44c4b8a1214040f8913e989315b41eb838387a60e0c1a14235846a09aa02ec031098e0d5c02e4a119422283a5f5c04903ce01ea3ccc3e707c61e622bfc57f123324641164bd786a63d0a04fcbe1173a01fc04f4af1808a2bc25e7c04900f52b3606880d917d5199e2ed85e708e1194633086671ca6194481e83e120b52a065e7914893f724146cc49f997ae03445c5491d8b662b321a8c1e306a23fe248cc4f1150115fe4fd84f513f1) (ReplayFast.packedGroup 6 0x27e047901908d218bc7909134811f068c505806f011e02840d18121082a11a423385ef0bf63a1c587851d0a46060400785bb087210f462583d1013d048623481210c61069e293860f001d04862348467080a17bc0d382a50c5e017c06f85b70952367c00784350986248c1a08120834f17bc2348dad1a1e32f400741a3814238e404740a1811e01bc1b680a120ee404c1fb805f01c6129c0c8844101f210fc491800f029b14a429983da8143023c20a86cb014211a43188181070e108483e814d1b920f0c1d484a70196334c61c8d03202234220a6c46900de023c05084150c6241f47128405029a11046a8414d9616064421c800e825b148429983a4814317bc23484151bda389400785b70c5d027e564887918362e6c6b6408f813e023c03780a108ce41dc235819b00e2033c06f8a0b08d2119c23584051d0e17ec20e8ec90a3a01ac1878ac9180e06045cd8c1b16d20d4421c843b09c221e462640a1813e023c234840500de0e1c7ae81a3054a01c40678ec915922b4448c8c070102028407a864f0c96199433b8f11029a398c096847302e62d7a0d1d07d013d06062548740813f119c234808f013e060450585ef024a179a0c0c4051bda3d746518cc90aea33540becc2f0a01027e0478125013e17c42db84a91b6e1d0470c83f6813f01bc5bd808f08ce101404f83f707fe129c07181910882191409291c8813f2dec234840508ae0e1c6f68f5d1946027c1d4817d0196060440c88231036209c495881c83030dac12d82db17fa1fc20becb7b1acd027e6518b7b1b92306c6cc809f0876334a0bdc13d125212044a1413d890e11f4493408f880a11a409287850c5d01be037901900de05a45f7818122b2023c0c18045027a04fc07d841502a609ec202846708d20ad416b8fab191e10f471980e31b920f241df8f5b0196360c0d38cd31872068c68e413d80de05ec0b48bef1ae101be5f7806f027a37b4860413d80de022409e84a702fa03ec0a990dd0be60f4c6d18bde82fb36ec09e8a0b17de11a42028f5d06fa0cf428081618346335209ec06f0112119c79c813d01f610540a982b31e4202b46be8d46827b36ec233806f1e7204f42028bef17c2110443e413d88ce10145f7843910f901be5f7813d0bde37b474385fb0a3a147c291817d00de129c1ed406f827a17bc5f78ded1d0e17ec28f817d02c2059c0b6806e82fb101421e806b001e10720b0cbef027a17ec28f8e871bda17bc23483f702c2003c2dd85010ccd05862338bef027a3a1c6f68405083a0ca41fb85fb0a3a313c01382b31b9622e209ec17d027a058450584a719d60a920b0c4051c1a03ec25381970566054c1c28a0b082a3344365843d07b504f62348bef02fa129c233846b080a04f40b391a714163d7428081a318662f1c0b08bbe827b2fbc0be81231b9a04f41d48b9c82fb119c5f786510b6e12a48ac8e9f056605f480b80270681194632884151a4641f4719c39f1415348e32884051a4638360238441191e33445054d239c1a2f866fe81968ca311a47068467080a2fbc72b816717c203b43288d230bbe30be2dd887c97c32fbc7068e5702ce05ac23383fd0ca211ac7198d228ca3306c6178bc5180a19445f04e579c1a2fbc6e68c1b19a538362028bef087205b45848d509ae337346b84c4f9a22313c5cd4df786d6328a6d7c1851ec92fbe5f7818102f636bc6efc4690c5d372607190569b5f16dc14b4bef9b5e05b40b5840508d218bc2db8bee886b0f4c6d184349b7705ac6e44daf88d244d43174dad8b6e16c43174da38a5e149c1eb4d8f894e0f4a6bec4390882065a647c5f31c1908465c88211191d30e65cf87bb092a228260dcc1b1872213424a883e9873124c24d886a983721dc42084a110bd2f866188f1318a52e7660d8be1173a3c5461c4d7198363b9c61c4d6797c23c345ce4d599b1e206204fc13d04c2027a6a8cfa705b134f66b78d711a3534ce546848314c9313e5d58161184130be6178ee7189d2b9e2b891852119069e6c18ae71d92069c72b4d23980e058448c4ceb9c6a1922474cae511d22402668c0fb082a38940a9800f012e14841d24243848636b2662c0a9195301c40d94a1d99d632a250dca1b1439320e6eb8ddd00d9319626184c10a5e149c8ed4c2d9432281424f8a00978335146a88cfc977b30b45de838b178130b61c783911ab12c6e6688ca10aea3312335c66b16352ff63fb90890ff52e66632815d17310a3e0ca828f03212dae12d8261113d0d466168d2319062ff46b68d61025a03d401e835096a32d4443b8b6b10b92d465868b6b16a130467908aee98133044735815f181130467358c1099e733cc69e85751a65305e6328159182d351e71b800f0a4214cc1ce4c978b5218146fb842e982b0df433c839c97ff09ac38182f1038209425fdcc9717f52e068428c6096f72dec5c0816118112dee0ae815916f51b3e3678fa69727368c60a4b8382ca057c5c14b739ec615ea50fc53d0a861f5a1cdc39b0fad287650f8a1c966302246a34acd874a14dc0d3837e959324640ae8ad093f30dc46e1479d8f3a2ffc6b348c581aa036c5f840d781ae2b32310cecd0c411b5e29f8ddf243504f65b989f881bb39d4777407581ba01d479140dd81ba01d409e85270b1e061430e413d8b7204f42088dae8cd70e3c1c58b928ca70b2416690ef1189)) (q (ReplayFast.packedGroup 6 0xf45ec491390a221b4438882f1226217a578c26f1d6200aa575cdc115292b26581895692e725cc55ac2d5059a22c24b9c8ff0592266247dc8cf12e623ea493c92715352a1e5c7815d18b92a162d28a56873303bc1cc4a5f81d20e624e9c7dd08b61f421ccc3451d420e624acc64b162e12d45ee822519291d7620183790eb919965cd866488bf117c65c464b8c96327239ec53f0a861f7a325c4b5193d17362e68598820b04148f4464580e6471207fc0ff0c95152e0e682928a7732dc25a8cb489c7331c25a8ccc88bf12bc65b42eb88be117452f4145817619142a58faf028a194443b41458c8a152c39e9177028a25647c041458a9619147d786010e7a45dc836853b13a6195c28e814721822a141308f6d05d62a1c16d85550b52100c73b849f19061d342748de908ee0ddc4178a110b9616bc0a284e285d7098442f85cb05d609aa543c85109022802542cfaf1447299c509848110e1195e32b87d493a727144d2848110351cf683686011f5e14ec39e89690ca225a432b89d302ba280c167814b157e299a4e9c9690cae274c501c985090225c24e9c2df1d5638ac3aa89d3048630b48f449d394a22a14533498f8aaa464423b473d937a27144b189dd13a623044d289d706ee12ec0ff873c92d3201c43b8871105e090c3ea454b8a9625a4322497589322a1a4b4c6010a4a0ada465cacb030a3db22a5c64512d23ebc465854b131e2bf44ba454b8a9611e423e87fe8a9726244bf896f115e155477883e71bba152a465c6450bfe18bc7d789691196280c23e84791075280e506848710d5232e16f8a23156a11e44658a03058607fc2aa8ac384c206ea55aca4713fe090c4714a2385be16a424c86090ea21d343aa87051bd21aec51184790e2620d43e68a77a25601a2511c2df1446121c43282430fa5288e50488cd0dca20b24d1c2c321e925a67d788a7914e11e42438818914f268c23e881287b3229c1ec491185463b042d9918a8d7316cc8e4465381fe2a522a4c5490d710b2e1658093812639a2165c2cb0ca622a416a896885971ff43e582cb10490f3e48883ce93fb01dc78544f7830a376a0eec1dd09ed27e666784b519910f3e1e78cca9373288c6694911895e12c466148f3a2de275a322c9f90c8a19ae8b486a68c8b27e4322847b09122064244847b05a21f4a322c9fd0c8a21a416788f28c8b1914316847d111a0a9c86f869304b609ac651464593722444322898d08fa19aa322c64513f1290e65884b5195d1916316891113723b0c4fe8645058a216a511c4af199d191631589fd058a1914510c45b199d27f64e7847d104926e6488847b091220144dc82c713f318b465949b9891224ae23d8818924f247c53649118c5a244248fc48310ed244665988b9a2da258c8ce89da90fb0b1c16288748d4f27144ed8483103504de09b899a80bb000402e86a716251d064e2848313b51c6e6458bc502aa30c233bc83708f2219a335c80f08f62012333c48908fa29e2332cad51069195e4758481119d194650c848114d9193e23e84871411192e51183df148500d62a280348c8b2884433438b80020e441c58ac28c8718c49064613932a275c16f8a948b7f354c17e8d288b77462c1404565808a012c1e9455d839600aa290c2f11ec9141e16f8d528423084464d44a585ba46e2235c2f1047d10f616d823f82463d920b0c16105be0b8c48f416192ca0b84488406f80de058426084bf00020c6411f8e8108d227e471b90e5160e19ac50d44398c622c2221ac62f161108fe037843500de0db479e8161047e41f48f1416182c217bc2f34435a26e09aa1a8c56b20490ce682d86570dfd07b619c802a82c301bc0f6835100de3a040f684a702c2363c21e84351616179a21ac62d0be210d20f6c1ed087210146a8423d8a6640920f6c06f08d6119c0b084a5008a038457889b903da08f48428281082a38ca11ec06f094a4024362823d04d5129603784a51d0210146fe8d7d1aa112960378e811c2903fe28380ff07c627f2119c41516a90586037836d0f1e3cf41be81610aa208cc81f823f9bbe37b2119c5ef04d6065e119823f0a710586037836d0f1e058409184a7032e0d46065826a832f41f40cb416180de0db43c781610c5a184c252826b0aca0b620b0d07d00de0db43c780ef06a237c479e846913f2392c0b0450787ce03fa21fcce50446089c5f2443b8cde1c7a198c34d06610f866158bbb02aa32020dcc1b918410f4663e8bb502aa309a071c0e320250f2e48290fc8787055456843bf8e3e19b433182b480171c7c0058670874f000418c8f391c4a0fda048c3cb01220a4a1c9c20314ed0e262f5871a86a3079c6f3433d8bd644ca187c5431569090e2a083888123024412142b5824e0e9a0edcb2b1b4506ae2dc8ca4834707946e9418195d6190a0bec55921f5030617880c0829b1574283412183b606aa07fca3f07c22862050cd5d1a91027e81180a880df01bc13b8125080a16fc00891c905b1023e0cb90d501fe00aa037c08f1e42023c0378121013e40640a6409f8142105404f8d47141617bc587800e829b10e422081908243119c5be83931e7240642538191088210fc0a68d6307b502860478f21013e028423484670242199c2028a0b1eba05f2090c0a108d2119c202809f011e37b4743841d213a01c476486668143023c2028fbf0839) (ReplayFast.packedGroup 6 0xf0c1018a25025a2e6429a90e50b9e37b2096ca250f1e051c84291c3082a0e7c5de8a01140a28643ae89f681cf080c1e1862d025a11bc23680e71cfe36c400b8087051e0c8a073c0e71cfd04b610183c30c5a11bc2368575046604b42c780390f2a0c8a096c203078618b450590851b9a1054208812d162508ce10180ef01ce334c1198f310c9108ce61682331b9915d631683f1944a334a1f4c9bd13ba128c4d643c387d20f0c40d8b5110e2346c13087d487870fa41e1820319a50f0e1f883e91bda17bc2368a25005e2f641e183f115d6396c1f48ded040615d21f4c3c307e211bc101845707d2175443b885116a221c442f85550b5239dc3a786db1c2e044c0c8860d1f5e0b0430d80cb178d186e4388dc91635183643880e3163517562e783f10bde0f0c10185d50a6b14d460b45d58b9e0f0c1f885ef040628942ea837d0c1a10543de800f1a8e406417c460d879a25722eac3c307e228945758e5b0b9e17bc23682030aea003c017c52f0a4e31940178f5a8aeb25745bd825b1dc62b2417881948a6b2c1400744cd832a40ec0c843f184061a0431683f087870f0c266837790ee21442d4881b028e115c438855516a2217c30284030e9e1d3436d8de9085611dc195837306f20ddc420882f23823ebc3f782c11b2913361e182030c5a2d4466943c38786080c1fdccd307e30f3465143c38c5a173c1e183f1170e1044300851f1f4d0fc616b862c879b396c474826115d50f0e2e7862d0bde080c1e18faf21821804630851f001d0f0e31685ef0b9e11bc1f485db08da080c2fc8a5300920f0c07d800f04f6343c0a984c10a4e00041e68b0716560fc45128a0f098e2c521e1c1251ce23c5c26689ec842721c45288a9515d62fba101cf350426176c1018f2120fa186a101c2130bba176c740907d04060b6c0bc83fb05ce0f0a1fdc203054a037c0bc907d0426176c51143c3944a34f44eb887114a22a544ca8a3914ce16a4570871284070a9406f805f00e23c84740907d042617742ea85db07f6123c0b684ad03b6080c11e85350c1a17bc2ff82c1001e0f0c5e3453585b219ac2ba4203848e15c4064824d0a6a080c137890687f70a9406f805f1d0241f410985dd0bb60fec11e81470e361bac511cceb002a2a72375ca251a7a275c5288a951472299c4a885a908060de437592048e370fec10982a50bba176c740907d01be35cc6e58a251c6a34f451143fb842617742ed8e8120fa0fec5af8d3d0c1b275c4388a51152a26545338951058a36fa2bacd2d1a6e350467b85750c250fee8c48a251a7a275c4388a51152a184c4ca8a67232e16a430683fb0e25084e7408f3504260bd415280711e42084c0b8816b02f2050c17885b31f8a2a7c1f48b6519d61c6c5a88aeb1cb62b2412d8a0b0bde003c0dc4b6582860fa42d98f21144a1c6e5b78c53001e1c6c7738c30953f0a94038821302e23f142d982f120fa05ac0bc81750bc22d94316800f153e00542d991c91ce2103c14c81a121292a7e2d98b65001e3c845128a9f05822f0254fc5b3001e25ea2e9ca250e35084e83e82128a67089c1158cdc85f3149c01783da838b0714813423d953e2b6a109c2a501be01cc5df85d304263d1c6244213977e0a942e98c65049e017c29982f9177e0a9406f85d3002a030c4c98c65049e01cc7908e810426009c81591d90ad208f41eb4213802a2d7c1098c078bf60b625afc13715d62b2472d825b23d50be61528bbf0ba63194127805f05f214ce3af8ada85f3174c152824f0b9e3a045b2814307d22efc061832b1326319406f807100e63c8422b85330332044c6038b5f05f20b040078bc195de2f1a5afca51152a25442b18c9685f32f045af8cf305f230464b189dd05c6246a603c13716a22bac5648e5b05ba096c0078c1c8ba70a9412785d300ea2d5c5fec87117cb2a4c5efc48314cd174e152824f0ebe174a5b6c26f1f01174e5f282a5049e017c5df85d3144a2db456d45d3854a093c06f8f211d022ff416c85ef17be174c463800f1d0e13225feca250427084c68d8c051aa6322c69f8bc5044e056c063475f82ce1d7a5f2cbe517f926964e2848113492f960b38be497fb0a9412785cf0c5a2d9406f805f00e201cc7908bbf028606645128bfd058217e46038bc7023e3044491800e980f0a9412785cf1d022d9406f805f00e23c8412392072082003c0e38c1121923c5c5de882e97fb0a945df8071028601cc0cc824f0b9e2d9406f805f1e42047c491800f04fd2fbe4ca8a671b7e2542299c3d306c63194013905f23b2137c1eb8523047914a6294853307ad283e4368a0f0902298a5f2c2a5049e173c14b4be192ae277416e899a8f7b2cac20a812d001d1ece3d987bd09061daa5efc5b30bc12466536814b133502860508d008787301c1e1891897bb076c2564bd98b66003a5e3c877103621c46ca87ee977f05cc152875f049d25a64b4881a8c3701d42dc861b1e62288a5ceca670902284a5c7c4af19412de60688f3a934f2fec4d349b383e6431a4d3c9b307be269a56dc9df1f012786137841893bf256c15f44ed93be2784276888a8897165c20b407780ee112a2f2d0d315b607d60fa85e496d332c465b82f9194d2cae00083191c492c0e5818cce962f163c2f240818102020c5bc42139a7e2f141098d1a962716cc2cc4b0399a612cc6644afd8086))))) (q (q (q (ReplayFast.packedGroup 6 0xe454a89dd224e2c4c2748409080e24641bb895705e23c0c7b281c7039a00ac5479049018a081c10989fb0ae224140bf824d01320e6458e4377a20e1aac382830f1201084e52b8a6d080628fc51283790df6399423b40ab81560bc401791271e0613a40da81cd0b4e084c4de8a4f05be265a109c2130c260b7c2aa89d509b2371c3a78ab11389084e1098997164e2992109c9d713aa1ca46eb40ab805e0ddc055912709d2112c52889bd1276080410986071bae1c842d3914709f214f4526444b81560ddc2d48dd50e9a37a4109891b0e26250a109c7550d761d346c28de9015623dc0a589c509fa084a1f4c58f0895075e0eb8a9b090629b20ebc1d71332080e241898483af075c16d8203152629542d48dd70e9a37a44ed871314d5080e5fe82cd03ae14fc0db82f11ee5075e4938be507d2080c11681d71332202427885c712c50fb629f859b0aaa486c39a87470e8a1c3c37b84e683af0fa4101822d0706075c52a8a8d12e613c45568a3d158a464c3a8870f0e0a445c38e81b5065613844aa8571019642948b9853704a60f541a7c3dd0a19075e1f48203045a0e0c2cd853f059a17dc3a387450e1e1c1437b854b0f561eb452784f12222445c552871d236617140eb8131069e0fb22a5c2cd0b3614fc2fb87450dee1d1c38785550e6a3a544ea84e789e21c7421185c487d32ff4101822d07d226644b9853f0aaa04dc6b243e9840608b41f4897314aa0e0c72c91930e9e1b6c37b84e112aa35d485d910b0656160c089843089c3364453543e9840608b4166853f0aaa35942de81b70706166c74a83e90ad2448435f8ac887d314fc2aa83e91ac9080e316802f1d85021e2d78f90805f021c03a802f10e1064e7bf886c805f021c0c9802f1b42080c17cc5b914961b3a101c08700ea2944017819314ce100c11685a5049e115c0a38203091e05fc2558a3906f211dc37686db08560cac1968a890ace16d427384e10f5206aa101c193005e3684485808700ea299c528824f040640cc2f887710b7228e4007849d2385064e0438075032612ac51c8a51005e08b42d2848f08ae17545338403132a052c1bc84770dda1b6c215832d151216d4195856709ce093c27087a91c2e044c2c6868112a218642a54193810e00bc2ea82f9040601d4533899502960bd403a822d03263d1c09c8f41151211c41b489e31506319a17cc02f045a021c03a8a510b4a051c0138a670ee229442018457147240e41bc849d08ee163437689510db610ac6ba82f88bab021c03a8be4899b29ac24e8a3c87f7261424e8978879b271424e89ac8707168454240ab8baa2f82043c02f045a021c055887707060b5c0178087015618bc6f6896887073ebc8368912815700bc043824f040602ac1c18ded04650e0e017862e846702bc73f40ab805e021c12782030c5e37b43b38f0f015612b40c185fb1b9a19e409f8c92815718bc1278da904e60fea043c02f045a021c43b887110ea155429f866b16a23592043c203005e093c31382331b520e0c25683cd1cfe2a645538415027e29640559065010e3052055ce0501550f36101802f049e189c50590331c8e37321c1c203005e189c6698203005e093c3138da9079a09cc651423392e60e0a017c02f091e08cc03a85ad0956133431286818e4e21c45288a3914ce25441bc84030b1a0bbc324c61d0c3714742fd458d93ae26542c6814b0c1b080416e86ae899b08cc03a8bfc85f30cb4544423d84c216a42aa86050eaa1aec266423385f221443b58233005e123c30682e70479183643888770aaa16a430287d5103609843aa86bb100e133616f914d06090be617c860d046600bc10184ad119627744808a9504c20b3c2f780390ca237b42a885cf001e13345bd895d0ae24842306c2f9124d1756608915d22c1169e2d485a7149d0f0e5cf88f285f308cc1e182f905823ebc15c85748b1b265416289d68aeb26941628a0285f30f0c01788cb078600bc119848f040615d46f685cf05f20bc42c644fd8dca239438988ea85f3080c22b858d15e6044c2ea84fd14a20be44ca44fd8aaa18344c084fd1161183616f91e90e9e1d5436d86bb0dca239447585a91c2d17564eb89c5137a155473b85a91d7d16362f784cc8aeb2e74017848f0cae15d416d91e90eaa1aec50186e5134915d622b802f091e2e7432b8575022608cc1018af30b1915d62ba89a48b1b08cc1018657173a0f0c2f7802f091e115c2c685750226063c7718e7f0b9e13322c6c9c5137a258c6df891a8aeb155427e8a010486260227ec5a90c0a1d3c3a686db1b0a385c21689850b1a3e22266c21304d62e7c4ae8af5001d0f0e335862d0466080c3d98cb307060b9c2f986c50a62256c5894383840618b416c8cb286ef155476a4323859a276a156c2df055a182a17ccb2314cd0a3e1ee831c846713dc0174197864e13f2096ca4509062952073ce4b132100be017807510e22af45f2402f84060f0c017885116a2217c073845710ee16a443885551cee1d3c36d8e170226363413540e7805e2d4410183770d0100be07385ef0786080c0968233005e15441be826b0196382c0ca82f9032d00be236802f04d64394147841116f50a3e2f780cb099908ce1e180e7210a04b42f782331bda15441be8b2b0b9e24b2119c12d08da0f0c79e856504d6382c06586bf070504b623680e70bde) (q (ReplayFast.packedGroup 6 0x2104428886f065a155c109913910be123c11ec403045316ac78191ed1ec9084e43a853f0fde08047b281130712217a017c01505ea00542da8567006a21044388557100e00bc716885f06f208a4312822d0426206c43885ed0fde080412d82dd0faa09ac8a68ebb164a33ec35b8301147508a601a80150b6a159c4388807005e21d440d822904261fba114c2dd157502ae36c8aa4806b005401a80ab04070bbc7b641939f76053617785b9149638147d38e5504dd039e2da84c1025a3e9a055c0150ee2039c01a8015005e02ac5288981148a293c51385ed097a154c1bc8229045a13c44de8d8711c902ae00a803501ce16e417a85f1005e080c055856f21e60d2c7628625045a05340c98995101225e42a984f12352371c3928f971161064e201822d0b4a123c0a5819314722a241bc832d08ee1bbc376870f0db607320c9c14b080608b4247819306f2155c23b86ef0de61c3c71591a90dc623e20c9c14b091e28dc2a984f103261bbc3828f9711b9064e3cf847715da0dcc1f484170aa214e4103826e829b299c53283990aa613c46e387251f2e23aa055c28d01562654404890f12f20f341bc814d045a46a42ec870b06be37a47d782c104790536312814c81570a342dc82c5029608a411680ab0806254451c82dd0402127487b40ab8156064c4a78931093a46a47328376851b26145338a65145a250c16e8229045a46a438886bb04871b9447542298c4a3b0a101c2031d8a27144eb8963135a275412186250806052c1bc822d08ee39948d44203938a275c4b189ad13aa090c48d84030156052c1bc832d040211dc37786cd0e1e0cf41db85730df5039e00a80e714a226045228771144e155c00a89bd0b6a130417a8193040624ea0c9c2c505ba0804886825b21f1039e00a8771002a0bd4073414d9bda280a073c035002a3d1c24784c1005e064c0a680e7040742c46ba83131f1d053616082c51f5e280a073c5670b6a3d1c24781930406039c487895112620ddc0a5855706f21bbc3798e2b0dc6228a073c4030ace16d47a3848f1c5a18941168193045226544bc855904b608f43778705029a25c47d780e71eea287c2bc423d86f2100c2f58a031f5e3dd423b815d132222c425d86e08453052c16e8201221a1abc355850f06f228e412d817c81cf13a427a80e684072614533894305ba096c9078ebb11d5064e4eb8963138a26b4201814b0aae0de423b86ef0de638ac37188c0825b38141778f690b6a064a01acbe5006a04b41148203002a2a3447f8a550be21dc42dc8a4b0b3228f431889db0c86101c1968261068e3422101c229006a08b400a853f0b361dc410185f709060b5447542038e8e1c3c1014229806a005409682ef2301064e17c819304dd00d601a8be4839b44a44a94035825a00542d6873905de17c45258e05089639542cc814704de0d2c0c980ab006a2a3452a8a6b12aa0fec51e844f065a17ac1bc86ef0d9a1c3c1de83b70df6254c1148573220900d600a85ad025a0bbc72a8e050be2292c2cc826f0696112c0c980ab005e256c85182c10a7e449c7818f65078613a40d0817f0af239c47148723082618dc268803483273d1c0e5817f053504b600a812d1332064c1168a6b02962a4c52a82f50ee228f422786ef0e1e46a48c08a8c832700544b9899914d6052c52a82f50ee23c0c51e844f047a06d40e686ef142a2a32096c193002a2ad4116859b05ea1dc45f2853f0bee1d1c366870f08a618c4716812c8407120c1cc4193840625cc00a85ad005e17c417a8771224e3c0c7b282a31caa13a40da83830ade43cc1a581cd03120a34589826f040e09341298bdf0a7e13343a38705032615e2266ca0b006a153c0c0428d93de0a321c1cbdf0a7e0e0c7b8825b05ba451c2ac8dd91b89113e1fd84d8847b0fec11e412d891e04b4588848314ca0cb437d91e7089e13a45318e4b14090fee2668a54879b0fec4c04243879a26f211eca55133229ac4aa89db147a052c20183790c19064e2ab8553146d02ae2ac8553129d005611e8193015621dc42885a910e2155416b90df0fde2d4430287510faa1a64382854304b215ec40d82e10e9202c41ee82d71f5e3ab4465801515a508f6055880710a221dc438881b16a208f43ea4193815621d443b885110e215545a8885f1c2611fc3a8874d105e1c1431b881b0faa19ac7cb8545032502ae055824305ae3ebc27042438486249a270c2430ca1136652a8a6b13b228f2240c4071d610c7e18f81ee848702ac12184d905ae299c2408faf14251366055824305ae3ebc055824305ae437c1e1826b057a269432b82cf174602746168d951251118e1be870c88970b9c1f6ca4b15b616cc72a4243825a2f94055802f04863b5c86f8147058218b4761822d0d4e0fb453588ff0a2609842a1872104262a9469943ed8b520fb42e391231a65090e05582e70e8245c4316826b1a020b84121438389062712121cf7112a9075e1628b22829b15042314137865a0532055c0ab005e075c4cd813712c626042d489950aaa18143a88705140637b43178a77116102ae05581d70c5e37b432881d7015618bc6f6822d0706195c0ff8b9d0aaa26941218fa514090e665228a65235228b21bbc943127624c40a589d8842716f46ba8f1d18161afc1b28e2f067d02ae0eb80ab05823ebc2ba40ab83ae17bc01780ab0f7e) (ReplayFast.packedGroup 6 0x18c416b85f9014203347a483a3046e0dcc4f08d830396039c23e84b50ac203c416e898912ee25fc4c585d9101103c64e489ab1376272c2ec89cc81cf195c33c847d044e0ef2066c8a7027a0b7427040a187a212d40aa404f9d9e455c30d82d8806702443e291871e6a05e40bb81731fee13ec0b6816104ee09ec288813b052e0a4c0cd90150b2216f40da80cf0a12040476b84ad00a2088401a862f019a123c1d48ae7065635ec8aa803306aa028402784db14e62024568814b01cd013e02784a105d6063410782fd0c6a2fc461f80f118e106365f98c751e763102080c0911fee1f140bc862f1e6a05b40e780290412199c16c40a1806602840808bba82c3024431787c5230e05e40bb816d02c23b5c0288c0682c312b4048816d006a18bc3e2817302f204e48b58e3f01da461c0dc87bb07c23cd40bb84fb031a0b5c0b0847d1141063616c86c50a5a14dc1ea86cf13be2a2c20d4139852e1bb41494101809e311c6aa8bf919b634846a1812b0b860772070cd05084e30f2066cc8918a2353c692872f1a2d024604880c58bde38ea048c13901220d5c3088f78812304e404886190c22040480c81ab16f609dc13d800f0b3200d40c484ab0dde17e400184d1031a09ac070915b018a03320c6c453070211f44d589c7139a272c25c89ba8123040480c81ab027218ac16b85f916f609dc0c4818d012212b2080c5e70272040416b8630820300d409c82d90bf206ac1ab86150c2218648a884ab232a04042238a5f242244bc811831101522d24127853b0c963dd4439834b0c8a138c27682fd034a09dc2fb8fb2834b0e540d2895908fa1582223c13906ae18440d591510202186425582d90c2a00d42fc8b7b04ee09ec001800f0b321344203844704d63364156839f0a0215cc2438a1b09c5111e2298381088e0e7c453444788a6111c673847d09790d5e31781388467009486441ab83560b5c09c85f90d5e18ba0d5c631027304e480c84d68273133c0918035035604e425583571bda2a642dc84cc827306ac09c8ded0466175473f4233849e08ca09cc4cf0316011c0d582d90d8a3b5c296853712b61b8c2568139083209dc13d8b351b06140413586e4827304e45b3903507a91b8e16c81ab22ea39fa267c1ab0dc6063c6f684ce8dc7179c26b80af068a1b8a26bc1ab1cfd133e17382d8899b003c26b435783563b3c16c41ab8bce0d5c65581ab06af0d5c6f682d7006a061426684e1114e0b7c65d435786ae00d4379848b08fa261c2678e47144106ae1ab817f04ee06ac16c46f3a0664374371435786ae0b646e6903321ba004437143578bf60d5c6e646ef831e40643288b3308b6133a2eac035095a17544fc46e38dc600d2376c5bd22320a02375d16b052d1a9e24e86a68dcb37dc2768cd48dc7093c4fc46d9a1a2326235fc45b11a91abe30886151831199e6f686668d3b0f1405c468185263ef40e7415598fe2edc0aa8c288cf32f4c5bb81551791055e0ab8c988ccf3a1c745466180de01d20b1c1631965195e60f8c6f02aa2ea2329c36f20fd1946631815d172d0d066d58340872b04941ca45d5878a297a15dc2bb02a200aa0eec0d103b9058e8d08c6880cf019c2ea415f8ca2057c0b18c0c8ca331ec0ac8c248c9f34dc5e1815b190d19263338be48c0f181c688460d93e62bd2303cd0917e2340c5b18c708bef12d465345d589ba27aa2e2c4cd0ca11076202841c83db15940f683d280a712cc02940ff86be03fc16f857483eb1a740fa8702842b0854543435d98be056460943578aa243021aac35d06aa35ac1ab8d5682af055c62c435d86b20d722dfcc7d02b62ed22d3c12312d90d761a9835b1abd0d561aa835d1ab50d462608350807b00fc01e8bca8b1b31e461181551761055e0ab8c0e81ff03fc3294575934e2fec4eb405386b2014a2b9c64f17390ad633082b48ac325244978947127212e44a24395872a107a2aeca0907be28ba2a5c35f05ba2494770914489fb27f472144fb80be2ce2231c55108c5139e5638e4289c3121c23e896e839b100419685ab0db6371c0e644d9890e11f44ff44d787ee27e2267c48908fa29f2266c48708fa283225ec8a1139512864e8847913511276244847d139d0e76201898e8703113c17e8c5f02ba2e42188ce93073a0e0418880730151114e62c815d1715113e62d815d17190fee2df8d1a87d323f446943cd84ae239a1dec8a1128d0e662de912d204e0cec2ae438985c2387a1c1c4e906ef15ac89241d7893e075a19ec259122d0c062a1825903f6087217cc54304c201a455284e923e90b56178910e825b1584162812c855b35d48588313166904b61bc84a1029604b2146cbaf02ba31da11ec16b0ebd07162d784fb0389070e0e184fb099d084e2de82128077154c27891170076135a109cc0b0d7d04b690b91fd0559039e16f89c8805f0b148864015802a1dc401a8851002a00bc42082ef10e2155c096881b01ce0a34437412d90e2210443a812d10de08f411691a90b361c2c31b8212847b0cb42ab885f093a0bbc11e412d85de38b40968630842719ac90d412d898204b47c0402f806a2104428801510e2155c017886f05ea084c40d828d851a08b48d484f11b8e1c947cb87d4851b18942d68648842700d443888750a7e00bc43788071082214440d887d042608b48d48fb12019084e00a85ad006a))) (q (q (ReplayFast.packedGroup 6 0x478414142bb9e062ae476041b7858e06da14bc4bd11424472149c8fd0f120fa2143c5ab026d0a160088800800300045b6427580022c4a138c0010b99092e00086b8848b000452f409f8002027a11ac001046908f60009024846f000460042278002463210fc0010bcd06060008180841f00043c2400f8002003a104c001242107ce000907a83cb000470741dd80020912001c0010005076e0008fa683b3000481141d1800241720e1c001050d07060008448835700047bc41a580023e3a0c9c0011e2d062e0008db882f700042194165800214e20b0c0010b31056e008801482ab07045e740a58296029209fc6051c4616a442a413d85be2012092cfbb057502ae2d184f10156157a073cb6b067a22f206cc0011f01034e17082e30ff903361748192818b127c1ce40bb8aca0f2a02ec38f00b9029616386a881230b0c55f408f8ad6070a03ec08f032901c62d590c280bb03641f5405597023022027c17b168d00e630a8de2800f16ac3194001817600e40038001063214bc28f804f0c023c8483e8f35074a0e2c03785731069013e01c80bb20fa000418c815a8073001c0008319097e1304262803900c60124025809116322c1c3e081b30de100e60008319007238940038055160e0494601804f1b3a3f02027c00700aa2c1c7e08001063201545838125007209ec3788007017638dc553806f009e12fc23e8a6e809f01540278b0680ab02ec0528b08807301540928001063212fc02e834515660e44066803908fa059457c827b0de2281a02ec0550176001c02e838b019a00e45808ab309620594582803315f10176003851f14161804057824f00de15cc7e04055960e02ec05280c4809f001c205403994e2001c41b401f965a09aa003c039003e41f4003401f809e00e4722800780aa02ec01c8007097e131400f4007807239042ee85db167600e400384bf098a1f140d9807c809f013c58b4055807209c405d804f00aa00e479082850982130c23491d9000e0a9474087c501be481c0ed838b106620d45cd84d480ab013c05d85db04ea00e47908e8100b9013e481803980aa034c01c804e80ab00e405d800700020c6429385310982130c0388e371c4a0db407480d304fe09f409f80e708d2043c8ec80551c9201ec0f2824b0c1a2c643f940e785fe000418c8e371c4a03a41b681f10ec601ea069c0bb0bb62c2203ec001063212fc4cf887a80e300e405d8b090bb601c403e827c80e302ec58485d70072176c00380010632147c262827d212a01c4057838b200220d203ec4bf098a32a480940398176000418c85270a5e14c428f84c1098611a48ec8039024a04fc03e8e371c4a3e1c1b68beb15ae40640f9905704d60f6c128818b0f2d01f626084c3017611a48ec80390a5e03142778a0b0c4a09ac58e80d280730494000831901ce01f405d836d074e0e1c1d484691612175c1ee84c10986476422b8007097e2c1c3d7813d0c4a00e45a8827b15fe25ac808887b0b521be209ec62d00ea223423d886481cf02ec03e836d1612175c0008319097e147c262901316fa01c484a8a40818b147c54e407d80fa000418c84bf024a031413d8a40818b02ec0628001063238dc2348ee31416076c31280d3895a0692066c4bf0982284450940c58a3e000418c816080fb000418c8e370176147c2eb8a9c80bb000418c84bf0199013e25f84c50fc609f2020c7790f25007e073827c800f049400f80070176010415285db00be037c087823d1245010605d80070b1e0a8c2f088c70549007e00f80078176000418c8527097e147c26084c5098603141b6812500ba001c09e80fb03b211a40aa85db0bae09f484a806300e200ac1fe873b02fe2442003c05d024a36746018451024a017405d80c51b3a03a47878387072e001c60180490002130426191d91612176c2eb804f008236ca02ec00101760494062805d04f60c64297851f074a12fc03e85d709de290203ec12500ba130400080c5063214bc28f83a50b1e12fc1ec8aa080bb04944848125017611a426084c323b2163c2cb859300ba14d48ff85270a5e28941ed810f00a9017609280bb027e03141b6846901d2130426191d90a4e14c458485db0bae406405780a915460e1c03e81d1006a09ec5ff8b072032000418c85270a6212fc57a80d300ba013c0c58af7159e2bec4b5824d05fa23b4133405d95fa0172069c0d3159d031605d84690b2e031405d8c65160a47fc51241a5944a2c12062c1a5167e03146d741a5817605540d280750c4a19220d2d01917b90636662828082ab055448e41618bf6056e71b8a0a82ab02ec2eb8b08827b2be4559815b15d104062b88aaa81e3019402f83fe81430f142564033814205cc01940cd933e1b043eb4033814205e4019858f0dd60332073c7c50365033601980a102da03342c7817904ee0a5a066c58f0b2e164c27d81770819028601980a1019a0e5c25f84c10a0210d400083190b1e165c2c98b0708162ba423e815915ba09ec4b584170cc229ba066c03301420316023821f01f234d2050c0a104ee049401940a1806610e42c78b0f1f960a5a048c06500c61eda027caf702522b8a019c0c50bce02443e2918702f205dc0b984fb02da123c01984ab18aa16e47c78e3f0536013c0e3856f017e09ba027cc550b720a6c8b5827704ea3fdc05c87c5230e00d479a84fb009e) (ReplayFast.packedGroup 6 0xa3c00a405d8162016c0168d1700ba03ce1b6836906c6181a02ec05b18e200b468b829f00ba412c83e8bab1a220ebc80e405d80b606e461f8c7101ee012c02f8d09076a017433882eb1c7e33b202ec65b0d7a40f482a810902b22eaa02dc02d1a2e050c14f816917e2016c68883af01e6308420a82670962340c00a83530842119c02e901117563424025901481e705a45f8805b1a220ebc462802d1a2e06e461f829f024e03cc3438d0900960d8c8258bab1de640f202dc16b1a0205a45f8802d1a2e050c0dc8c3f053e03b41b68a59179e01ec6848ce1048e10a4029c22b1bf61e2a016c1b9187e109408c8c7102d205ac5f8802d02760504610871f061a19c4688865b00a6041c5d54053853e1bfc1108138805b3fdc27d811918e206e461f8425025600fc14f810b00b6066c80a8511019e2eac688802d00a504660dc8c3f084a0464688812f837230fc07b81170cda198c0a38511025e090a08cc4250966002202dc05b037230fc212812b0216046433a86e70a223cbc230410b82d634040b48bf1037230fc2128457091e0a7c61080f3061a3444076810b00f62f3c0bd8ce1048e08ac3c542eb8372045461f42e39a122d4c1d581771a350a7e3e28ca282b334447df8d02825f31c40ac8c20821730841a4836d06ce0d8468b8d031a1204bc18583b508460cbc3618663021506e60b78bf1026a066c14f816702e6346c07280ed175606e454b8d10853f2cdc10f8173002a144468d828f89623442146c67b016d099e1c3838f04cd0a2e8038e9317e2231483a426983a243fa133d0451755090e7898c20841f10546104107826a30fc0838457041e0efc2138d0907820fe420f420f88ae346c2578eb3002907a632e8bcc82fb07ec12c817c83af484c14040d381a6204417182dd104d06ce2b7861c82f7011c2264129880a083a06ec2dd01ba129205ac48f094e029405a8129138a299c16f91e90eaa1aec42f89c514ce0b7c1214129a32e08b421e81290c161d346c286fd11ba04b44604129825217bc04c822c8253465c43a881b0a921f5207fc54304c21a4438282ea816b12a4052812314da08b47b282a305e239344ab81b5016a247c54d40b59eca0b6c15185ef049605ec7b384e9152a1cdc48040a580d612a449384a7091e02d45168a3d135a029442040b5880a02d42e084a9091e087c31580ff00662d04162832281ff0cd43a786f70b4221d442f881b0d363c0474b886c816b129c254859b00d628f45358a9b13b604b443a4085816a098412d889b010a236489b809105ee1dfc12990f30ee23b1424788c90c4a2334467837907c6235425c85d90fae23441c98f52816b098446b88cd08f6233a042c2610f9a098405a88ab010a024412d889b0efe23340968095119102d6042801101210216042842100290216042826104b6226c12987cd1ae622ac0eb88cc810b3bc43a986390932098446483e3096e098446483e304ca098c12d86bf093615543bd877d11363bc422e84590ea218d436687051ca602141dc83bb0a1e0cac19691b307062342042c5550bd2226c05a837b010a2c8428d88d120de1f5a06bc59b0b42458a06ac55505be07fc561409194021364415404f8fca1fb402787e90fea02743fd87ef092a1a4c16f91e90ea21c142aa847b0ff211e43f387c70a860984048857b01360a3a04cc4050131013e3f7804f0fd611ec03587f8813316c40b0404f8d2602743fd82df0fde12541d4847b0ff21084256804f1f5e0b0404c409d8fde02743f680d50ee21fa425487eb08f61fe431287f70fea11e403a84b90fce1fc47ba8fae81ab453c04e8fb50ff218943fb87f50fde1fb40278faf0cc212042a883e309260de41d485b905ea24847a3852b0fe60d042ec8eb50fd502763f687ef08f21f9c6f6847b0ff102663fa86931f0a1f1c3f282610a8609ac67e82f50ff616a43048f930e9a11d4878407f8aba0f9c1f189f4807b05e40b68e0109ce09a401e8015094e3ba403f809906be03fc47d8baf18ee02740a58a0481332cf410f407f9c0222e4035c5ef043d00f6134817902da380427387c502e605dc8c3806b0366026406a80d703d203fc1d4803d19d22f9c6358c3b02522de201ec03d00fe057461a407f805a05746398bd105fa077c094807f04ce0f9414f41e99a3e31e4678872f188502660bc817302da38041348099059506ce0bc816d1c021f148c38ee902ee0a3416586010ae611f45c18051114102667b2917680d705e40b98f651dd209a40bc816d1c02139c3e28ff702e605dc317864f01320ea42538f3503660b2c6cd850b00d506ce63d8c4517ea2ecc69d812b16f1026607f83551a5901ae77485fd0a46149404c87c5230e01446cd85ef09ce13ec7fb8e0115b212b4035801307323a141a1828b005206cc0f487d715021eec21f82971132227c0eb889684d305e40b6817302ee12a4255803504d206942c8848b20da27b414d42698f8a461c77484e709f63fdc700848b16ae1804836850b034a148c2928051013209bc85b8269067a0d562ba82c506bd0cf62df8c8509da0bec5c14269851a09a463c815d176109a62a5857481ab1f147748baf16fe2dd45c28bad01ee1cbc0418115174619c46da80eb04d2196c09d8221200602f406a83a909fa1632188c17902e63d9217fc5570e290bae36881a91d6d0b1e28e854d0bf2)) (q (ReplayFast.packedGroup 6 0x248400d8661079e00e40918034803b1f147fb8508803718948368500800b4334002877112bd001600b80190aa618943b889b5135a38a417a85b921e606942788915040222ec2a182c904b20c3c05887250e4626846e3868f222e0c041d081b5013606a414a8409159a360c14e8319000a26ba00cc625219a20243b888df146e26c42a182c904c20bd4879801f126633bc16e866119f612d475440178236029400b80450096019c02083d30f62029c05280450096019c02083d30f3613ec32a4017808a012c033804107a6011c3d380450096019c02083d3003a006c00b80190f46017c05280a700920294022804b00ce01041e9806280930294022804b00ce01041e980610092019423885d70b9e139427d86a50f41017e05980450096019c02083d3014a042c01a80a71ade37b43cc404781e21f0c08580a5006a017c02340f1814a042c078803508fa1ed2078c4a3008f0294085806100ca00d407880468167042c052816880c713ec0a140478082019c0258045008e0f8c08a81e880bf0114025806700820f4c05280a70f62125c3d3404189f6017c031804101660294033805f00960124022806305ee12b41398100816702cc09c40f1822e11c2059c06300be02cc020c26d01e2010400440b3814a01240598455095903c608d819c814b114427d8019002e011402380a501e204640a9915082330464078c62f014b019c085804b0032005c00d8045014a00cc0f6817b00de1e743d240a58bfe0294093810a814b019c022804b0022363c116879f014a1e72033c06700c2017c078819b0273018402f8045008e018c0328a35031d03c60338f6d00be01941fe877100be019c024804500c618b41398247001210fc3bc878c80cf018402f806300ca04e40c883fd030a019c51a82b301e218b4085805f20662d0a078c05f00c603c4032813900c228d41598fae833b045c317419182d604e627d810b0272017c022804700ca0ff40c884a702d30054093c489024d04e6173805f002e006c022804700ca17bc0c883fd01e20df41e2855102720592093c10b08fa1ee2020c12700810566007827e8287012c0238cbf186e332c32a8e6082730bc4106412f8aaa2dca093c7770f0e095c3c6411b8092011c2dc82f5053502ce17680b2823316e41748e54816702cc51581e4814b02943c8406984821c8403441158cbe3582085c11502161dcc7d787650ed211e43b541158ec6045416d82c102321d8417a82f10eea013c2b182010d6a0e243ad411985ce045208bc049008e16cc1518298822b045400c801709f6054c8ca411582163db43b9410b8ed611ec3b441098aae46da083ca1d09623eca07bc89101ee0b34169896681ef27c4162899c81e7095c3ed40c9937e0f3449e40bf9bd6013a05bc0b71a1902f65c78c9e816f12bc68540b1a1d213fc8da4067808a012c2b28f9d01e1017607d822680b7154c1f191031bf1015e35587510b11014e0ef81e30af100de0ec80c880630fdc1b383fd0f1e02fc578402d84d60022014c06b00290036234807480170b7c4d14009994606e461f802d1a3605b40bb817918e22fc468080f70016338411580090cb219bc34481151ffe074c6768c2104f2335a004c1b9187e00b468d817702da31c40bc8d010012002c670800d1a2e2fc41158083200602f406788c50752415c688400d97e208ac210812b084e3bdc68486730ce21a2c32d900300ae23140de8d1109a60032005c029001600c468b40298052088400481b9187e00b468d816d18e203dc0bb8bf1006e345c09584271a120d8468888c5209900de03982a4805300b468d817717e205b4638829f0016345c01481cf09a600c41b6836906c600da018c143001210840168d1b02f206e402d40298016345c0a18009084206e461f802d1a3605b463880f702ee2fc40bc803f005206740d08cd70062072c8ec8d0900a6016e7b2847080a7020c1b683691a22340c82a830b1ca100de6848d111a060c2c198400b805a346c0b68c71037230fc07b812b1df2002421081b9187e109c684802d1a3605b46388177053e196c01b8ff702f2002c15884ac806f2fc41d483c11dea2314688400b8052072c1a14009805a346c0b68c7102ee2fc404181b9187e03dc0bc8d010016345c08b86710cb600dc68888c520aa408480180b71a12338411083a90012014c033802d1a3605b463881b9187e03dc0058d17022e19c432d817717e200dc68890551a1223140bc8d01010640846709003044200242218b371a3a3b7c66b8b351571014e1b283371a3a2ae476f8cd6801300b468d816d18e206e461f80f70016345c08b866d006e3444004817717e219c432d8083118a02dc1ef83a920aa3424342828b1fee340c68b833f06120c6a01bc02d1a3605b4638800b025e345a005c02d1a3605b40bc8d0102ee2fc414f814301e6002c076807b179e33841238052801700b468d816d02ee03cc6388179037230fc14f8d110016012c21b904b175600dc681838d012207bc6f682bf0d8a0b2c67b4037886e0a2c20a865908763082005c02d1a3605dc68888c5037230fc0b68bf11a12181c171834d0016083a016c1b9187e0a7c0168d170286016c63880f700ba2fc402280df006e296403d8d111a120da42148d03206e1b1c33a811a80bb00b468b8143037230fc14f805d084210a46848a5901da) (ReplayFast.packedGroup 6 0x9842d48499025e0f9c77887510d2203fc1f181d307ba06a403680150a8609842d48499025e0f9c7d780fe835315442f7837d0a860b0418e809b043a0c040fc804f02d315c40b240ff80161ffa062c06d002a3bc43a886990d22150c13085a9093204bc1f383e300d213a42aa86030be60314027826b02d20b840fd87490c5e18b4786821d04360b040d48dd11f5e20c413e8283057a131c2e88003174d031603680150a8609842d48499025e0f9c1f18603018a032c22a8d7303ce140c3818db5152218b46b340c5837a01b400a8ef10a8609842d48499025e0f8c3a8806909d215545cd884b0aa217ec30082c11e3a3b5c422814709d60314421851901fd06f603680151de21d4434c86910a8609842d48499025e0f9c1f181bb037a013c0f48869105a118c41f41e9801620120e9c00b100106f6036801507ce0f8c2a182610aaa180c11082e103f61d240b48f0d0c5a08741608faf105904f68c7813d1ba906ee03686b31af2024c0dccef10029024e0f2806d81261d5435d803b001601b42d38011101901b604987550d76002c03684a70509024e0368093009e06e416f81e88373024c027806d084209840de81b903fe0b0c2aa81ba837b019442040939d8e024c301822102d218b401482e10a8612c4754409380d213a403682e10586074c765828480db01b4027809302d2180c014862c8127150c130849b02123774763406d85e208fc01d85430022203443382c303fe0de47c940698a86098403687211af2024c0de81eb00d200ec008812305e23d9440641eb974207920dec0930a86098403687211af201a40f4813f107a463c41f413f8aaa084c0de813e837306e40f4c0650509064601488748127150c130806d03221c846bc804f05c2459439b81b50d2a15540fd822f1d8e17a42c38a3b076601a404981d39be6004440441918e4235e402791650b52035e0dc8850812737c4142403b8a8609842d0809300d2320c170803b009d024e2e084e90126064416080d71b3637d40b441918b82180c0c8862f02d1064627485c11bea024c27884e90b42150c13085551ba206a40c881e91baa1d443488705043207fc17c419181261704301819081af1704901409383a6180c2e0862902d213c4274809303d2035c78e888683d33c740a141d383a6180c2e0862905ca05a20e9c6030b8218a40b48d810582180c2e0862902d213c427485430aaa3c744438d6500222d4201dc54304c201b42e387211af2464c01d880f002221a424f81e48077150c130806d0e4235e48c9848f0b421c946418dc705b617bc0e9814f101200ec88b8801036a128c6fd801683a7150c13085a119060b6c534414f966a3c746ba8ab704260c4c8574019888216cc81a4017802e216c0e98850802f006442e801710b2189442b8ec5102e013c083c25b0059005e00c885d1006205c42b80170fa1006642881ab10ad005e00b80188157053c08340198b72013c10082dd0bda0b0c1358169015607a442a80190d1907a6161854304b6450c55240ab8a86096c2ac856d0ace185c30a883d10aa2c9467e84f101560ec451d41978212065c3904017802e155c3b8883c802f214487981e905e615bc03a82610a863e5c391868f227606944018409109e07fc1618479043a024404d84ab0696154402283a5002e0e8a0f4c4e909e23c7442a41e590a206ae40b81ab04c21f420d5c1b90ea2079402781ab10b6180c316853f0e0a15548da806d012213a47258f1d123a21e20f2c1b90ea21a642aa86030442079440182e70fa2205c0b482e11cda18bc0da8f0283cb205c0dc87550d76002c3e841b98c0606e45a891e8837306e402782e1102d06e62aa81bd027e06e40efc85b03a711ec42741bd8c062d420dcc5ef04260ab20d5c1b910aa1c142aa81df09d213ac4298e5f1af6205c0d580910fa206f40e9916683bf1c1438785551f161c74048832b0fa2150c0de857703a720f41ee837d163906f62aa83e322ce205a0dcc6cd0aaa180c4278b51042635d441e832b1f5906ae382855507ce459c3e841a388f2213a0cec815065a207a0cbc5eb06f20bfa0c8c2d70c5e366a0c2c185090e11e44024185a26e00520bec90f121a05ee23e804e82d30984016414587c620020a1c80905be207a09ccdc114f6124452d41278cc202f2034c55500d1037606e86970b161c5a092c03321e5046e31285fe8233068c3114117852e00b208ac065009d042e78e804e806309c41b284dd088a3a1200bc0170061041e00b81248203005c66f40f1802e08ca000c0170001030600b81968167005c57840b1802e0512053c017062d029600b8b48812b005c5b8407b802e13ca033c0170725019600b809480c7005c1904061802e030202fc0172029012e00b895a8093005c18a4047802e2412022c01706fd010600b826e8057005c0154039802e01ea017c6a71ab1006e2db81aa800b43cc8ef8005003618c42dc82f51c5217c47b28f0305760a8c0918ab90cc2187c1408003006a07ac26885051fee42641b7810680371dc44db8483135500168ef80048033150c0be4005a1e6189400c80050ee24334135889d003600bc456897d12f20b3c01c402f8c4a0b140178937126200e62788d1919ea19842578d14805f0b142dc82f50aa6189410082dd21f233fc01784f11461006e31287710bbe2ca4312801d0bbe)))) (q (q (ReplayFast.packedGroup 6 0x46c062c47b0fbd025672583270a9e38241d2836f1e7101a60958013801a004c24a806c802701b400987df00a711ec00640138fb6155430185ef0aa23ebc16080130fae014c2c085850b3a18143ee87510e9a3ab43828d850f921f2c03682df1b260aac02781f90a3201a43e7837d02d101a650f91bd07c60e6c2b5815480a700343ed8ded1f5e004c04a8a1f0fae17d42aa8759070e01a43ee91930cfe13d47768eff0ea20c6409887051d1a15dc2bc805313a6036c80286f5091901a63ed8a1f0aa201b43e580690ea21c14756912709d2451c8de804f018a1f3a04ac7d70bde115c0378eed00da1f443ee8ef10b52173c2ed874f001e1b6c70b81130b75004e7d7860301c23dd2006c865001a219c0db886b0be2004c4348551005204a442785a508b6046c43084b90da620fc00dc31906fa15b470e82450749004e0db886b0be2004c00d884e8027219400688670b361f4c036815f0e6618dc3808818801b21943e9800d035a21aa006c00d1bda1f4c40c81a30032038c73e82d8801b1f4c43281b9107e035c2ab800d0c4a20640368869034609841f186d70b3e21841938d83035e107c0098111012906e60db877110d506de43287d3035b002c40c41a385820b447d7886882bf373c23284e91c96218209ec21f10b904ae3b887e081eb11ec03640f3907202dc44640dd8402037477740f19d8a038e13580bf001100ee01d80e305e209ac00480bf090e0f0a071c03b1bda0bc41358293001100ee2fd851d1bda3a1c2f780eb0052428407880e3106e204c41a87cd007620ea078ccab01e600a46f680f1027a2d32078cded01e103ce0718028817f013c05f80f30229038e2f78e870bfe37b42fd851d0a4603d4075803313723c9c3b380e306da399c7ad40f59bda1f148c38009010b15cc2438085114d03c641a847910c903ae2d98ec3001e1322073cce319fa08945fb40c981ce032206ac2c301a900de0f9803681a317bc34140cf8aa203c2051c5910399020e236846f007102067dd90df0d0101368dd8892803301346128019056a3112026ccb301a2020c6598019188a03d463d815f019e03ac06f80e500122fd45d980811a7604ac1ac81a307520eb46988e931a5e06b433686710c9a196c02680a304aa400a0d6c0f518f6020469d8019188a04ac77b41a380322d6c622408181ea31ec659815f01be03940408bb317ea0f7404184151a5e2d547ac815d07520eb45eb8d31061240e20afcff5196503d6659816d1a7e12c400a80839682087a00cccb30246059c63d80191a76068c69f816f17ea020c0d68c7b184a03d40af908b08e6418a0d6c1a31a7e006469d8015096603462888d368033048c0d18167026a05bc0688c251a7e2d0400a800f0962006469b40d19e4231ec07a8bf501060ae469f8bb30d6203440368017092e124414641a382e632ca0c8c4cb242506161b783f5007104fe2be827280db01b405ac129002901b609f804f005221dc0ad8807002a0bc4036862d103602d4283413f90e221dc0ad8807032214fc0db881a82373ebc3308f74822b02fc41040e19bda0c9c334862e81af04bc40c40b7816e0e1c505409da26e027205bc1bb022a035c05b80e10236155c1f783190bde04fc2db8e8d001e107209fc0b7037617d408a8191023612e40d1411b823617d423c8190823741b443040e1823645dc05bc11b022a035c1c381ad07ee06ec05b85f5032211e43e940b78aae04fc33085f50322098407083cf0f8a461c05b40e18bea0644708872304c219841ba85570a820384325826b0bea064423c81850952213a0c2c45b16ba2d6438b82d703fe0612070c5571c221c843648375091e0edc195872b0c7209843e28173096e12a48c380e1034504fe0dc862f1d0e22043f083ef04c20c6409f41b98c06002c034862f0ea242d40dc41bb8bea06441c3811b0ced06e674387d6835b0e1c2fa8b4d032106ae2f780988237046c1c388a7103504de275813682ab155c3f080690ea21b3438283b723660cac27491250735050e135918703ce3fca09fc38716aa4394688411b8bea0e1c1fb8191023604f623c812f8fa6002c435411b8c4a2d5c08d866113f104564208479107d03fe248883e81af0e1c5cd40c79052254c41940c580ca079400587d30f92127c062837d0f9a11e400a40c585be084c00587d9019601942b882f10c06031400a847908f61f343ef85ef018e42343a58d7b09d2444c1cd40c7819615c41788221048a0fcc1fa80c706722fe43178f03023a0552063cbbb0c5e3d940b98b90818b032c2b88221168a2fdc70580c7048a2ee2036c065183501a62aa806900da005c2d4813c80db155403680d70c16031424782a881af0b8408a40c5818a37cc431849510dd03168f48e23028501b6005806d23d2024e16f87c880db180c60d40698aaa01a473b801101ad01a6008884f1c263bc4586400b80161d34034400b812616a4036800b231e2e848b2804f027e20fa034c09300da06e2005c00b0c6e3a742c182d10d1e2abc2a28069012616a403684e90076150c13085550ea21d3c3aa870f0e0a1b6c35d9167060a0b8402780c501fe0c1c7188499002903fe07f81e3060d03fe1ad830705421a7c35086a30cfa386c2f191f3042e07f40d640c5a3ba3c743b6400b80da005403681ab0376031407f800b101d03fe03680150a86) (q (ReplayFast.packedGroup 6 0x100402190930c4a17bc00382db04d6053c036845b0b4a0d2c3b8801f091e16e4210850308e236d42b78113031210b436e86d50e1e1cc403382311ef62da40da85f90302061405980c680cf15bc14e82890b92094403380d680af31544d991508087001c16d80432142015c6f68e2680af09ac2108057000e424c02185031b6a01e416d80cb07aa14dc8528421038e040408f8f6508e2330203cc05700f60cec03c407ba12609ac109834280f335ec2818db50bde0c4c19982751b862d8406b8cd480af2d442568cd91ade37b40dc40438a0636d4135806d084215bc2b884ad19b23c9a003c0071032010c0e9886a8087001c40c87d301ba01b4210886500ea0984021862510ce116c03c8cfa80871084003886500ea01b406e81171a9e06cc22d85ad10cd001e06e806d0842030400386250086015c79a824f00f60db48a5407b8aa217bc06286150c22003c04f8d2680af030400386250842037402b80b3008601ec445806d08b601e406080070c4a108406e80570166010c03d888b0bde01b4248845b1a9618440b086150fb6154467d80bf025644ec40582c31a561dc442380411eea3d5443d8719110501ee312806d00ea01ec4e98261011e12d464d8cf91fee1dc405c408f8aa217bc13585030ade36d429d845f21a633641e38611037e00dc100407b80f233ec130820680f3140c6da8cb68087015c06080070c4a02cc06e806d08421f3441a883704c201d422d8cfb0a06389c6da81fc800f01b4003803f88f206da003c05700da124403c85a90c121d5435d8faf05820c1403c806d000e3ebc16084030ab6015c2d480c109221824021800d08b211743aa86bb0dbe00fc12f825d0c821a8c31785c105420c0a003c0790b52030403684910c121d5435d84030ab61b7c01f8639070e18bc02b80dd084210ac195800d00163ebc02182c1163e01ec05f825f04ba12dc1a68e3d0752001c2568a731a96175c1bb407b9b12182203cc0c100ae01b424880dd0842223c3f08261014a223c31785ef00f233f467d84ad0b9e175c0708cff110213ac4448569224a03441e08193191901e62a8806d0bde09ac2818db500f203142568571041243b203cc26b111e15442f790d319b2078c03d80ef00f2023c1be85711102027c0868889046a00dc6bd84eb037e15f40538d4c814b1f8402b888f04c215441c380c10c5e01b424880dd084217bc22b811504d6140c6da845f0a7612b41e283c70782179486980371e6e06fc08780a4822b17bc67e84ad096a0ea464d8cf91fee05b40bb869d048a31b45f48f59174903066f680f1036e02ce23c806c80af0374059806d00ae11e440940b38f9607fc0fd87fd14d2013a02bc7cb1042150c2f580dd00da015c356855b104e16e47d782c105ae1ff428b900f102a0de42ab864680af475406e80570ffa2a4416b811522f1015e36f855110420374036842100ae209c03a81e90236208c40e85a508b63bec36984f5237e0cac18c8d4d102a194c70e40579bda15443e588210a8601b424880dd0bde180c2d4855500ae18bc78386990b660a8c7b28f03023a0dcc1bc818b022606d406088151c2e1c244f68457009e42e40d680b281bb01b406e849902f211e410587cb102615447d78ead05821ff402b81ff0d221a6438282f1009e208408a854320e20c040848f0c841701b40bc8479040e0374036817908f2002c41a85510c020b042d484990c121d5435d82f10712013a103c00d0f99010e3ab800b0edd00fe021803f086106de0e0883482f306dc06ec0dd05ea21aa06ec2f505e2037441387e1009e095c13581ee81bb081c17a88270fc20bc4027825700da12442f5888f04d615642a1847910760b9c40891cd03e621340bc8b2f08ea1b8478680dc82f3095c0bc8c990b66150c2ac82570546393c0da8e6d0d2e18ec347872d03520f7489e420785ea01b423c883b1f5e081c40882b31595081e036847910763ebc16087e1104e3aac6cb86b321ea223a100c04102c107f629d8fcb079d01fe03f847d037107e625a84b11a250416275810483770d7c16188fb037623241f188d283e70b0c2ab83e304c23c6c8b341e590ae079442e40b1807617bc0ac80b083df18bc00441ed8066334a0f5cd750d92467a0f4c6250075032622d80c883c703bc03d909b1ba10776317801883a7219400587d2838320ec409800b0f9905be8c1818b0302081c0154155859605520b4c3d30a5216cc151827505323a140e584df07ae0e140204047826a05bc0b889e502e60f4c29481690b66047c7818e850396137c02341698382363a073c16901cd07362b78dca838b001449a4047838a011c01c80df07ad05662e785db02b106f674680b083770f9c47041b98cca01b20c2c82d016e219204ac095030a382207fcb510ee2125c07f41ad8ae200da009c8e902be095c00941a385f632c20b4c53317c6088c5f6415f92ea26ec24a89c280273bf400940a7821e1054053409381261f2a0aac2d9003104ae103823703ba0932094cfaf0651036e105800081af21e47e8888a818b32e42588cb480d301a45178491145101a624b8493148d004e4a68491128100363ed80130fc2003403680690f9e155c1f180d70fae031418c83ef0fba11ec85687de818b1f3c036800d018a01b400987e11bda3ebc31286610fba3a3425c87d081af01b400987e1001a) (ReplayFast.packedGroup 6 0x11f46c1898911e229bc0ff8547043a1a4435b830505ba01944a34031800e17bc05a8035013207ba00fc00700ae007c03c8988803f015c024805d2032018400f829700ca00ec0288625000e17bc178809906ba091c0c7819500f603e41488003095a449c018857119cd018653380b500c1019616f8a7b0266014202ec00700b7272c23e89d680af001c02d803b08fa015a02dc04900b60a5c4e290190bde00ec028862513a2155415182f1029e442416a85b304ea062c0ca89c902be26ec20084ad045215c419582450201014601d800700a218ba02dc04900ca0984003901900b631a402e82c5003e317414b807111ea189417b8033032901c616f82f118bd0176003826100ba016a032c2610092001c02d806500ba001c07483450bde09141ee826102960a5c2b8856f0ad63ce459488db11ea23bc192849b05be287c08287d680cb0984003805b0092406401d806502960a5c038862500a30bdc028819500661802038c261000e052c3c18781052e0524162803b04ca096c13185ef0c5e23d42e082df010a02644718ae51de216a43aa86bb060601c45ed86f9200604c422c8eb880e33bc43a786db0b5212d41f188db1cba0cac830842e80cb001c02ec47d00e1016e1e188eb116202d402e404980ca001c024805b1b7a058c13b8df718d2052c17881168093019402d80070092052c6344049809201f445f406580b6001c0b180651152016c03e406580b6001c032816300fb001c6de827b1921019600388b304b605f46de816304ee0bc41b5405b80b60194038807d000e11f4458407d80b60194038800704c201e623e899480e322bc130898880cb001c0328625016a007c14b821500cf0494003406580b6001c5bd862f00c2019447a82df00ce09ec13b807b00f201c462b407b8bde173c0074079800e113c14b85c10bde19440988121029e187c0cf88ef09d2265a038c15d1711019e16f8007052e0b146564065800e0a5c5bd826114f60b7c0328d771f5e2822032c27b05e20842030c007058a052c00f80350786017413081ff152a184c157812d1c5628e43aa8e07234901760038035120204b403288dc80b7015c02d8625003e001c14b89cd139644dc03a89bb08b6194202dc057000e2dec2f7862f00b60a5c4e889cb0aaa16cc15182f1029e4424781800f0c3e27240af89bb036a13a47118de5030d016e00f8057800e02d401a83c308d618ba024c163000d010e2f780af015215440ec403f8bde017201bc027004a17bc80c90c1011243fc598807d0206070c7bb818c803f11f4003c01f000e17bc09e800700d6005c16b8faf0122215c3b880b6803f180c003806b03c9006e382834f0e0d001e2f7806d000e0b6c024801f1032100c00d8827006e208c41085551696204c2a88faf05ae034c0278f6504ea0a8c78185b3029e044c20381b5103e01c40b78571033900de00d8a170075006e01d801f00da17bc312882110462d342d2845b0aa2046c40e91bf0da6006c40a401f8092001c16d8421003e00dc01f80e30012015c6b984ad0086334a02bc06704c201e2021c0e3044201b41fd916b1c7e2f14076899301be35bc6028ad5067100fe07880378086007c024800705b601b4210805700c2034c027806700f204bc130800b102207fc02d80cb219e00fc069804f0ae217bc2a88037008209d203cc88f05be202a033c0930fc1018602b8043003e0124003806d084217bc548804f017e0b8406c87e110d6223c2a181fb0ab211e441d855100b60df4030857b07ba019c70180d102ca3cc4871903300f235ec061407982da103c325406780960362030c4210092007c0218057152202fc003804f05c2223c3f081fb00b601b443584791076036416d87230d1e0184025837d0aa217bc6bf8165078a06a2030c7230d1e01b4027888f009221ac05f87e103f611e441d842100b60df41d48551000e0b6c06c85ef009635fc0b282c103520f2412490ca80b71f842a1886b00da12b44268b2f032d015e31780438092010c003806d0842189444588670fba01d405984030a86098441b8771109204241f1855706f21c8c3908de90d9211dc1db8147065a12045658885101a42c416e804e809301b421080fe808701b422d85c1003e001c21080490a9a15442fc862f0086035c280805700ea2194059883480af345417d8d38808718bc2fc854d0bde16d46cf82c7001e010c2038ff70ee20782024c007003e0b6c2108a1700923db402b4049942e001c02482db1eda001c036845b003e17bc02d814f003e01b422d80bf193d016e3b88d9f05b601b47fb80b900b6013c05f82dd1a160514405405b8bde016c7aa80408093285c30082d7034a101c2108007003e015c036845b05b617bc3b8834700c2016c0244061803e001c02780bf05ba341c404832d1001016e2b7812a80af0b6c2f7807510160b74027856f02560694024c34b0081010e0d18c9e803f108400f8043000e18bc2818db5212609ac16d85ef0b66053c7b282751e060a8c16a8e850462047c0f382390476434c08084ad00c201242fc80b0809308ec0e3804902c9007e135913b00861894135825300da17bc3b8801f1116219c3ee880d1092150c0ff805b029e221200fc0430c4a140c6da8421212611c42dc877119b209ac2b7800705b601b42f7814f1b86007c02b823d0a9a035c271401f834a))) (q (q (ReplayFast.packedGroup 6 0x43c0888045012901262db80ac802b11f400a4029809201a423e8028817716e46f740b79d8616b40d98e2d0be2058448e82a31e0610440fb81b1215102ce0428008813b16cc03f400d813a0034169815b05a212143e6400d85a20b4c006404b8be60adc0258274813b0b4c00b40258a7e14f4012405b80da015400b892a80ab015c00bc01700a70214010404f80fe008200bc02100fa0bd402d8055002e02740298065009201b481f805109260f8c89b84a9009e351412d8f1f19f9027616e809c80ab014c02d804900da1dc40038051092e0f8c2ab806506f20284012853d0166013c05b8055017613a42bb81eb0e4102ee024877100a201b424b83e300ca0de400380a1004a02dc02a80b3021502de2d581368143392c27c84e9014102ce25d853d169d02c603e802081430a1c02a405b80b603d44024013802a004c058862116a23b5c79283fb005d004e0588621002a3b5c792800900263c941fd80a0816318840a080b11c0209dc0cd82bf22d603b406f852d0a6e0f5c2e940b1828218847fb87c5033639045a8819901be3b5c027828901cd01ae00a8859091201aa057c48900a7014c047402b805621aa043cb0b043d00ae015848914d900b6043802c80a7014c03640ad880a076a00fc01f05a60b140334007800e03ca017c007005d02a600380f6814f001c32440a5800e279a050c0070939027e00386a68137001c3354099800e1cf204bc0070c85024e003857e8123001c362408f800e282a046c0071621022600388b6810f001c4524085800e18c203fc0070c4d01f6003862c80f7001c16c4079800e252a038c007127d01ae0038a5c80d3001c5494067800e260a032c00710d1018600387de80bb001c42d405b800e203a02bc00710490156003888680a3001c4254049800e2232023c0071319010e0038a48807f001c53a403d800e225201dc007155100de0038954806b001c5304031800e28ca015c00714fd00a60038a78804f001c4e74025800e21fa011c0071666077a010c00702a9007e0038961059a2702003c01f05ce001a00fc01f000e0b5c6c58d7f1f76036c317401f8406001e035801f0f8a3fdc2f780250046008409a816700be001c0158274804300847b28024804700a4010c027003e00940118ff702e205d40b480250042092c015c01f0f8a3fdc09d805f004a2d5c00a802308260e7c0284021803e05ac0128023000e3ba482180e51e4200840468e3f083238240eb8f66800f007c0128b57144a009c57780068053007c01287c51fee011c7b24027803e0c44012c007003e00940198faf00790096012801f1fee3cb4013862f005200ac44590f3000e007c00a87c5230e00c402481f88063007c00a80230f8a461c6b480c91a1900ae01280270c5e00a4003801f002a008c3e29187000a0f8c68690f3009100a6003801500d20014249849711c626ec4bf81f305ba43cc49c40279e46009400a8023144a35bc6f6807e804b1dc40154023803e3fdc27380b90ee21ba400f80ed1c7e1f147fb89e50a2241f47388f650b660a640d089ed05e2021c0e7401f804607a4011801f0bde00dc003801f007600fc0128027004600a40188c6100aa17e401a8043007617bc24783cf08d2173c8ec8a2503a202ea018c01f21ba00c402ac03f0052008c003801f04d607543dd8297092a010e27b91c28063001c01f801f21ba00c40ea857d21a500c6003803f003e4374014804302fe470c091803080871484011403f8052007c021803f0aa20146003857308fa121c27088a70b8a03544664043803e03ec0a98097166200ec011807b00a2010c28e83f7074a104c12540518076008c03d8029000e15c413581ab0086028405e804988fa0a5a021c0290046007c27b83ce806f16cc13440358046007c2f785af06a1008e011802a8063057c47482610271008e00380b5004600cc00f85ef007600dc2fc8031006a010c0d3803e8087001c5c984b1238500d6018877120ae40b40d24031804600ec2fc801f000e02d40198037004a0f3c0188921000e470c3b883cf19b202f479483f7007614ac2b786170e8618fc14b845f17aa124c0e240318ee20fdc01d85f90bde00fc365860f0005008e003801f004645dc05a8771006209ac281909319b244dc2388055172a290c07d80cf037615d2018c007003e008c2e58faf000e45dc04280b48047430487f8e2102060694317401f803e008c00382150c02154487240238bde008c01a80b50055008e00f8023006209ac00385ef00762dec2fc862f0ade0822018c023003e001c5bd906b1ce1008e00f802303d2019c1354023803e008c015c62f0075008e13b827b007617e403d824b0356424c13585ef0b2203f47b380030bca101c26883cf1bc212b40e481ad0055007e00385ef003e002401881ef0046114c4ae827700f6010c05e864b01d209141e284ad1652475a021c01f006207bc2f7803581320052011c01f000e1b6401881ef006a1804836851d0aa2010c0568073004604a40de85c11582005201ac01f006207bc00485ef02b2001c00f86d90c02192c2a883448063007c0048031000e17bc01a86d902ae012403a85b7001d012605a80bd016a17bc30a82450c9500d60038625016a00cc09340318062001c76d89650592230a018c00700b6007c64c801f0062001c00f895d04f6114c80c809b0ae6) (ReplayFast.packedGroup 5 0x560378aa6801b01ec002400b800a01f4001807a800b00144bd801500a50016006800b0b660a8c760801700fa17c40d282f5001e3d940028f030c3e18540bf81a1042a01040c881d8802f16cc7618b0b001d002e0148015001a021400580190152006c00f801708b601d4667401b810a003404340178912008a00ac04b21be0044001807f002a045a006c00d04fa005c0b9816702e23804010800580fa001408c8f7a801b00a409d8ff70f8a017c6da82a30a220214059800d0032008404d82b71b0202ac18f88b4802f005c56f807c802f00a43e2800d01020082005c0b5009d001e014805b05ce016c001801b002e001c40b805b0006209c01380e31b023b5c1608024800f00ac02d8003025e11fc0e0800b0fc2001c01c88808057009c071805b1dae054402c802f005613a400185f3004e04bc23f81c100c6002c075804c8017002c103402f805e0b04015801700b6000c0138817104e038c76b8025828e206423f851310261cfc012402f80b6009c6c080e2804b151401240178022005c01580f5103100ae00d800300a9006e00d803c804f01f4001805a804b00e440e4023810a008c0138025006a02240ee803319a612440154027810a01ac01d80a9093207b40ee4025810a15542d08025003e019c16f8cbb1baa0bc43aa914100e1009624c8cd308fa00cc00c82c5008d008e23e8026801b0bd400682f100fa0b9c135800902fa020c12c88a8803701840058056801b0bd415380b0800f098400685450e8e167c00d85151f6d00162dc809c8007023c001808501760012001c771000a0bb4012856f1bfe08140038003028605dc0344003816a0014014802300620f8c1028dff0052033433085b90be602440c1806500d207d466c839f00062e4a011c0051bfe123c1028049019a00a423e8023012201840288099028e09841bc81091cde3692002c005000e01e40bd8036800b00a40028221012500b60498028804b027c017806c800b0014003c0af01690016002802f016900160148005002201d2002c02d010a0bbc3b88029016a0044003912705463dec274800507c600940528493008500161778f65000a05fc1f640258b72076c00880b505de1dc42868725011a008c23e814d0146072c01f4007802200a4003805100ca01741f1849306f2112c0508147004a18f46d2402d805a0ba405b402d844201140168009078611ec08b40838442041a03bc311006501a617681cc808b16e404b4029808a00a423d80a700d9011605388648073360c0d78e4b03e20c9c2a780691eba107c2ca840900820dc40228e09074a03a40458083007227a46d3807680d3360c0d78e4b03e2)) (q (ReplayFast.packedGroup 2 0x39c2001c013001a000c0088005001600cc00b8073027e002200bc00d000a00cc009815b0022002c00b8503027e11c40778b02802f003400280130022000c0058033001300240168d7307e1004e014800d0006004417380050be6002c7fb80770f8a004c8c3816700123d94016814f1ae6007451280b91a79) (ReplayFast.packedGroup 1 0x1c0028029001600342f9815b0026000400180331e4e00544dc40038b66003c7614001801a381417385f30016000c0758001035e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25884 : (runProg 6 (evenMask 217) (s25884,get4 s25884 0) p25884).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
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
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h46 h64 h78 h79 h86 h90 h91 h96 h106 h109 h112 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s25884 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4815 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u53 Z1038 53),(R Z5673 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2083,Z7028,Z2083,Z2083⟩,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u1 Z180 1),(R Z4893 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z5838 u112 112),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R u46 Z2357 46),(R Z7369 u64 64),(R u46 Z2357 46),(R u46 Z2357 46)⟩,Z3493⟩,⟨⟨(R u65 Z428 65),(R (R Z5177 u86 86) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1628 u64 64),(R Z6326 u16 16),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R Z2713 u120 120),(R Z7659 u64 64),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3775⟩,⟨⟨(R u79 Z745 79),(R Z5552 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u117 Z1907 117),(R Z6764 u16 16),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2914 57),(R (R Z4157 u86 86) u109 109)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4834 u78 78) u96 96) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1129,Z5701,Z1129,Z1129⟩,⟨Z2189,(R Z7117 u64 64),Z2189,Z2189⟩,Z3261⟩,⟨⟨Z250,(R (R Z5065 u86 86) u109 109),Z250,Z250⟩,⟨(R (R Z1418 u26 26) u27 27),Z5860,(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨Z2415,(R Z7431 u16 16),Z2415,Z2415⟩,Z3585⟩,⟨⟨(R u79 Z532 79),(R Z5245 u96 96),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1744,Z6426,Z1744,Z1744⟩,⟨(R u117 Z2739 117),(R Z7704 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3826⟩,⟨⟨(R u65 Z840 65),(R Z5587 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1973,(R Z6805 u64 64),Z1973,Z1973⟩,(R u57 Z3000 57),Z4536⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4852 u78 78) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1165,Z5746,Z1165,Z1165⟩,⟨Z2225,(R Z7247 u64 64),Z2225,Z2225⟩,Z3352⟩,⟨⟨(R u79 Z315 79),(R (R (R Z5120 u86 86) u96 96) u112 112),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1500,Z6002,Z1500,Z1500⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7473 u16 16) u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3641⟩,⟨⟨(R u68 Z589 68),Z5284,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1814,(R Z6568 u64 64),Z1814,Z1814⟩,⟨(R u53 Z2756 53),(R Z7768 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3874⟩,⟨⟨(R u91 Z948 91),(R Z5623 u96 96),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z2008,Z6871,Z2008,Z2008⟩,Z3052,Z4676⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4877 u78 78) u109 109),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1197,Z5816,Z1197,Z1197⟩,⟨(R Z2264 u42 42),(R Z7301 u16 16),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3412⟩,⟨⟨(R u68 Z366 68),(R (R Z5144 u86 86) u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1562,Z6158,Z1562,Z1562⟩,⟨Z2660,(R Z7577 u64 64),Z2660,Z2660⟩,Z3725⟩,⟨⟨(R u46 Z670 46),(R Z5512 u96 96),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u68 Z1851 68),Z6666,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2820 53),Z7820,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z3996 u78 78)⟩,⟨⟨(R u4 Z989 4),(R (R Z5639 u96 96) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2033,(R (R Z6945 u16 16) u64 64),Z2033,Z2033⟩,(R Z3100 u122 122),(R (R Z4767 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4821 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1067 117),(R (R Z5683 u109 109) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7053 u16 16),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z206 65),(R Z4897 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u91 Z1375 91),(R (R Z5843 u112 112) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u46 Z2364 46),(R Z7391 u64 64),(R u46 Z2364 46),(R u46 Z2364 46)⟩,Z3501⟩,⟨⟨(R Z462 u42 42),(R (R Z5189 u86 86) u120 120),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1659,(R (R Z6346 u16 16) u64 64),Z1659,Z1659⟩,⟨(R Z2717 u120 120),(R Z7672 u64 64),(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3784⟩,⟨⟨(R u79 Z749 79),(R (R Z5562 u109 109) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1928,(R Z6779 u16 16),Z1928,Z1928⟩,(R u57 Z2922 57),(R Z4204 u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4838 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1141,(R Z5721 u120 120),Z1141,Z1141⟩,⟨Z2207,Z7140,Z2207,Z2207⟩,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z5102 u86 86) u96 96),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1458,Z5872,Z1458,Z1458⟩,⟨(R u79 Z2446 79),(R Z7441 u16 16),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3591⟩,⟨⟨(R u4 Z554 4),(R Z5251 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1761,Z6466,Z1761,Z1761⟩,⟨(R u117 Z2743 117),(R Z7731 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3830⟩,⟨⟨Z864,(R Z5597 u96 96),Z864,Z864⟩,⟨Z1977,Z6824,Z1977,Z1977⟩,(R u57 Z3011 57),(R Z4592 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4856 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1177,(R Z5794 u109 109),Z1177,Z1177⟩,⟨Z2235,Z7275,Z2235,Z2235⟩,Z3359⟩,⟨⟨Z323,(R Z5127 u86 86),Z323,Z323⟩,⟨Z1508,Z6022,Z1508,Z1508⟩,⟨Z2581,(R (R Z7478 u16 16) u64 64),Z2581,Z2581⟩,Z3680⟩,⟨⟨Z605,(R Z5289 u109 109),Z605,Z605⟩,⟨Z1818,Z6606,Z1818,Z1818⟩,⟨(R u53 Z2762 53),(R Z7786 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3880⟩,⟨⟨Z956,(R (R Z5627 u96 96) u109 109),Z956,Z956⟩,⟨Z2013,Z6896,Z2013,Z2013⟩,(R Z3077 u64 64),(R (R Z4754 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4881 u78 78) u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5820 u109 109) u112 112),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u106 Z2271 106),(R (R Z7306 u16 16) u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3418⟩,⟨⟨(R u68 Z373 68),(R Z5164 u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1592 91),(R Z6234 u16 16),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2666,Z7633,Z2666,Z2666⟩,Z3733⟩,⟨⟨(R u79 Z733 79),(R Z5519 u96 96),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u68 Z1859 68),(R Z6686 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2844 117),Z7834,(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R (R Z4020 u78 78) u109 109)⟩,⟨⟨(R u68 Z1004 68),(R Z5644 u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2047,Z6973,Z2047,Z2047⟩,(R u57 (R u53 Z3116 53) 57),(R Z4773 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4825 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1088,(R Z5688 u112 112),Z1088,Z1088⟩,⟨(R u106 Z2166 106),(R Z7072 u16 16),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3243⟩,⟨⟨(R u65 Z213 65),(R Z4901 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u91 Z1387 91),(R (R Z5847 u112 112) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2402,(R (R Z7410 u16 16) u64 64),Z2402,Z2402⟩,Z3531⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R Z5231 u120 120),(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨(R u65 Z1698 65),Z6370,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2725 53),(R Z7677 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3792⟩,⟨⟨(R u79 Z753 79),(R Z5566 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u46 Z1942 46),(R Z6784 u16 16),(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u121 Z2937 121),(R Z4396 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4843 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1156,(R Z5729 u109 109),Z1156,Z1156⟩,⟨Z2215,(R Z7171 u64 64),Z2215,Z2215⟩,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨Z281,(R (R Z5108 u86 86) u112 112),Z281,Z281⟩,⟨Z1472,Z5966,Z1472,Z1472⟩,⟨(R u46 Z2456 46),(R Z7448 u16 16),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3613⟩,⟨⟨(R u4 Z566 4),(R Z5261 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1788,Z6482,Z1788,Z1788⟩,⟨(R u117 Z2748 117),(R Z7753 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3858⟩,⟨⟨(R u90 Z905 90),(R Z5603 u96 96),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1988,Z6842,Z1988,Z1988⟩,(R u121 Z3028 121),Z4620⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4869 u78 78) u112 112),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1181,(R (R Z5798 u112 112) u120 120),Z1181,Z1181⟩,⟨Z2239,(R Z7286 u64 64),Z2239,Z2239⟩,Z3376⟩,⟨⟨(R u4 Z335 4),(R Z5133 u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1515,Z6054,Z1515,Z1515⟩,⟨(R Z2611 u122 122),(R Z7486 u16 16),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3689⟩,⟨⟨(R u79 Z639 79),(R (R Z5294 u112 112) u120 120),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u4 Z1828 4),(R Z6626 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2787 117),Z7794,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3884⟩,⟨⟨Z970,(R (R Z5631 u96 96) u109 109),Z970,Z970⟩,⟨Z2024,Z6922,Z2024,Z2024⟩,Z3085,(R (R Z4759 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5827 u109 109),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2293 u112 112),(R Z7342 u64 64),(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3427⟩,⟨⟨Z387,(R (R (R Z5168 u86 86) u109 109) u120 120),Z387,Z387⟩,⟨(R u91 (R u79 Z1596 79) 91),(R Z6294 u16 16),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2671,Z7646,Z2671,Z2671⟩,Z3739⟩,⟨⟨(R u79 Z737 79),(R Z5525 u112 112),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u68 Z1864 68),(R Z6710 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2848 117),(R Z7852 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R Z4039 u78 78)⟩,⟨⟨(R u68 Z1012 68),(R Z5650 u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2056,(R Z6981 u64 64),Z2056,Z2056⟩,(R u121 (R u117 Z3142 117) 121),(R Z4778 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4830 u78 78) u96 96) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1098,(R Z5692 u112 112),Z1098,Z1098⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z7080 u16 16),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3247⟩,⟨⟨Z225,(R (R Z5060 u86 86) u96 96),Z225,Z225⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z5851 u112 112),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z2407,(R Z7424 u16 16),Z2407,Z2407⟩,Z3540⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z5239 u96 96) u109 109),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1712,(R Z6398 u64 64),Z1712,Z1712⟩,⟨(R u53 Z2735 53),Z7685,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3806⟩,⟨⟨(R u79 Z757 79),(R Z5570 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1966,(R Z6790 u16 16),Z1966,Z1966⟩,(R (R u121 (R Z2945 u89 89) 121) u122 122),Z4472⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4847 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1161,(R (R Z5734 u112 112) u120 120),Z1161,Z1161⟩,⟨Z2221,(R (R Z7201 u16 16) u64 64),Z2221,Z2221⟩,Z3337⟩,⟨⟨Z304,(R (R Z5115 u86 86) u96 96),Z304,Z304⟩,⟨(R Z1496 u89 89),Z5982,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2507,(R Z7458 u16 16),Z2507,Z2507⟩,Z3618⟩,⟨⟨(R u68 Z581 68),(R Z5277 u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1802,Z6502,Z1802,Z1802⟩,⟨(R u117 Z2752 117),Z7761,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3862⟩,⟨⟨Z940,(R Z5607 u96 96),Z940,Z940⟩,⟨Z2001,Z6853,Z2001,Z2001⟩,(R u121 (R u91 Z3038 91) 121),(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4873 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1186,Z5802,Z1186,Z1186⟩,⟨Z2247,(R Z7295 u16 16),Z2247,Z2247⟩,Z3385⟩,⟨⟨(R u4 Z347 4),(R Z5137 u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z6098 u64 64),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2635,(R Z7530 u64 64),Z2635,Z2635⟩,Z3716⟩,⟨⟨(R u46 Z659 46),Z5306,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u4 Z1836 4),Z6653,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2810 53),Z7805,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R (R Z3979 u78 78) u86 86)⟩,⟨⟨(R u4 Z980 4),(R (R Z5635 u96 96) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2028,(R Z6939 u16 16),Z2028,Z2028⟩,Z3096,(R (R Z4763 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4889 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u90 Z1328 90),(R (R Z5833 u109 109) u120 120),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u46 Z2350 46),Z7356,(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3445⟩,⟨⟨(R u65 Z415 65),(R (R Z5173 u86 86) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1607,(R Z6310 u16 16),Z1607,Z1607⟩,⟨Z2694,Z7654,Z2694,Z2694⟩,Z3758⟩,⟨⟨(R u79 Z741 79),(R Z5535 u112 112),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u53 Z1885 53),(R Z6730 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R Z2881 u64 64),(R (R Z4140 u86 86) u96 96)⟩,⟨⟨Z1023,Z5657,Z1023,Z1023⟩,⟨(R Z2078 u112 112),(R Z7008 u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3199,(R Z4782 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4817 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 Z1062 117),(R Z5676 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2095 57),(R Z7030 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3211⟩,⟨⟨(R u1 Z186 1),(R (R Z4894 u78 78) u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R Z5839 u112 112) u120 120),(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩,⟨(R u46 Z2358 46),Z7385,(R u46 Z2358 46),(R u46 Z2358 46)⟩,Z3495⟩,⟨⟨(R u65 Z431 65),(R Z5182 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6330 u16 16),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2714 u120 120),(R Z7666 u64 64),(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3776⟩,⟨⟨(R u79 Z746 79),Z5557,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u117 Z1909 117),Z6767,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2917 57),(R (R Z4159 u86 86) u109 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4835 u78 78) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1134,(R Z5704 u120 120),Z1134,Z1134⟩,⟨Z2194,Z7131,Z2194,Z2194⟩,Z3263⟩,⟨⟨Z251,(R (R Z5066 u86 86) u112 112),Z251,Z251⟩,⟨(R u91 (R u90 Z1424 90) 91),Z5861,(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨Z2418,(R (R Z7433 u16 16) u64 64),Z2418,Z2418⟩,Z3586⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z5246 u96 96),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u106 Z1749 106),Z6442,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2740 117),Z7720,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3827⟩,⟨⟨(R u65 Z843 65),(R (R Z5590 u96 96) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1974 u110 110),Z6819,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z3001 57),(R Z4538 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4853 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1167,(R Z5749 u120 120),Z1167,Z1167⟩,⟨Z2226,Z7251,Z2226,Z2226⟩,Z3353⟩,⟨⟨(R u79 Z316 79),(R (R (R Z5123 u86 86) u96 96) u120 120),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1502,Z6006,Z1502,Z1502⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7474 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3644⟩,⟨⟨(R u68 Z590 68),(R (R Z5285 u109 109) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1815,Z6570,Z1815,Z1815⟩,⟨(R u53 Z2757 53),(R Z7775 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3875⟩,⟨⟨Z950,(R Z5624 u96 96),Z950,Z950⟩,⟨Z2010,(R Z6873 u64 64),Z2010,Z2010⟩,Z3072,(R Z4720 u120 120)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4878 u78 78) u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1200,(R (R Z5817 u109 109) u112 112),Z1200,Z1200⟩,⟨(R Z2266 u42 42),(R Z7302 u16 16),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3413⟩,⟨⟨(R u68 Z367 68),(R (R Z5157 u86 86) u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1568,(R Z6174 u16 16),Z1568,Z1568⟩,⟨Z2661,Z7602,Z2661,Z2661⟩,Z3727⟩,⟨⟨(R u46 Z671 46),(R (R Z5514 u96 96) u112 112),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨(R u68 Z1853 68),(R Z6670 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2821 53),(R Z7822 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R (R Z4000 u78 78) u96 96)⟩,⟨⟨(R u4 Z990 4),(R Z5640 u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2038,Z6968,Z2038,Z2038⟩,(R Z3101 u122 122),(R Z4770 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4822 u78 78) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1069 117),(R Z5685 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2123 121),Z7065,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z207 65),(R (R Z4898 u78 78) u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u91 Z1376 91),(R Z5844 u112 112),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u46 Z2368 46),(R Z7396 u64 64),(R u46 Z2368 46),(R u46 Z2368 46)⟩,Z3505⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R Z5192 u86 86),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R u1 Z1663 1),(R (R Z6348 u16 16) u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2718 u120 120),Z7673,(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3786⟩,⟨⟨(R u79 Z750 79),(R Z5563 u109 109),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u46 Z1935 46),(R Z6781 u16 16),(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u57 Z2927 57),Z4220⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4840 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1146,Z5724,Z1146,Z1146⟩,⟨Z2210,(R Z7144 u64 64),Z2210,Z2210⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R Z277 u86 86),(R Z5103 u86 86),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1469,Z5954,Z1469,Z1469⟩,⟨(R u79 Z2447 79),(R (R Z7443 u16 16) u64 64),(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3594⟩,⟨⟨(R u4 Z555 4),(R Z5254 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1765,Z6470,Z1765,Z1765⟩,⟨(R u117 Z2744 117),Z7736,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3831⟩,⟨⟨(R Z885 u26 26),(R (R Z5600 u96 96) u109 109),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1982,(R Z6828 u64 64),Z1982,Z1982⟩,(R u57 Z3013 57),(R Z4593 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4857 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1178,(R Z5795 u109 109),Z1178,Z1178⟩,⟨Z2236,Z7280,Z2236,Z2236⟩,Z3372⟩,⟨⟨(R u79 Z327 79),(R Z5129 u86 86),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1509,(R Z6026 u64 64),Z1509,Z1509⟩,⟨Z2599,(R Z7480 u16 16),Z2599,Z2599⟩,Z3683⟩,⟨⟨Z609,(R Z5290 u109 109),Z609,Z609⟩,⟨(R u4 Z1822 4),Z6610,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2763 53),Z7788,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3881⟩,⟨⟨(R u91 Z958 91),(R (R (R Z5628 u96 96) u109 109) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2018,Z6907,Z2018,Z2018⟩,(R Z3078 u64 64),(R (R (R Z4755 u78 78) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4882 u78 78) u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R Z5821 u109 109) u112 112),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R u106 Z2272 106),Z7333,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3422⟩,⟨⟨(R u68 Z377 68),(R (R (R Z5165 u86 86) u109 109) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u79 Z1593 79),Z6246,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2667,Z7640,Z2667,Z2667⟩,Z3735⟩,⟨⟨(R u79 Z734 79),(R Z5520 u96 96),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u68 Z1860 68),Z6702,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2845 117),Z7835,(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R (R Z4024 u78 78) u112 112)⟩,⟨⟨(R u68 Z1006 68),(R Z5646 u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2052,Z6976,Z2052,Z2052⟩,(R u57 (R u53 Z3122 53) 57),(R Z4775 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4826 u78 78) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1090,(R (R Z5689 u112 112) u120 120),Z1090,Z1090⟩,⟨(R u106 Z2171 106),(R Z7073 u16 16),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3244⟩,⟨⟨(R u65 Z214 65),(R Z4902 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R (R Z5848 u112 112) u120 120),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2403,(R Z7417 u16 16),Z2403,Z2403⟩,Z3534⟩,⟨⟨Z493,(R Z5235 u96 96),Z493,Z493⟩,⟨(R u65 Z1700 65),Z6374,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2728 53),Z7679,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3799⟩,⟨⟨(R u79 Z754 79),(R Z5567 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1954,(R Z6785 u16 16),Z1954,Z1954⟩,(R u121 Z2939 121),(R (R Z4456 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4844 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1157,(R Z5730 u109 109),Z1157,Z1157⟩,⟨Z2216,(R Z7172 u64 64),Z2216,Z2216⟩,Z3319⟩,⟨⟨Z291,(R (R Z5111 u86 86) u120 120),Z291,Z291⟩,⟨Z1476,(R Z5970 u16 16),Z1476,Z1476⟩,⟨Z2459,(R (R Z7452 u16 16) u64 64),Z2459,Z2459⟩,Z3614⟩,⟨⟨(R u68 Z574 68),Z5263,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1792,Z6486,Z1792,Z1792⟩,⟨(R u117 Z2749 117),Z7756,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3859⟩,⟨⟨(R Z913 u86 86),(R (R Z5604 u96 96) u120 120),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1992,(R Z6847 u64 64),Z1992,Z1992⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4624 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4870 u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1182,(R Z5799 u112 112),Z1182,Z1182⟩,⟨Z2240,(R Z7291 u64 64),Z2240,Z2240⟩,Z3380⟩,⟨⟨(R u4 Z340 4),(R (R Z5134 u86 86) u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1516,Z6070,Z1516,Z1516⟩,⟨Z2613,(R (R Z7487 u16 16) u64 64),Z2613,Z2613⟩,Z3691⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5295 u112 112),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u4 Z1831 4),Z6630,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2807 53),(R Z7795 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3885⟩,⟨⟨(R u4 Z973 4),(R (R Z5632 u96 96) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2025,Z6927,Z2025,Z2025⟩,Z3086,(R (R (R Z4760 u78 78) u86 86) u109 109)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4886 u78 78) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R Z5828 u109 109) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R u46 Z2299 46),Z7343,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3428⟩,⟨⟨(R u1 Z389 1),(R (R Z5170 u86 86) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1597 91),(R Z6298 u16 16),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2675,Z7649,Z2675,Z2675⟩,Z3741⟩,⟨⟨(R u79 Z738 79),(R Z5528 u120 120),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1871,(R Z6716 u16 16),Z1871,Z1871⟩,Z2871,(R Z4044 u78 78)⟩,⟨⟨(R u68 Z1013 68),(R Z5652 u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2057,(R Z6991 u64 64),Z2057,Z2057⟩,(R u121 (R u117 Z3149 117) 121),(R Z4779 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4831 u78 78) u96 96) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1099,Z5693,Z1099,Z1099⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R Z7081 u16 16) u64 64),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3258⟩,⟨⟨Z228,(R Z5061 u86 86),Z228,Z228⟩,⟨(R u91 (R Z1393 u89 89) 91),(R Z5852 u112 112),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2409,(R Z7425 u16 16),Z2409,Z2409⟩,Z3543⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R Z5240 u96 96) u112 112),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R Z1734 u42 42),Z6402,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2736 53),(R Z7686 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3808⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z5571 u112 112),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1969,(R Z6791 u16 16),Z1969,Z1969⟩,(R u57 Z2947 57),Z4520⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4848 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1162,(R Z5735 u112 112),Z1162,Z1162⟩,⟨Z2222,Z7228,Z2222,Z2222⟩,Z3339⟩,⟨⟨(R Z306 u15 15),(R (R Z5116 u86 86) u96 96),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1497,Z5986,Z1497,Z1497⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7460 u16 16) u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3619⟩,⟨⟨(R u68 Z583 68),(R Z5278 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1803,Z6522,Z1803,Z1803⟩,⟨Z2753,(R Z7762 u64 64),Z2753,Z2753⟩,Z3866⟩,⟨⟨(R Z941 u27 27),(R (R Z5617 u96 96) u109 109),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2002,(R Z6855 u64 64),Z2002,Z2002⟩,(R u121 Z3039 121),(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4874 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1191,(R Z5813 u120 120),Z1191,Z1191⟩,⟨Z2248,(R Z7296 u16 16),Z2248,Z2248⟩,Z3386⟩,⟨⟨(R u4 Z353 4),(R (R Z5140 u86 86) u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1553,(R Z6100 u64 64),Z1553,Z1553⟩,⟨Z2639,(R Z7538 u64 64),Z2639,Z2639⟩,Z3719⟩,⟨⟨Z660,(R Z5308 u120 120),Z660,Z660⟩,⟨(R u4 Z1837 4),Z6654,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2817 53),Z7806,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z3980 u78 78) u86 86)⟩,⟨⟨(R u4 Z984 4),(R (R Z5636 u96 96) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2029,(R Z6940 u16 16),Z2029,Z2029⟩,Z3097,(R (R (R Z4764 u78 78) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4890 u78 78) u120 120),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u90 Z1331 90),(R (R Z5834 u109 109) u120 120),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u46 Z2351 46),(R Z7361 u64 64),(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3446⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5174 u86 86) u112 112) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1608,(R Z6314 u16 16),Z1608,Z1608⟩,⟨Z2701,Z7655,Z2701,Z2701⟩,Z3761⟩,⟨⟨(R u79 Z742 79),(R Z5538 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u53 Z1887 53),(R Z6733 u16 16),(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R Z2883 u64 64),(R Z4141 u86 86)⟩,⟨⟨(R u53 Z1027 53),Z5660,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z7021 u64 64),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R (R Z3205 u110 110) u122 122),(R Z4783 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4818 u78 78) u109 109),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1064 117),(R (R Z5680 u109 109) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7035 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u1 Z187 1),(R Z4895 u78 78),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u91 Z1373 91),(R Z5840 u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u46 Z2362 46),Z7386,(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3498⟩,⟨⟨(R Z436 u89 89),(R Z5186 u86 86),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6338 u16 16),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R Z2715 u120 120),Z7667,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3778⟩,⟨⟨(R u79 Z747 79),(R (R Z5559 u109 109) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u117 Z1913 117),Z6769,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2918 57),(R (R Z4175 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4836 u78 78) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1135,(R Z5717 u109 109),Z1135,Z1135⟩,⟨Z2196,(R Z7136 u64 64),Z2196,Z2196⟩,Z3291⟩,⟨⟨Z253,(R Z5071 u86 86),Z253,Z253⟩,⟨(R u91 Z1430 91),Z5866,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2444,(R Z7438 u16 16),Z2444,Z2444⟩,Z3587⟩,⟨⟨Z546,Z5247,Z546,Z546⟩,⟨Z1750,Z6457,Z1750,Z1750⟩,⟨(R u117 Z2741 117),(R Z7726 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3828⟩,⟨⟨(R u65 Z849 65),(R (R Z5591 u96 96) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1975 u110 110),Z6820,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z3002 57),(R Z4540 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4854 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1174,(R (R Z5789 u109 109) u112 112),Z1174,Z1174⟩,⟨Z2230,(R Z7256 u64 64),Z2230,Z2230⟩,Z3355⟩,⟨⟨(R u79 Z321 79),(R (R Z5125 u86 86) u96 96),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1503,Z6010,Z1503,Z1503⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7476 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3647⟩,⟨⟨(R u68 Z592 68),(R Z5286 u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1816,Z6592,Z1816,Z1816⟩,⟨(R u53 Z2758 53),Z7784,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3876⟩,⟨⟨(R u91 Z952 91),(R (R (R Z5625 u96 96) u109 109) u112 112),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z2011,(R Z6882 u64 64),Z2011,Z2011⟩,(R Z3073 u64 64),Z4727⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1202,(R (R Z5818 u109 109) u112 112),Z1202,Z1202⟩,⟨(R Z2268 u42 42),(R Z7304 u16 16),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3415⟩,⟨⟨(R u68 Z371 68),(R (R Z5158 u86 86) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1590 91),Z6186,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2663,(R Z7604 u64 64),Z2663,Z2663⟩,Z3729⟩,⟨⟨(R u46 Z672 46),(R (R Z5517 u96 96) u120 120),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨(R u68 Z1854 68),Z6678,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2822 53),Z7824,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4004 u78 78)⟩,⟨⟨(R u68 Z999 68),(R Z5642 u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2042,(R Z6970 u64 64),Z2042,Z2042⟩,(R Z3102 u122 122),(R (R Z4771 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4823 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1070 u86 86),(R Z5686 u109 109),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u121 Z2125 121),(R Z7067 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3237⟩,⟨⟨(R u65 Z208 65),(R (R Z4899 u78 78) u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u91 Z1384 91),(R Z5845 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u46 (R Z2374 u42 42) 46),(R Z7397 u64 64),(R u46 (R Z2374 u42 42) 46),(R u46 (R Z2374 u42 42) 46)⟩,Z3527⟩,⟨⟨(R (R Z466 u26 26) u42 42),(R Z5227 u109 109),(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨(R u65 Z1689 65),Z6350,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2721 53),Z7675,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3787⟩,⟨⟨(R u79 Z751 79),(R Z5564 u109 109),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1937,(R Z6782 u16 16),Z1937,Z1937⟩,(R u57 Z2928 57),(R Z4240 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4841 u78 78) u109 109),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1151,(R (R Z5725 u109 109) u112 112),Z1151,Z1151⟩,⟨Z2212,Z7160,Z2212,Z2212⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z5104 u86 86),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1470,Z5958,Z1470,Z1470⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z7444 u16 16),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3595⟩,⟨⟨(R u4 Z560 4),Z5259,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1782,Z6474,Z1782,Z1782⟩,⟨(R u117 Z2745 117),(R Z7740 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3832⟩,⟨⟨(R Z888 u26 26),(R (R Z5601 u96 96) u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1984,Z6829,Z1984,Z1984⟩,(R u121 Z3026 121),(R Z4595 u112 112)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4858 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1179,(R Z5796 u112 112),Z1179,Z1179⟩,⟨Z2237,Z7281,Z2237,Z2237⟩,Z3373⟩,⟨⟨Z330,(R (R Z5130 u86 86) u109 109),Z330,Z330⟩,⟨Z1510,Z6030,Z1510,Z1510⟩,⟨(R Z2607 u122 122),(R Z7481 u16 16),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3684⟩,⟨⟨(R Z621 u15 15),(R Z5291 u109 109),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u4 Z1825 4),Z6618,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2784 117),Z7789,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3882⟩,⟨⟨(R u91 Z961 91),(R (R Z5629 u96 96) u109 109),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2021,Z6914,Z2021,Z2021⟩,Z3083,(R (R Z4756 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4883 u78 78) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R Z1231 u86 86) u120 120),(R (R Z5822 u109 109) u112 112),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u106 Z2282 106),Z7334,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3424⟩,⟨⟨(R u68 Z378 68),(R (R Z5166 u86 86) u109 109),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1594,Z6262,Z1594,Z1594⟩,⟨Z2668,(R Z7642 u64 64),Z2668,Z2668⟩,Z3737⟩,⟨⟨(R u79 Z735 79),Z5521,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u68 Z1862 68),(R Z6706 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2846 117),Z7840,(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z4031 u78 78)⟩,⟨⟨(R u68 Z1008 68),(R (R Z5648 u96 96) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2053,Z6979,Z2053,Z2053⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z4776 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4827 u78 78) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1093,(R Z5690 u112 112),Z1093,Z1093⟩,⟨(R u106 Z2177 106),(R Z7076 u16 16),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3245⟩,⟨⟨(R u65 Z218 65),(R Z4903 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R (R Z5849 u112 112) u120 120),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2404,(R Z7418 u16 16),Z2404,Z2404⟩,Z3536⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z5236 u96 96),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u65 Z1703 65),Z6390,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2729 53),Z7680,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3801⟩,⟨⟨(R u79 Z755 79),(R (R Z5568 u112 112) u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1957,(R Z6787 u16 16),Z1957,Z1957⟩,(R u121 Z2940 121),(R Z4459 u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4845 u78 78) u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1158,(R Z5731 u109 109),Z1158,Z1158⟩,⟨Z2217,Z7178,Z2217,Z2217⟩,Z3327⟩,⟨⟨(R Z302 u15 15),(R Z5113 u86 86),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1481,Z5974,Z1481,Z1481⟩,⟨(R u46 Z2465 46),(R Z7455 u16 16),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3615⟩,⟨⟨(R u68 Z577 68),(R Z5264 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1796,(R Z6490 u64 64),Z1796,Z1796⟩,⟨(R u117 Z2750 117),Z7757,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3860⟩,⟨⟨Z917,(R Z5605 u96 96),Z917,Z917⟩,⟨Z1995,Z6850,Z1995,Z1995⟩,(R u121 Z3036 121),(R (R Z4636 u109 109) u120 120)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4871 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1183,(R Z5800 u112 112),Z1183,Z1183⟩,⟨Z2241,(R Z7292 u64 64),Z2241,Z2241⟩,Z3382⟩,⟨⟨(R u4 Z341 4),(R Z5135 u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1520,Z6078,Z1520,Z1520⟩,⟨Z2623,(R (R Z7488 u16 16) u64 64),Z2623,Z2623⟩,Z3692⟩,⟨⟨Z657,(R Z5296 u112 112),Z657,Z657⟩,⟨(R u4 Z1833 4),Z6642,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2808 53),(R Z7796 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3886⟩,⟨⟨(R u4 Z976 4),(R (R Z5633 u96 96) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2026,(R Z6933 u16 16),Z2026,Z2026⟩,Z3088,(R (R (R Z4761 u78 78) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4887 u78 78) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u90 Z1325 90),(R Z5830 u109 109),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u46 Z2304 46),(R Z7352 u64 64),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3430⟩,⟨⟨(R u1 Z392 1),(R (R Z5171 u86 86) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R Z6302 u16 16),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2677,Z7650,Z2677,Z2677⟩,Z3746⟩,⟨⟨(R u79 Z739 79),Z5531,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u53 Z1874 53),Z6721,(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2878,(R Z4048 u78 78)⟩,⟨⟨(R u68 Z1015 68),(R Z5655 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2060,(R Z7000 u64 64),Z2060,Z2060⟩,Z3158,(R (R Z4780 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4832 u78 78) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1100,Z5695,Z1100,Z1100⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7109,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3259⟩,⟨⟨Z248,(R Z5062 u86 86),Z248,Z248⟩,⟨Z1394,Z5855,Z1394,Z1394⟩,⟨Z2412,(R Z7428 u16 16),Z2412,Z2412⟩,Z3545⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z5241 u96 96),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R Z1738 u42 42),Z6418,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2737 117),(R Z7687 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3809⟩,⟨⟨Z811,Z5584,Z811,Z811⟩,⟨(R Z1971 u110 110),(R (R Z6792 u16 16) u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u57 Z2948 57),(R Z4524 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4850 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1163,(R Z5736 u112 112),Z1163,Z1163⟩,⟨Z2223,Z7232,Z2223,Z2223⟩,Z3341⟩,⟨⟨(R Z307 u15 15),(R (R Z5118 u86 86) u96 96),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R Z1498 u89 89),Z5994,(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7462 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3620⟩,⟨⟨(R u68 Z586 68),(R Z5281 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1808,Z6548,Z1808,Z1808⟩,⟨(R u53 Z2754 53),Z7766,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3868⟩,⟨⟨(R Z942 u27 27),(R (R Z5618 u96 96) u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2003,Z6860,Z2003,Z2003⟩,(R u121 (R u91 Z3040 91) 121),(R Z4668 u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4875 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1193,Z5814,Z1193,Z1193⟩,⟨Z2249,(R Z7297 u16 16),Z2249,Z2249⟩,Z3388⟩,⟨⟨(R u68 Z361 68),(R (R Z5141 u86 86) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1555,(R Z6110 u16 16),Z1555,Z1555⟩,⟨Z2649,Z7575,Z2649,Z2649⟩,Z3721⟩,⟨⟨(R u46 Z661 46),(R Z5309 u120 120),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u4 Z1838 4),Z6655,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2818 53),(R Z7807 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z3982 u78 78)⟩,⟨⟨(R u4 Z986 4),(R (R Z5637 u96 96) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2030,(R Z6941 u16 16),Z2030,Z2030⟩,Z3098,(R (R Z4765 u78 78) u86 86)⟩⟩,⟨⟨⟨Z175,(R Z4891 u78 78),Z175,Z175⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u122 122),(R Z5835 u109 109),(R (R u90 (R Z1336 u89 89) 90) u122 122),(R (R u90 (R Z1336 u89 89) 90) u122 122)⟩,⟨(R u46 Z2352 46),Z7364,(R u46 Z2352 46),(R u46 Z2352 46)⟩,Z3489⟩,⟨⟨(R u65 Z422 65),(R (R Z5175 u86 86) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1611,(R Z6318 u16 16),Z1611,Z1611⟩,⟨Z2706,Z7657,Z2706,Z2706⟩,Z3762⟩,⟨⟨(R u79 Z743 79),Z5539,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u117 Z1900 117),Z6745,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R Z2884 u64 64),(R Z4143 u86 86)⟩,⟨⟨(R u53 Z1030 53),Z5662,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R (R Z2081 u112 112) u120 120),Z7024,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R Z3206 u122 122),(R (R Z4813 u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4819 u78 78) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1065 117),(R Z5681 u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7036 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z202 65),(R Z4896 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u91 Z1374 91),(R Z5842 u112 112),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u46 Z2363 46),(R Z7387 u64 64),(R u46 Z2363 46),(R u46 Z2363 46)⟩,Z3500⟩,⟨⟨Z440,(R (R Z5188 u86 86) u120 120),Z440,Z440⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z6342 u16 16),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2716,Z7668,Z2716,Z2716⟩,Z3780⟩,⟨⟨(R u79 Z748 79),(R Z5561 u109 109),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1924,Z6776,Z1924,Z1924⟩,(R u57 Z2920 57),(R (R Z4176 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4837 u78 78) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1137,(R Z5718 u112 112),Z1137,Z1137⟩,⟨Z2198,Z7139,Z2198,Z2198⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨Z254,(R Z5072 u86 86),Z254,Z254⟩,⟨Z1447,Z5867,Z1447,Z1447⟩,⟨(R u79 Z2445 79),(R Z7439 u16 16),(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3589⟩,⟨⟨(R u4 Z548 4),(R Z5250 u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u106 Z1755 106),Z6462,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2742 117),Z7730,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3829⟩,⟨⟨(R Z859 u89 89),(R (R Z5594 u96 96) u120 120),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R Z1976 u110 110),Z6821,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 Z3010 57),Z4552⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4855 u78 78) u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1176,(R (R Z5792 u109 109) u120 120),Z1176,Z1176⟩,⟨Z2233,(R Z7264 u64 64),Z2233,Z2233⟩,Z3357⟩,⟨⟨(R u79 Z322 79),(R (R Z5126 u86 86) u96 96),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1504,Z6018,Z1504,Z1504⟩,⟨Z2576,(R Z7477 u16 16),Z2576,Z2576⟩,Z3651⟩,⟨⟨Z599,(R (R Z5288 u109 109) u120 120),Z599,Z599⟩,⟨Z1817,Z6602,Z1817,Z1817⟩,⟨(R u53 Z2760 53),Z7785,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3877⟩,⟨⟨(R u91 Z954 91),(R (R Z5626 u96 96) u109 109),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2012,(R Z6883 u64 64),Z2012,Z2012⟩,(R Z3074 u64 64),(R (R Z4751 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4880 u78 78) u109 109),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1207,(R (R (R Z5819 u109 109) u112 112) u120 120),Z1207,Z1207⟩,⟨(R u106 Z2270 106),(R Z7305 u16 16),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3417⟩,⟨⟨(R u68 Z372 68),(R (R Z5161 u86 86) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z6202,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2665,Z7621,Z2665,Z2665⟩,Z3732⟩,⟨⟨(R u79 Z732 79),(R Z5518 u96 96),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u68 Z1857 68),Z6682,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2843 117),(R Z7831 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4008 u78 78)⟩,⟨⟨(R u68 Z1002 68),(R (R Z5643 u96 96) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2044,Z6972,Z2044,Z2044⟩,(R u57 (R u53 Z3110 53) 57),(R Z4772 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4824 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1087,(R Z5687 u112 112),Z1087,Z1087⟩,⟨(R u106 Z2164 106),(R Z7070 u16 16),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3242⟩,⟨⟨(R u65 Z212 65),(R (R Z4900 u78 78) u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u91 Z1386 91),(R Z5846 u112 112),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2401,(R Z7402 u16 16),Z2401,Z2401⟩,Z3528⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R Z5228 u112 112),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨(R u65 Z1692 65),Z6354,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2724 53),Z7676,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3789⟩,⟨⟨(R u79 Z752 79),(R Z5565 u109 109),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u46 Z1939 46),(R Z6783 u16 16),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u121 Z2936 121),Z4243⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4842 u78 78) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1153,(R (R Z5728 u109 109) u120 120),Z1153,Z1153⟩,⟨Z2214,(R Z7162 u64 64),Z2214,Z2214⟩,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z5107 u86 86) u109 109),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1471,Z5962,Z1471,Z1471⟩,⟨(R u46 Z2455 46),(R Z7447 u16 16),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3596⟩,⟨⟨(R u4 Z561 4),(R Z5260 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1787,Z6481,Z1787,Z1787⟩,⟨(R u117 Z2747 117),(R Z7747 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3854⟩,⟨⟨(R u90 Z899 90),(R Z5602 u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1986,Z6839,Z1986,Z1986⟩,(R u121 Z3027 121),(R Z4596 u112 112)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4868 u78 78) u109 109),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1180,(R Z5797 u112 112),Z1180,Z1180⟩,⟨Z2238,(R Z7282 u64 64),Z2238,Z2238⟩,Z3375⟩,⟨⟨Z334,(R (R Z5131 u86 86) u112 112),Z334,Z334⟩,⟨Z1514,(R Z6042 u16 16),Z1514,Z1514⟩,⟨(R Z2608 u122 122),(R (R Z7482 u16 16) u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3686⟩,⟨⟨(R u79 Z637 79),(R Z5293 u112 112),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u4 Z1827 4),Z6622,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2785 117),(R Z7790 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3883⟩,⟨⟨Z966,(R (R Z5630 u96 96) u109 109),Z966,Z966⟩,⟨Z2023,(R Z6916 u64 64),Z2023,Z2023⟩,Z3084,(R (R Z4757 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4884 u78 78) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R Z5824 u109 109) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R u106 Z2284 106),Z7338,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3425⟩,⟨⟨(R u68 Z379 68),(R (R Z5167 u86 86) u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u79 Z1595 79),(R Z6290 u64 64),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2670,Z7643,Z2670,Z2670⟩,Z3738⟩,⟨⟨(R u79 Z736 79),(R Z5524 u109 109),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u68 Z1863 68),(R Z6708 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2847 117),(R Z7841 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R (R Z4033 u78 78) u120 120)⟩,⟨⟨(R u68 Z1010 68),(R (R Z5649 u96 96) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2055,Z6980,Z2055,Z2055⟩,(R u121 (R u117 Z3136 117) 121),(R (R Z4777 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4829 u78 78) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1097,(R Z5691 u112 112),Z1097,Z1097⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z7079 u16 16),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3246⟩,⟨⟨(R u65 Z219 65),(R Z5059 u86 86),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R Z5850 u112 112),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2406,(R Z7420 u16 16),Z2406,Z2406⟩,Z3538⟩,⟨⟨(R Z515 u15 15),(R Z5238 u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1706,Z6394,Z1706,Z1706⟩,⟨(R u53 Z2732 53),(R Z7681 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3803⟩,⟨⟨(R u79 Z756 79),(R Z5569 u112 112),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1963,(R Z6788 u16 16),Z1963,Z1963⟩,(R u121 Z2942 121),(R Z4466 u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4846 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1160,(R Z5733 u112 112),Z1160,Z1160⟩,⟨Z2220,(R Z7199 u16 16),Z2220,Z2220⟩,Z3331⟩,⟨⟨(R Z303 u15 15),(R Z5114 u86 86),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1495 u89 89),Z5978,(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z7456 u16 16),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3617⟩,⟨⟨(R u68 Z580 68),Z5265,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1799,(R Z6492 u64 64),Z1799,Z1799⟩,⟨(R u117 Z2751 117),(R Z7758 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3861⟩,⟨⟨(R Z938 u27 27),(R Z5606 u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1998,Z6851,Z1998,Z1998⟩,(R u121 Z3037 121),(R Z4639 u109 109)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4872 u78 78) u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1184,(R Z5801 u112 112),Z1184,Z1184⟩,⟨Z2242,(R Z7293 u16 16),Z2242,Z2242⟩,Z3384⟩,⟨⟨(R u4 Z346 4),(R Z5136 u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u90 Z1533 90),Z6094,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2634,(R Z7511 u64 64),Z2634,Z2634⟩,Z3696⟩,⟨⟨Z658,(R Z5297 u112 112),Z658,Z658⟩,⟨(R u4 Z1834 4),Z6646,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2809 53),Z7803,(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R (R Z3977 u78 78) u86 86)⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5634 u96 96) u112 112) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2027,(R Z6934 u16 16),Z2027,Z2027⟩,Z3095,(R (R Z4762 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4888 u78 78) u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u90 Z1326 90),(R (R Z5832 u109 109) u120 120),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2321,Z7353,Z2321,Z2321⟩,Z3441⟩,⟨⟨(R u1 Z398 1),(R (R Z5172 u86 86) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u79 Z1599 79),(R Z6306 u16 16),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2692,(R Z7651 u64 64),Z2692,Z2692⟩,Z3756⟩,⟨⟨(R u79 Z740 79),(R Z5534 u109 109),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u53 Z1879 53),Z6726,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R Z2880 u64 64),(R Z4124 u86 86)⟩,⟨⟨(R u68 Z1016 68),(R Z5656 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z2077 u112 112) u120 120),Z7006,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,(R Z3180 u64 64),(R Z4781 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4833 u78 78) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1102,Z5699,Z1102,Z1102⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z7113,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3260⟩,⟨⟨Z249,(R Z5064 u86 86),Z249,Z249⟩,⟨(R (R Z1415 u26 26) u27 27),Z5856,(R (R Z1415 u26 26) u27 27),(R (R Z1415 u26 26) u27 27)⟩,⟨Z2413,(R Z7429 u16 16),Z2413,Z2413⟩,Z3582⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R (R Z5243 u96 96) u120 120),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u106 Z1743 106),Z6422,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2738 117),Z7691,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3823⟩,⟨⟨(R u1 Z814 1),Z5586,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1972 u110 110),Z6798,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z2951 57),(R Z4528 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4851 u78 78) u109 109),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1164,(R Z5737 u112 112),Z1164,Z1164⟩,⟨Z2224,(R Z7237 u64 64),Z2224,Z2224⟩,Z3351⟩,⟨⟨Z310,(R (R (R Z5119 u86 86) u96 96) u109 109),Z310,Z310⟩,⟨(R Z1499 u89 89),Z5998,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7471 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3633⟩,⟨⟨(R u68 Z587 68),Z5283,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1813,Z6558,Z1813,Z1813⟩,⟨(R u53 Z2755 53),(R Z7767 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3873⟩,⟨⟨Z944,(R (R Z5621 u96 96) u120 120),Z944,Z944⟩,⟨Z2007,(R Z6862 u64 64),Z2007,Z2007⟩,(R u121 (R u91 Z3041 91) 121),(R Z4672 u112 112)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1196,Z5815,Z1196,Z1196⟩,⟨Z2261,(R Z7298 u16 16),Z2261,Z2261⟩,Z3390⟩,⟨⟨(R u68 Z365 68),(R Z5143 u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1557,Z6138,Z1557,Z1557⟩,⟨Z2658,Z7576,Z2658,Z2658⟩,Z3722⟩,⟨⟨(R u46 Z662 46),(R Z5510 u96 96),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨(R u68 Z1848 68),Z6662,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2819 53),Z7810,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z3984 u78 78)⟩,⟨⟨(R u4 Z987 4),(R Z5638 u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2032,(R Z6943 u16 16),Z2032,Z2032⟩,(R Z3099 u122 122),(R (R Z4766 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4892 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R u90 (R Z1337 u89 89) 90) u122 122),(R Z5837 u109 109),(R (R u90 (R Z1337 u89 89) 90) u122 122),(R (R u90 (R Z1337 u89 89) 90) u122 122)⟩,⟨(R u46 Z2356 46),Z7365,(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3491⟩,⟨⟨(R u65 Z424 65),(R (R Z5176 u86 86) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1617,(R Z6322 u16 16),Z1617,Z1617⟩,⟨Z2707,Z7658,Z2707,Z2707⟩,Z3763⟩,⟨⟨(R u79 Z744 79),(R Z5551 u109 109),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u117 Z1903 117),Z6754,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R Z2885 u64 64),(R Z4144 u86 86)⟩,⟨⟨(R u53 Z1032 53),(R Z5672 u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7026 u64 64),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,(R (R Z3207 u110 110) u122 122),(R Z4814 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25884 ok25884)
