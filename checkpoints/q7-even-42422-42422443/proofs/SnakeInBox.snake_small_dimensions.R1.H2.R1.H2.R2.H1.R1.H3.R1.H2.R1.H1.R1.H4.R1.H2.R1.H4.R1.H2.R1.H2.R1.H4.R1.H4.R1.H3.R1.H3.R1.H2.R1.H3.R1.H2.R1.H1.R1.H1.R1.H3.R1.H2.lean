import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s35643 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211569) (lf 738667307118886924) (lf 155653)) (node (lf 783718705347707014) (lf 981896877879017548) (lf 13288128544) (lf 783718705347707014)) (node (lf 13758980291) (lf 8855274920576303972398) (lf 13758980291) (lf 13758980291)) (node (lf 909421) (lf 1022399588314824718) (lf 909421) (lf 909421))) (node (node (lf 1253521) (lf 3424613) (lf 84671925010446) (lf 1253521)) (node (lf 91277957880799342247591950) (lf 1080990363332509798) (lf 828759094633889840) (lf 91277957880799342247591950)) (node (lf 1080978823225868432) (lf 1144034160575987766) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 13577312605488510992432) (lf 882787996981035030) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812127763) (lf 10604306476) (lf 6789140490831622602772) (lf 1812127763)) (node (lf 93696104730988573316399126) (lf 1026922980225876026) (lf 114362497499206) (lf 93696104730988573316399126)) (node (lf 16711885015) (lf 9371909871923351961676) (lf 16711885015) (lf 16711885015)) (node (lf 7986798679) (lf 972867686110003236) (lf 7986798679) (lf 7986798679))) (node (node (lf 120407194820755) (lf 963865986829303854) (lf 96767089967126) (lf 120407194820755)) (node (lf 12617973936) (lf 126450682740780) (lf 12617973936) (lf 12617973936)) (node (lf 1876069) (lf 9372026973210245202010) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 16845832248) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335431) (lf 3309881) (lf 7010510422517748121612) (lf 1335431)) (node (lf 11342766245) (lf 125353251864654) (lf 7674638258362913259556) (lf 11342766245)) (node (lf 59928551661581) (lf 9298122879135705120814) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958115) (lf 936826794463068174) (lf 1958115) (lf 1958115))) (node (node (lf 10403045515) (lf 3457387) (lf 8560036925811680657422) (lf 10403045515)) (node (lf 8781505959783715651750) (lf 1144050653250650117) (lf 122057602613296) (lf 8781505959783715651750)) (node (lf 14161584277) (lf 7896125300132025040954) (lf 14161584277) (lf 14161584277)) (node (lf 1085498367650955440) (lf 747682207182929946) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1220755) (lf 125354929872996) (lf 96766955749396) (lf 1220755)) (node (lf 94905178124558541550665754) (lf 119857371365454) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398278171) (lf 9372081008709192351820) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775456441) (lf 891803992328814630) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 105014032031895) (lf 102263641554998) (lf 127553416003606) (lf 105014032031895)) (node (lf 15369543875) (lf 1026932871938015276) (lf 15369543875) (lf 15369543875)) (node (lf 1892455) (lf 9372081023002843512934) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 891820485003231300) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1351813) (lf 3375437) (lf 7305793435686459179020) (lf 1351813)) (node (lf 11745452195) (lf 981902375571374166) (lf 104464611000356) (lf 11745452195)) (node (lf 1062963875027648652) (lf 1026922976333217846) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7315693645) (lf 747678908648046612) (lf 7315693645) (lf 7315693645))) (node (node (lf 9961448974183116652550) (lf 3408249) (lf 107761669537806) (lf 9961448974183116652550)) (node (lf 11879702673) (lf 126454441230380) (lf 118759604551736) (lf 11879702673)) (node (lf 52232641470487) (lf 8043744288718243676218) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007251) (lf 16845586458) (lf 2007251) (lf 2007251))) (node (node (lf 1677910037) (lf 102263507337260) (lf 108861583835156) (lf 1677910037)) (node (lf 68723570860077) (lf 1080983767940464730) (lf 68723570860077) (lf 68723570860077)) (node (lf 191323345494106) (lf 1144040757645852750) (lf 191323345494106) (lf 191323345494106)) (node (lf 2072827) (lf 855780692867924016) (lf 2072827) (lf 2072827))) (node (node (lf 19327623192) (lf 136348502523958) (lf 118757591285786) (lf 19327623192)) (node (lf 127008023060679) (lf 1080983764853276716) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 1022395190134030348) (lf 1908841) (lf 1908841)) (node (lf 3277079) (lf 15235334214) (lf 3277079) (lf 3277079)))) (node (node (node (lf 204817) (lf 3211609) (lf 6493920524759159963662) (lf 204817)) (node (lf 90673421184014633310388236) (lf 1117012563281772634) (lf 8560118003799113007142) (lf 90673421184014633310388236)) (node (lf 62127843434513) (lf 126450682937398) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584210991) (lf 15234924564) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214731789) (lf 3441023) (lf 6789095454835348815892) (lf 2214731789)) (node (lf 3825508373) (lf 1144009973467955246) (lf 114361960628286) (lf 3825508373)) (node (lf 135804116066455) (lf 9150620990736868098106) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566565) (lf 1859616) (lf 8389566565) (lf 8389566565))) (node (node (lf 972878684850667668) (lf 136347495268359) (lf 936831191234117654) (lf 972878684850667668)) (node (lf 17114325167) (lf 1135043456143425656) (lf 17114325167) (lf 17114325167)) (node (lf 1144036915530088606) (lf 9298194958719975735382) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 14093884496544902529086) (lf 16845766704) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6778363941) (lf 1026922978682372154) (lf 11811553312) (lf 6778363941)) (node (lf 7047094345) (lf 1135043453861691436) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404873) (lf 855760901658624012) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309861) (lf 16846225512) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155659) (lf 3375413) (lf 936825693675978764) (lf 155659)) (node (lf 1035923583015338118) (lf 1080976069681348684) (lf 14496235552) (lf 1035923583015338118)) (node (lf 14698504331) (lf 7896125293534955274286) (lf 14698504331) (lf 14698504331)) (node (lf 892971) (lf 738668410858405902) (lf 892971) (lf 892971))) (node (node (lf 1646745) (lf 3408231) (lf 882783596853854222) (lf 1646745)) (node (lf 105015240155307) (lf 1135033558861054054) (lf 103365904662576) (lf 105015240155307)) (node (lf 5839151123) (lf 1135032458745249846) (lf 5839151123) (lf 5839151123)) (node (lf 13577312604388730732592) (lf 1022431474689376278) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10403094675) (lf 10604306486) (lf 738671708923527188) (lf 10403094675)) (node (lf 8120639543) (lf 1135009371282964538) (lf 127556637229126) (lf 8120639543)) (node (lf 14564384921) (lf 8486529206778466173004) (lf 14564384921) (lf 14564384921)) (node (lf 16712130791) (lf 11006664740) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043618172539877081226) (lf 1026916381612605486) (lf 8560117995003019984918) (lf 8043618172539877081226)) (node (lf 13356277955) (lf 139646432886828) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 9298194966416557129828) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3547567) (lf 1044959920737026108) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3473723) (lf 7674638245168773726220) (lf 1597579)) (node (lf 11879653541) (lf 131950321729614) (lf 6936804524210208047140) (lf 11879653541)) (node (lf 100344827939109294114947084) (lf 8486529190285791756334) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1859787) (lf 78071970103310) (lf 1859787) (lf 1859787))) (node (node (lf 13624369291) (lf 3375473) (lf 8560081961807954444302) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 1144052852273938437) (lf 7674701319752812838968) (lf 8781505959233624260750)) (node (lf 16443285653) (lf 8855355991966666555450) (lf 16443285653) (lf 16443285653)) (node (lf 958547) (lf 1022418280818081818) (lf 958547) (lf 958547))) (node (node (lf 10256632912558071889926) (lf 131951999639664) (lf 8560117993903508357140) (lf 10256632912558071889926)) (node (lf 105016045559963) (lf 136350046027854) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825608357357961290) (lf 1135024762163740750) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905641107641) (lf 936839988602601510) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 122608365592731) (lf 9060335670) (lf 90170288537626) (lf 122608365592731)) (node (lf 15369609413) (lf 119852807864364) (lf 15369609413) (lf 15369609413)) (node (lf 108203214782563297027211302) (lf 9372081032898448162936) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244303) (lf 999906876060319812) (lf 3244303) (lf 3244303)))) (node (node (node (lf 188423) (lf 3440975) (lf 107761535320076) (lf 188423)) (node (lf 12550758539) (lf 1117010364258517078) (lf 8560181053094384680996) (lf 12550758539)) (node (lf 52232238784527) (lf 1144016568389681206) (lf 52232238784527) (lf 52232238784527)) (node (lf 7315497005) (lf 1022418280415428628) (lf 7315497005) (lf 7315497005))) (node (node (lf 96217938927759) (lf 3187075) (lf 114358739402766) (lf 96217938927759)) (node (lf 1080961229026295952) (lf 139648580960300) (lf 104466221613116) (lf 1080961229026295952)) (node (lf 103367511432038939215151126) (lf 9298122885732774887482) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023635) (lf 101161713991712) (lf 2023635) (lf 2023635))) (node (node (lf 2214797333) (lf 117656670355500) (lf 122055723565076) (lf 2214797333)) (node (lf 16980091067) (lf 1035953269224816740) (lf 16980091067) (lf 16980091067)) (node (lf 69825364451407) (lf 1135043453861691470) (lf 69825364451407) (lf 69825364451407)) (node (lf 2072701) (lf 1130512369932877872) (lf 2072701) (lf 2072701))) (node (node (lf 1335331) (lf 138547525812278) (lf 828752495148040224) (lf 1335331)) (node (lf 8486466154191170060422) (lf 1035953265466703916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755017) (lf 693631315072991244) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244315) (lf 15235416144) (lf 3244315) (lf 3244315)))) (node (node (node (lf 598041) (lf 3391835) (lf 666610816350584846) (lf 598041)) (node (lf 26941189349415) (lf 1144034161046044762) (lf 7674701309857208188966) (lf 26941189349415)) (node (lf 12396576851988690042896) (lf 139646433083446) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523735119) (lf 82470016122902) (lf 8523735119) (lf 8523735119))) (node (node (lf 5436088337) (lf 10604306437) (lf 738671705165398036) (lf 5436088337)) (node (lf 11363716799950966112292) (lf 117658348077110) (lf 7674737355146901635140) (lf 11363716799950966112292)) (node (lf 9076770979996205891734) (lf 9298239979323086733370) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2040053) (lf 747687706351681572) (lf 2040053) (lf 2040053))) (node (node (lf 1270046982567772170) (lf 138547525812268) (lf 10066591766) (lf 1270046982567772170)) (node (lf 140200551866527) (lf 837765192095219756) (lf 140200551866527) (lf 140200551866527)) (node (lf 1818840) (lf 9372026971011221946454) (lf 1818840) (lf 1818840)) (node (lf 140204310257855) (lf 882806688678707256) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1026913085091496068) (lf 1080966174210916410) (lf 972878680487821344) (lf 1026913085091496068)) (node (lf 14564270279) (lf 95662746550318) (lf 14564270279) (lf 14564270279)) (node (lf 132506789388489) (lf 1022425976460066828) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260711) (lf 78074720927756) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548883) (lf 3522869) (lf 9395503116) (lf 548883)) (node (lf 3825541159) (lf 1135019265344110668) (lf 15570108448) (lf 3825541159)) (node (lf 51132458688581) (lf 1035923578652573742) (lf 51132458688581) (lf 51132458688581)) (node (lf 811083) (lf 792711606386950158) (lf 811083) (lf 811083))) (node (node (lf 1006739467) (lf 3178857) (lf 6125057700878335901710) (lf 1006739467)) (node (lf 105015240155279) (lf 1135039056419192944) (lf 107763951239216) (lf 105015240155279)) (node (lf 1794259) (lf 1144040757645852726) (lf 1794259) (lf 1794259)) (node (lf 132507057856721) (lf 1044917583902171158) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013723795) (lf 112160790339660) (lf 7010510426915794632724) (lf 12013723795)) (node (lf 11511308765289750265880) (lf 981896879556739148) (lf 14496268376) (lf 11511308765289750265880)) (node (lf 2040025) (lf 9371972922318135263308) (lf 2040025) (lf 2040025)) (node (lf 16577781975) (lf 792724800526483494) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684796045) (lf 1080959577141149742) (lf 104463671476246) (lf 12684796045)) (node (lf 8338874188302428700867) (lf 981886979388424236) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134705812644005) (lf 9372026978707803340900) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227913) (lf 16845865020) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7231952416195958210572) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 136348502523982) (lf 828752497564123172) (lf 15637815465)) (node (lf 112713566560397) (lf 9298239972726016966702) (lf 112713566560397) (lf 112713566560397)) (node (lf 1663147) (lf 15234875406) (lf 1663147) (lf 1663147))) (node (node (lf 9887797105876965343236) (lf 3482023) (lf 8560117990604973473806) (lf 9887797105876965343236)) (node (lf 62125695688749) (lf 95668115193900) (lf 107764488110136) (lf 62125695688749)) (node (lf 1098997070428668052) (lf 963872580610670650) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 974931) (lf 1022425977399590938) (lf 974931) (lf 974931))) (node (node (lf 118208171548823) (lf 138549069316103) (lf 104463537258516) (lf 118208171548823)) (node (lf 9224227824150620029098) (lf 1026938373388664918) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245001371) (lf 1135026961187029070) (lf 122610245001371) (lf 122610245001371)) (node (lf 1121531563521802424) (lf 1130525563401519142) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 122608365592719) (lf 119855827861558) (lf 7674674281662374150170) (lf 122608365592719)) (node (lf 47834058006599) (lf 138546787237932) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608413863) (lf 16845135904) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195157) (lf 15235317828) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1237127) (lf 3211601) (lf 8560226075896518934540) (lf 1237127)) (node (lf 33538124898341) (lf 1144031961552699397) (lf 122056797306916) (lf 33538124898341)) (node (lf 100949364644900102929465414) (lf 1026932871938015286) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484325) (lf 1022425976996937748) (lf 16980484325) (lf 16980484325))) (node (node (lf 783705509597364358) (lf 3416479) (lf 127552879132686) (lf 783705509597364358)) (node (lf 3959873587) (lf 95668115456046) (lf 114361826410556) (lf 3959873587)) (node (lf 119311441649815) (lf 8855419042361449857082) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 108858295500832) (lf 1859795) (lf 1859795))) (node (node (lf 5972959257) (lf 125353251864620) (lf 6789095455934860443670) (lf 5972959257)) (node (lf 69823216705591) (lf 1144039660281905252) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967070879) (lf 8855419057754612645974) (lf 14967070879) (lf 14967070879)) (node (lf 114852565098911132447113276) (lf 972874283179769904) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11476967587) (lf 139647037456438) (lf 90166127788064) (lf 11476967587)) (node (lf 4899528773) (lf 1144039658134208556) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642313) (lf 1022407284762116108) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244321) (lf 14496325720) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1187975) (lf 3539291) (lf 6051207674188580175886) (lf 1187975)) (node (lf 34637904994319) (lf 1080989263820882020) (lf 114360350015526) (lf 34637904994319)) (node (lf 12396716465226405969936) (lf 1080981565829988406) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17114734831) (lf 1022408384944848918) (lf 17114734831) (lf 17114734831))) (node (node (lf 14026940559) (lf 9060139013) (lf 891794094777696276) (lf 14026940559)) (node (lf 34638441930791) (lf 131951999451190) (lf 8560226106682844512324) (lf 34638441930791)) (node (lf 66526426882073) (lf 9372080998813587701818) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023543) (lf 1022418281489170468) (lf 2023543) (lf 2023543))) (node (node (lf 12550660251) (lf 95666571755566) (lf 7674584207470803320854) (lf 12550660251)) (node (lf 12819341489) (lf 1135002771930857516) (lf 12819341489) (lf 12819341489)) (node (lf 827491) (lf 8486529214475047567450) (lf 827491) (lf 827491)) (node (lf 1148555360443547838) (lf 1022431476971077688) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 30239724216359) (lf 1135009369605242938) (lf 12616957984) (lf 30239724216359)) (node (lf 15638012101) (lf 1135002771930923054) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803273) (lf 1022439170599796748) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457325) (lf 81373255860236) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3473719) (lf 7674584201973245181964) (lf 1335429)) (node (lf 7046766629) (lf 117656670355534) (lf 7305658340891777351716) (lf 7046766629)) (node (lf 44535388872717) (lf 1144009971320078382) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941731) (lf 882783598934523918) (lf 1941731) (lf 1941731))) (node (node (lf 9597722763) (lf 3309929) (lf 7674584203072756809742) (lf 9597722763)) (node (lf 105015105872015) (lf 1135043453861691397) (lf 114361021104176) (lf 105015105872015)) (node (lf 14698569923) (lf 1135043453861691446) (lf 14698569923) (lf 14698569923)) (node (lf 1085498367919587536) (lf 16845553686) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7748434236364146507923) (lf 117658348077063) (lf 6789194534027151147028) (lf 7748434236364146507923)) (node (lf 1531963) (lf 1117004868378099788) (lf 15570108508) (lf 1531963)) (node (lf 16711885001) (lf 9371981929517390020684) (lf 16711885001) (lf 16711885001)) (node (lf 66527500640313) (lf 1022420480646676518) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12617728140) (lf 1135002772669693998) (lf 114359276273686) (lf 12617728140)) (node (lf 97926681079912863791333380) (lf 1116994970222805036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041039229092) (lf 9150666050922397696102) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178765) (lf 1044939574134726718) (lf 3178765) (lf 3178765)))) (node (node (node (lf 303109) (lf 3342661) (lf 101164465455116) (lf 303109)) (node (lf 3959791659) (lf 139646903238734) (lf 846766896073637924) (lf 3959791659)) (node (lf 1062963875027697860) (lf 9372080992216517935150) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8389533805) (lf 1022401787740766228) (lf 8389533805) (lf 8389533805))) (node (node (lf 918813498284261508) (lf 3473779) (lf 7674701296663068655630) (lf 918813498284261508)) (node (lf 91882494582086001678942224) (lf 10603839532) (lf 936849883737489464) (lf 91882494582086001678942224)) (node (lf 48934106587207) (lf 1080966172667134010) (lf 48934106587207) (lf 48934106587207)) (node (lf 111830139851395718072385586) (lf 1044919782925426714) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 963853893275631750) (lf 139648581034110) (lf 107762072190996) (lf 963853893275631750)) (node (lf 9224227823600260169882) (lf 1135024764445753430) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126020317460381850) (lf 1144039658134208590) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1024123) (lf 16845684774) (lf 1024123) (lf 1024123))) (node (node (lf 999903581552459918) (lf 126452763508790) (lf 104463939911706) (lf 999903581552459918)) (node (lf 56630687948871) (lf 1117010363385823276) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394278) (lf 138001460781118) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326229) (lf 1022435875957178438) (lf 3326229) (lf 3326229)))) (node (node (node (lf 204807) (lf 3408215) (lf 122055186694156) (lf 204807)) (node (lf 33538393350157) (lf 1026940570734198874) (lf 8560081975002093977638) (lf 33538393350157)) (node (lf 1712209) (lf 1144026463994478646) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1022439171136667668) (lf 1957999) (lf 1957999))) (node (node (lf 1140973581) (lf 3539325) (lf 7305586274501646270484) (lf 1140973581)) (node (lf 3825623077) (lf 1035923582410866734) (lf 127555966140476) (lf 3825623077)) (node (lf 118211661586583) (lf 8855464078357723643962) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 122052435230752) (lf 2007157) (lf 2007157))) (node (node (lf 14563877015) (lf 126452897726508) (lf 693636812161368086) (lf 14563877015)) (node (lf 12819325103) (lf 1144040759793533030) (lf 12819325103) (lf 12819325103)) (node (lf 140202699612375) (lf 9150611998930776129622) (lf 140202699612375) (lf 140202699612375)) (node (lf 139105000063164) (lf 1044959919931719728) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 8338730055520019054755) (lf 963872583764852794) (lf 828759092217905184) (lf 8338730055520019054755)) (node (lf 5436416069) (lf 1144040757645852716) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404901) (lf 1022413881831981068) (lf 132506789404901) (lf 132506789404901)) (node (lf 3457315) (lf 2056284) (lf 3457315) (lf 3457315)))) (node (node (node (lf 1187973) (lf 3318163) (lf 7674521152677973508110) (lf 1187973)) (node (lf 34637770743823) (lf 1135032459349426276) (lf 127554489745446) (lf 34637770743823)) (node (lf 14027432081) (lf 1035947767908483126) (lf 14027432081) (lf 14027432081)) (node (lf 17114718383) (lf 1130500273559961622) (lf 17114718383) (lf 17114718383))) (node (node (lf 936845489248256140) (lf 138547525812229) (lf 1044916484389994516) (lf 936845489248256140)) (node (lf 65424633159703) (lf 918836589168787514) (lf 122058944790596) (lf 65424633159703)) (node (lf 12691900403601495359512) (lf 1144026463994495052) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121147447) (lf 891802892817186852) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627467) (lf 918829990555516974) (lf 7305658333195195957270) (lf 12550627467)) (node (lf 104466222612656) (lf 5234933804) (lf 104466222612656) (lf 104466222612656)) (node (lf 1876195) (lf 8855473103149164445786) (lf 1876195) (lf 1876195)) (node (lf 3195139) (lf 1044936275599843384) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120682653817520134) (lf 1144016568994218042) (lf 936856480001851424) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 7896044228741662457902) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 15234859020) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440943) (lf 6789077436038792790028) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 90119) (lf 3244337) (lf 792710503452639244) (lf 90119)) (node (lf 8486285992611741450374) (lf 1026932874152804428) (lf 114355383959584) (lf 8486285992611741450374)) (node (lf 14698520779) (lf 9150422825756193669166) (lf 14698520779) (lf 14698520779)) (node (lf 893027) (lf 1130485979371716622) (lf 893027) (lf 893027))) (node (node (lf 1384593) (lf 3457381) (lf 738668406630514702) (lf 1384593)) (node (lf 91277957943850287122169870) (lf 1117019160351539302) (lf 8560118009296671146032) (lf 91277957943850287122169870)) (node (lf 1728595) (lf 1035953265466703926) (lf 1728595) (lf 1728595)) (node (lf 111225344864161882050265136) (lf 891795196235792406) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3422740499) (lf 95668115906606) (lf 7231862348601457147924) (lf 3422740499)) (node (lf 1515577) (lf 1035930179480633402) (lf 118760544075846) (lf 1515577)) (node (lf 14564384921) (lf 8855419052257054507084) (lf 14564384921) (lf 14564384921)) (node (lf 7986798647) (lf 1022435873675477028) (lf 7986798647) (lf 7986798647))) (node (node (lf 102815008776331) (lf 981880385204600878) (lf 6936804516513626652694) (lf 102815008776331)) (node (lf 1597507) (lf 131948911968300) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 9298276025712291807322) (lf 57731139018789) (lf 57731139018789)) (node (lf 3416479) (lf 855787289937690684) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597575) (lf 3359035) (lf 7674593209172499939340) (lf 1597575)) (node (lf 11879653543) (lf 125353386082382) (lf 792723700545093668) (lf 11879653543)) (node (lf 59929625468941) (lf 9371909855430677545006) (lf 59929625468941) (lf 59929625468941)) (node (lf 2056431) (lf 1022431474152505358) (lf 2056431) (lf 2056431))) (node (node (lf 11476787339) (lf 3506539) (lf 91268994875406) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 1144050653720461432) (lf 127555160834096) (lf 8781442908838841073806)) (node (lf 16443449541) (lf 8043699252721969889338) (lf 16443449541) (lf 16443449541)) (node (lf 1085497268139327664) (lf 792718203456716826) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1253525) (lf 126454441484390) (lf 7305739396888977145876) (lf 1253525)) (node (lf 94905178124558541550600218) (lf 125354929586254) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398212635) (lf 1026938369496236110) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775325369) (lf 1022425978204897318) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 122606218076311) (lf 112159112134710) (lf 828746997589868570) (lf 122606218076311)) (node (lf 13758963909) (lf 1080976068271767596) (lf 13758963909) (lf 13758963909)) (node (lf 57731273252903) (lf 9298276037806919712880) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326221) (lf 1022431477776384068) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1613957) (lf 3440973) (lf 7674728317161321299980) (lf 1613957)) (node (lf 12550791339) (lf 1026938371710943318) (lf 7674728330355460833316) (lf 12550791339)) (node (lf 44535523139599) (lf 1080966172666970166) (lf 44535523139599) (lf 44535523139599)) (node (lf 7315693613) (lf 1022408384810631188) (lf 7315693613) (lf 7315693613))) (node (node (lf 9961593089371192508422) (lf 3424633) (lf 891790797719519246) (lf 9961593089371192508422)) (node (lf 16174686383) (lf 131951999451180) (lf 12348784696) (lf 16174686383)) (node (lf 47834326425623) (lf 8486466146488078221370) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007219) (lf 90166597550112) (lf 2007219) (lf 2007219))) (node (node (lf 2214797335) (lf 112159112134700) (lf 936830092528189460) (lf 2214797335)) (node (lf 8389107757) (lf 1117012564959494234) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 1117024657037197390) (lf 1826911) (lf 1826911)) (node (lf 2089211) (lf 882802290632196144) (lf 2089211) (lf 2089211))) (node (node (lf 19327623184) (lf 138546787041285) (lf 127553684439066) (lf 19327623184)) (node (lf 127008023044291) (lf 1117012562409111596) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243941) (lf 1022398488668962828) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293463) (lf 16845946950) (lf 3293463) (lf 3293463)))) (node (node (node (lf 335889) (lf 3227993) (lf 6789068429939049660430) (lf 335889)) (node (lf 90673421238059478307651596) (lf 1117012563415990362) (lf 101166210285606) (lf 90673421238059478307651596)) (node (lf 62127843418185) (lf 131948912164918) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523735143) (lf 16845537300) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473613) (lf 3473791) (lf 7305604288900155785236) (lf 3288473613)) (node (lf 7852204069) (lf 102265185058870) (lf 118760007204926) (lf 7852204069)) (node (lf 9076798002144061571270) (lf 9298194943326812946490) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1024117) (lf 2056224) (lf 1024117) (lf 1024117))) (node (node (lf 1269787) (lf 136348502523948) (lf 972859988789952534) (lf 1269787)) (node (lf 17114325151) (lf 1144050655398183032) (lf 17114325151) (lf 17114325151)) (node (lf 14967054545) (lf 9371981935014948159574) (lf 14967054545) (lf 14967054545)) (node (lf 14093884496544902398014) (lf 846777891659677752) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88255274378863047984037892) (lf 1035930177802911802) (lf 882806686598234144) (lf 88255274378863047984037892)) (node (lf 7047159881) (lf 1144050653250650156) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404841) (lf 1022421578413490188) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162407) (lf 639588115048153100) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286731) (lf 3391797) (lf 76971988221964) (lf 286731)) (node (lf 1384489) (lf 1117004866700378188) (lf 127550328897568) (lf 1384489)) (node (lf 981896882577490058) (lf 9298077843139431333934) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 909411) (lf 1022407284896333838) (lf 909411) (lf 909411))) (node (node (lf 1646761) (lf 3424615) (lf 936826793187606542) (lf 1646761)) (node (lf 97318524510351) (lf 1135033558995271782) (lf 104465416306736) (lf 97318524510351)) (node (lf 6107586627) (lf 1144039658134208566) (lf 6107586627) (lf 6107586627)) (node (lf 132507192074449) (lf 972859989528608790) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013707411) (lf 102265185673274) (lf 8560027921910960783380) (lf 12013707411)) (node (lf 66524279136297) (lf 1144016570537721914) (lf 13959397456) (lf 66524279136297)) (node (lf 136903762043081) (lf 8855464088253328293964) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712130775) (lf 15235055652) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094669) (lf 1035923580733145134) (lf 101165136543766) (lf 10403094669)) (node (lf 13624713411) (lf 918836583665713196) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 9371981942711529554020) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3383707) (lf 12617277500) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3522875) (lf 792710506405560332) (lf 1335443)) (node (lf 12416524453) (lf 131948912164871) (lf 7231952429390097743908) (lf 12416524453)) (node (lf 100344827939107644646129676) (lf 9371972905825460846638) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859755) (lf 1130525561790906382) (lf 1859755) (lf 1859755))) (node (node (lf 7453250302387237781643) (lf 3408241) (lf 96766553096206) (lf 7453250302387237781643)) (node (lf 1450033) (lf 1144052852743716988) (lf 104465953177656) (lf 1450033)) (node (lf 134154915823812) (lf 9150503897146556252218) (lf 134154915823812) (lf 134154915823812)) (node (lf 958515) (lf 1022420479841370138) (lf 958515) (lf 958515))) (node (node (lf 10256777027746147745798) (lf 136350046150776) (lf 101165002326036) (lf 10256777027746147745798)) (node (lf 103916399583387) (lf 138549069316174) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357895706) (lf 1144031961552699470) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136904835801273) (lf 1022431475763118118) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 105014031999119) (lf 117656670355510) (lf 747682206713167898) (lf 105014031999119)) (node (lf 8412634141899923931268) (lf 125351037091884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777095) (lf 137998105337868) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293455) (lf 1044942872669610052) (lf 3293455) (lf 3293455)))) (node (node (node (lf 319495) (lf 3457359) (lf 891789698207891468) (lf 319495)) (node (lf 837765199679471754) (lf 1117010364392734806) (lf 108862657576996) (lf 837765199679471754)) (node (lf 52232104534087) (lf 112155421147190) (lf 52232104534087) (lf 52232104534087)) (node (lf 16175177957) (lf 1022420479438716948) (lf 16175177957) (lf 16175177957))) (node (node (lf 96217938911371) (lf 3219847) (lf 118756785979406) (lf 96217938911371)) (node (lf 1466419) (lf 95668115259438) (lf 882808887232200764) (lf 1466419)) (node (lf 119311441748119) (lf 9371909862027747311674) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023603) (lf 124807186710560) (lf 2023603) (lf 2023603))) (node (node (lf 3825410069) (lf 117656804573228) (lf 127553281785876) (lf 3825410069)) (node (lf 2072765) (lf 1080989265498603620) (lf 2072765) (lf 2072765)) (node (lf 69825364418639) (lf 1144050653250650190) (lf 69825364418639) (lf 69825364418639)) (node (lf 14020088513050675347548) (lf 936845486160740400) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2617548835) (lf 139646432886789) (lf 882795691481792544) (lf 2617548835)) (node (lf 1035945575462789254) (lf 1080989262411497516) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66528037642341) (lf 1022401787203895308) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277083) (lf 16846028880) (lf 3277083) (lf 3277083)))) (node (node (node (lf 598057) (lf 3440987) (lf 8559955861018387841038) (lf 598057)) (node (lf 26941189349391) (lf 1144034161180262490) (lf 104464745218086) (lf 26941189349391)) (node (lf 101553901283135817486237712) (lf 981902372551442486) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523735087) (lf 738672808904917014) (lf 8523735087) (lf 8523735087))) (node (node (lf 5436219409) (lf 9060057093) (lf 792714901499150356) (lf 5436219409)) (node (lf 11363716799950966112276) (lf 119857371365430) (lf 891820484533469252) (lf 11363716799950966112276)) (node (lf 9076798002144061472918) (lf 9372026955618059157562) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549861) (lf 792723701014855716) (lf 16980549861) (lf 16980549861))) (node (node (lf 1270064574753816586) (lf 139646903238700) (lf 6125057705276382412822) (lf 1270064574753816586)) (node (lf 140200551768223) (lf 1026916379263352876) (lf 140200551768223) (lf 140200551768223)) (node (lf 1818832) (lf 9298276023513268551766) (lf 1818832) (lf 1818832)) (node (lf 140203773386943) (lf 891813887933464632) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125355399856260) (lf 1116994971095728186) (lf 101161244229664) (lf 125355399856260)) (node (lf 15638012103) (lf 981880382318624814) (lf 15638012103) (lf 15638012103)) (node (lf 132506789388457) (lf 1022431474018287628) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309863) (lf 666609712812425228) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 6125057699778824273932) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 1144026464464650316) (lf 6789149506826970382372) (lf 7046766631)) (node (lf 42336231399437) (lf 1080959575597367342) (lf 42336231399437) (lf 42336231399437)) (node (lf 811051) (lf 1022413881966198798) (lf 811051) (lf 811051))) (node (node (lf 1812045835) (lf 3211625) (lf 6493992582353198022670) (lf 1812045835)) (node (lf 131403519221903) (lf 1135039056553410672) (lf 8560181059691454447664) (lf 131403519221903)) (node (lf 1728707) (lf 1117024657037197366) (lf 1728707) (lf 1728707)) (node (lf 132507057856689) (lf 1044959918186889238) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161207443) (lf 10604290126) (lf 7674593213570546450452) (lf 14161207443)) (node (lf 16711622825) (lf 1026932875830526028) (lf 122060286967896) (lf 16711622825)) (node (lf 1777817) (lf 8855473095452583051340) (lf 1777817) (lf 1777817)) (node (lf 1144050661371723990) (lf 1022413883576811558) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 103364428988556) (lf 1116988374025961518) (lf 107762206408726) (lf 103364428988556)) (node (lf 1613893) (lf 1026922976333217836) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 9298276031209849946212) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260681) (lf 1022425979815510078) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1089541) (lf 3178821) (lf 7674674273965792755724) (lf 1089541)) (node (lf 15637881001) (lf 138547391594574) (lf 101166076067876) (lf 15637881001)) (node (lf 130306155323589) (lf 9372026949020989390894) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023323630321834) (lf 16845488142) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9887797121270329483268) (lf 3359091) (lf 101164599672846) (lf 9887797121270329483268)) (node (lf 62125695688745) (lf 10603642924) (lf 7674737348549831868472) (lf 62125695688745)) (node (lf 134154513055892) (lf 981886979388588090) (lf 134154513055892) (lf 134154513055892)) (node (lf 974899) (lf 1022431474957811738) (lf 974899) (lf 974899))) (node (node (lf 118208171532435) (lf 138549069406332) (lf 7305793440084505690132) (lf 118208171532435)) (node (lf 9224227824150620029082) (lf 1035945572643422294) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126021967331868874) (lf 1144034160575987790) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9187586568371679461560) (lf 1044926379995193382) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 855771350710796430) (lf 125353251864630) (lf 828747000005984282) (lf 855771350710796430)) (node (lf 56630151028807) (lf 139646433083436) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143297191) (lf 137999715950628) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227925) (lf 16845930564) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1368199) (lf 3244369) (lf 114358605185036) (lf 1368199)) (node (lf 33538124898317) (lf 1144031962022789206) (lf 127554355527716) (lf 33538124898317)) (node (lf 100949364581849158054887438) (lf 1080976068271767606) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15906676941) (lf 936830092997951508) (lf 15906676941) (lf 15906676941))) (node (node (lf 783713206245908614) (lf 3441021) (lf 675621310113693716) (lf 783713206245908614)) (node (lf 12550824099) (lf 963865988372807726) (lf 118759872987196) (lf 12550824099)) (node (lf 135804250415255) (lf 9150566947541339553850) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859763) (lf 124808529051680) (lf 1859763) (lf 1859763))) (node (node (lf 5973155865) (lf 125353386082348) (lf 7231817313704694988822) (lf 5973155865)) (node (lf 69823216705583) (lf 1080990365010231398) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114587351) (lf 9150566962934502342742) (lf 17114587351) (lf 17114587351)) (node (lf 139105000128748) (lf 1022435874480783408) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 12013838499) (lf 918836587625283642) (lf 11006148640) (lf 12013838499)) (node (lf 5436416071) (lf 1080990361923141676) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642281) (lf 747674510601535500) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277089) (lf 16846094424) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1253511) (lf 3195229) (lf 6124994650483552600078) (lf 1253511)) (node (lf 61027123601455) (lf 1117018060839911524) (lf 118758396592166) (lf 61027123601455)) (node (lf 14027432137) (lf 1117010363385823286) (lf 14027432137) (lf 14027432137)) (node (lf 16175194287) (lf 1130494776001740822) (lf 16175194287) (lf 16175194287))) (node (node (lf 11879456909) (lf 8925921287) (lf 936830091722489876) (lf 11879456909)) (node (lf 34638441930775) (lf 136350046027830) (lf 114362363281476) (lf 34638441930775)) (node (lf 1549304248486510664) (lf 963882476215320652) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 8523817079) (lf 1022420480512458788) (lf 8523817079) (lf 8523817079))) (node (node (lf 14698143899) (lf 837765197128482862) (lf 738672808435154966) (lf 14698143899)) (node (lf 12819308721) (lf 1144009971319816236) (lf 12819308721) (lf 12819308721)) (node (lf 843875) (lf 8855464095949909688410) (lf 843875) (lf 843875)) (node (lf 1148555359906676926) (lf 972878681226281016) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 56628540203047) (lf 1135009369000722439) (lf 936853181466918944) (lf 56628540203047)) (node (lf 14564335817) (lf 1144009971319881774) (lf 14564335817) (lf 14564335817)) (node (lf 136905372803241) (lf 1044912086344032268) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522861) (lf 675616912067182604) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 8191093036038052151308) (lf 1597573)) (node (lf 3825606697) (lf 117656804573262) (lf 91270471270436) (lf 3825606697)) (node (lf 59929625501773) (lf 8043744282121173909550) (lf 59929625501773) (lf 59929625501773)) (node (lf 2056429) (lf 891790798189281294) (lf 2056429) (lf 2056429))) (node (node (lf 10403029131) (lf 3359083) (lf 8560027918612425900046) (lf 10403029131)) (node (lf 131403384938639) (lf 1135043454465704056) (lf 118759067680816) (lf 131403384938639)) (node (lf 14698569875) (lf 1144050653250650166) (lf 14698569875) (lf 14698569875)) (node (lf 1085498367919587504) (lf 84669039378458) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1220629) (lf 117658348478550) (lf 7231916391796985692180) (lf 1220629)) (node (lf 34638710399003) (lf 1135019266887614540) (lf 127558247841886) (lf 34638710399003)) (node (lf 16711884953) (lf 9372026965513663807564) (lf 16711884953) (lf 16711884953)) (node (lf 13872496543863466164312) (lf 855775195309785126) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 103364428988556) (lf 1144009971790233646) (lf 118757322850326) (lf 103364428988556)) (node (lf 11953940561512800755716) (lf 1135009369000722476) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 8707908163813707907236) (lf 9372026979807314968678) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3195149) (lf 12751495230) (lf 3195149) (lf 3195149)))) (node (node (node (lf 565253) (lf 3162439) (lf 8191201122429109239820) (lf 565253)) (node (lf 3959808043) (lf 139646433083399) (lf 8191201135623248773156) (lf 3959808043)) (node (lf 936861435992506508) (lf 918836583665713206) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584194637) (lf 81370504495124) (lf 7584194637) (lf 7584194637))) (node (node (lf 1171471) (lf 3539315) (lf 8560145012202737745934) (lf 1171471)) (node (lf 11216124826914795094032) (lf 117658348077100) (lf 8560226100085774745656) (lf 11216124826914795094032)) (node (lf 48934106587159) (lf 1116994970222968890) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023669) (lf 1044959918455324698) (lf 2023669) (lf 2023669))) (node (node (lf 963857191877664902) (lf 95666437472300) (lf 7674737328758622568468) (lf 963857191877664902)) (node (lf 1548349) (lf 1144031963700510806) (lf 1548349) (lf 1548349)) (node (lf 9224371956382669815962) (lf 1080990361923141710) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1040507) (lf 828759095103651888) (lf 1040507) (lf 1040507))) (node (node (lf 999903581552427150) (lf 126452897726518) (lf 107762474844186) (lf 999903581552427150)) (node (lf 98530627489893313900199942) (lf 1135024762163740716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8781695141208057757862) (lf 138001863434308) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162391) (lf 1044943972181237830) (lf 3162391) (lf 3162391)))) (node (node (node (lf 335879) (lf 3424599) (lf 127552744914956) (lf 335879)) (node (lf 33538124849165) (lf 1035947770123173978) (lf 96768163708966) (lf 33538124849165)) (node (lf 44535523156041) (lf 117653516173366) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584211047) (lf 1044916484390543380) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731791) (lf 3359103) (lf 7674521155976508391444) (lf 2214731791)) (node (lf 3422855189) (lf 1080959578684653614) (lf 107764890763326) (lf 3422855189)) (node (lf 135804653068487) (lf 9298185936127558189114) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389599349) (lf 127550328954912) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416393365) (lf 131950321729580) (lf 84672461881366) (lf 12416393365)) (node (lf 12819325087) (lf 1117024659587399792) (lf 12819325087) (lf 12819325087)) (node (lf 122610245099679) (lf 9371972927815693402198) (lf 122610245099679) (lf 122610245099679)) (node (lf 1139548161054703804) (lf 11811971120) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1351717) (lf 963872583899070522) (lf 882802288551657504) (lf 1351717)) (node (lf 5973286981) (lf 1117024657037197356) (lf 5973286981) (lf 5973286981)) (node (lf 136904835916005) (lf 828739303894351884) (lf 136904835916005) (lf 136904835916005)) (node (lf 3178789) (lf 14898978910) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1253509) (lf 3514795) (lf 675618015605342222) (lf 1253509)) (node (lf 34637770711055) (lf 1135032459483644004) (lf 7231952435987167510576) (lf 34637770711055)) (node (lf 132505178579089) (lf 1080983764853276726) (lf 132505178579089) (lf 132505178579089)) (node (lf 1974385) (lf 828744801452490774) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 138547391594503) (lf 9932374036) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 102265185222714) (lf 127556503011396) (lf 93696104730989123407855654)) (node (lf 12691900403601495359512) (lf 8043744298613848326220) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8523800679) (lf 1022425978070679588) (lf 8523800679) (lf 8523800679))) (node (node (lf 14698111115) (lf 95666437734446) (lf 7674593214670058078230) (lf 14698111115)) (node (lf 12752224440) (lf 117653515976748) (lf 12752224440) (lf 12752224440)) (node (lf 1892579) (lf 9371981937213971415130) (lf 1892579) (lf 1892579)) (node (lf 3227907) (lf 1044959920468590648) (lf 3227907) (lf 3227907))) (node (node (lf 88859811120685952419553286) (lf 112159112151116) (lf 107758314094624) (lf 88859811120685952419553286)) (node (lf 5302231115) (lf 8043618181331607306286) (lf 5302231115) (lf 5302231115)) (node (lf 9150634525732254580904) (lf 666610816820346894) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3457327) (lf 7674521151578461880332) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155655) (lf 3260721) (lf 828739301008474124) (lf 155655)) (node (lf 1035920284480454790) (lf 1035940073407561804) (lf 1044949469739221024) (lf 1035920284480454790)) (node (lf 13758980235) (lf 9297996778346138517550) (lf 13758980235) (lf 13758980235)) (node (lf 1007725) (lf 693632414584619022) (lf 1007725) (lf 1007725))) (node (node (lf 1646737) (lf 3539301) (lf 792711602964267022) (lf 1646737)) (node (lf 91277957943849737030778894) (lf 1117019160485757030) (lf 101166881374256) (lf 91277957943849737030778894)) (node (lf 6107619411) (lf 1080989262411497526) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510795824) (lf 1022425977131155478) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5570224147) (lf 95668115922990) (lf 7305649324896429572116) (lf 5570224147)) (node (lf 3825655849) (lf 1080966175754420282) (lf 13288308806) (lf 3825655849)) (node (lf 14564384969) (lf 9298140910026889052236) (lf 14564384969) (lf 14564384969)) (node (lf 7986667575) (lf 1044925280483565604) (lf 7986667575) (lf 7986667575))) (node (node (lf 120407194820747) (lf 981880385338818606) (lf 7674674279463350894614) (lf 120407194820747)) (node (lf 4765294659) (lf 136347495350316) (lf 4765294659) (lf 4765294659)) (node (lf 64328745918533) (lf 9372063002007264231514) (lf 64328745918533) (lf 64328745918533)) (node (lf 3482023) (lf 1022421581634715708) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 3391803) (lf 91268860657676) (lf 1204363)) (node (lf 12416524455) (lf 126452763508814) (lf 8191147092427720228900) (lf 12416524455)) (node (lf 100344827939109294114947140) (lf 8855419035764380090414) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958091) (lf 972855591482097678) (lf 1958091) (lf 1958091))) (node (node (lf 13624270987) (lf 3539307) (lf 6789194530728616263694) (lf 13624270987)) (node (lf 8781505959783715651726) (lf 1144050653250650119) (lf 7305757431078695960632) (lf 8781505959783715651726)) (node (lf 14564237461) (lf 8412634134196832010298) (lf 14564237461) (lf 14564237461)) (node (lf 974965) (lf 1022413882771505178) (lf 974965) (lf 974965))) (node (node (lf 1237015) (lf 126454441500774) (lf 7674674278363839266836) (lf 1237015)) (node (lf 94905178115550791936065562) (lf 126454441230414) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232909905947) (lf 1080981565829988430) (lf 52232909905947) (lf 52232909905947)) (node (lf 136905641238745) (lf 891803993939427366) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 105014032031887) (lf 112159246352438) (lf 10335027226) (lf 105014032031887)) (node (lf 125907840344261) (lf 1135019264605519916) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798918) (lf 9372063014101892137072) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162383) (lf 972885278296047684) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3457357) (lf 882782498953134092) (lf 1105927)) (node (lf 11745452171) (lf 1080981567239487574) (lf 7674737337554715590692) (lf 11745452171)) (node (lf 52232238784583) (lf 1116994970222805046) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389501005) (lf 792714904921833492) (lf 8389501005) (lf 8389501005))) (node (node (lf 81605370723237347941498886) (lf 3449251) (lf 8560181040999756775438) (lf 81605370723237347941498886)) (node (lf 16174686377) (lf 136350046027820) (lf 122058139484216) (lf 16174686377)) (node (lf 52232641372183) (lf 8855401027962940342330) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056439) (lf 91266109194272) (lf 2056439) (lf 2056439))) (node (node (lf 3825410071) (lf 8926117932) (lf 8560226080294565445652) (lf 3825410071)) (node (lf 1548475) (lf 1135026963469008986) (lf 1548475) (lf 1548475)) (node (lf 52232909938767) (lf 1135039055815114830) (lf 52232909938767) (lf 52232909938767)) (node (lf 2056411) (lf 891809489886953520) (lf 2056411) (lf 2056411))) (node (node (lf 158331889188880) (lf 138547391594550) (lf 747687700647411744) (lf 158331889188880)) (node (lf 963880284776317062) (lf 1135026961187029036) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66527500755045) (lf 675616916563476492) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326231) (lf 1022435876628267088) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598033) (lf 3277145) (lf 7305577264003856629774) (lf 598033)) (node (lf 90673421238057828838834188) (lf 1135026961791287386) (lf 7010609516003201613862) (lf 90673421238057828838834188)) (node (lf 62127843418129) (lf 136347495546934) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449927759) (lf 693636812631130134) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957261) (lf 3506559) (lf 7674539170375017906196) (lf 5435957261)) (node (lf 4093943829) (lf 112160789856310) (lf 12751437886) (lf 4093943829)) (node (lf 8191327264458147414166) (lf 9371981919621785370682) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958565) (lf 747687704741068836) (lf 958565) (lf 958565))) (node (node (lf 50031738707987) (lf 138546786959365) (lf 82469546360854) (lf 50031738707987)) (node (lf 105015911243935) (lf 1144052854421438588) (lf 105015911243935) (lf 105015911243935)) (node (lf 14899937488) (lf 9150666042126304673878) (lf 14899937488) (lf 14899937488)) (node (lf 14093884496544365527102) (lf 1022420481854636088) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 92370051022980) (lf 1035930177937129530) (lf 891813885987192864) (lf 92370051022980)) (node (lf 13490512069) (lf 1144052852273938476) (lf 13490512069) (lf 13490512069)) (node (lf 136904835915977) (lf 882782499422896140) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211559) (lf 6493893502061884063756) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548875) (lf 3424565) (lf 999876089398689804) (lf 548875)) (node (lf 2751782949) (lf 1117004866834595916) (lf 753696) (lf 2751782949)) (node (lf 1679437) (lf 963865983540903982) (lf 1679437) (lf 1679437)) (node (lf 909387) (lf 747675610113163278) (lf 909387) (lf 909387))) (node (node (lf 7379454317793767374980) (lf 3457383) (lf 1044913185855111182) (lf 7379454317793767374980)) (node (lf 105015240155303) (lf 1144040758115811430) (lf 7674728336952530599984) (lf 105015240155303)) (node (lf 6107586579) (lf 1117019159478976566) (lf 6107586579) (lf 6107586579)) (node (lf 132507192074417) (lf 1022435872735952918) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161191059) (lf 102265185689658) (lf 90169885884436) (lf 14161191059)) (node (lf 8120639529) (lf 112160789872716) (lf 122059750096976) (lf 8120639529)) (node (lf 136903762043033) (lf 9150611993433217990732) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114783975) (lf 11006861348) (lf 17114783975) (lf 17114783975))) (node (node (lf 12684845205) (lf 1035923580867362862) (lf 103364159832086) (lf 12684845205)) (node (lf 13624729795) (lf 102259816349740) (lf 13624729795) (lf 13624729795)) (node (lf 130307766132933) (lf 9150666049822886068324) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178761) (lf 15235252284) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3211583) (lf 8191147079233580695564) (lf 1597587)) (node (lf 15637749925) (lf 131950455947342) (lf 7305739405685070168100) (lf 15637749925)) (node (lf 114912724082885) (lf 9371981913024715604014) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056395) (lf 1044913185855660046) (lf 2056395) (lf 2056395))) (node (node (lf 1155085) (lf 3441009) (lf 7305739393590442262542) (lf 1155085)) (node (lf 26941189365801) (lf 1144052852273938439) (lf 7674728341350577111096) (lf 26941189365801)) (node (lf 118761350267028) (lf 9298077849736501100602) (lf 118761350267028) (lf 118761350267028)) (node (lf 1007735) (lf 855768598240018458) (lf 1007735) (lf 1007735))) (node (node (lf 84023517546404981246148614) (lf 138549069316101) (lf 103364025614356) (lf 84023517546404981246148614)) (node (lf 105015911276699) (lf 139648580960334) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584816600607743361050) (lf 1080983764853276750) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1121531563521933528) (lf 972868785621631014) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 122606218043535) (lf 117656804573238) (lf 792718202986954778) (lf 122606218043535)) (node (lf 1630279) (lf 131948912164908) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 137998642208788) (lf 131407277777063) (lf 131407277777063)) (node (lf 3326223) (lf 1044959921273897028) (lf 3326223) (lf 3326223)))) (node (node (node (lf 581639) (lf 3490127) (lf 8560181039900245147660) (lf 581639)) (node (lf 26941055131685) (lf 1135024762768031830) (lf 936838888621211684) (lf 26941055131685)) (node (lf 43435743043599) (lf 963882476215304246) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980517101) (lf 882786897469407252) (lf 16980517101) (lf 16980517101))) (node (node (lf 6420178585566483398790) (lf 3375485) (lf 9530212366) (lf 6420178585566483398790)) (node (lf 450611) (lf 837765198806204462) (lf 107764756545596) (lf 450611)) (node (lf 122610110881991) (lf 8412697184591615311930) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056419) (lf 104460248924192) (lf 2056419) (lf 2056419))) (node (node (lf 5972893717) (lf 119855693643820) (lf 693636808134836246) (lf 5972893717)) (node (lf 1564735) (lf 1117018062517633124) (lf 1564735) (lf 1564735)) (node (lf 14967070935) (lf 1144052852273938510) (lf 14967070935) (lf 14967070935)) (node (lf 14020088513050675347516) (lf 1022431476434206768) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 87650737709102135901454371) (lf 139646903238710) (lf 891802890870751264) (lf 87650737709102135901454371)) (node (lf 1035945575395639430) (lf 1117018059967332396) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129454227497) (lf 76972457984012) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178785) (lf 1044953867785887832) (lf 3178785) (lf 3178785)))) (node (node (node (lf 79791760605869320014184452) (lf 3473755) (lf 81373390077966) (lf 79791760605869320014184452)) (node (lf 34637904994343) (lf 1035953267547095140) (lf 107763280150566) (lf 34637904994343)) (node (lf 12396716465226540220432) (lf 1026938369496236086) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7449731119) (lf 1022407285433204758) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956877) (lf 95666571689989) (lf 828743699054985236) (lf 9731956877)) (node (lf 11363716797751540088852) (lf 125354929586230) (lf 8560181070686570725444) (lf 11363716797751540088852)) (node (lf 1777753) (lf 9298276008120105762874) (lf 1777753) (lf 1777753)) (node (lf 2072821) (lf 1022413883442593828) (lf 2072821) (lf 2072821))) (node (node (lf 10671579283) (lf 139647037456428) (lf 6789140491931134230550) (lf 10671579283)) (node (lf 1144019321196232862) (lf 1080959575597105196) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 14899937488) (lf 9372062999808240975958) (lf 14899937488) (lf 14899937488)) (node (lf 1148555360443678942) (lf 1022425979412856888) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 125355601207428) (lf 1116994971229945914) (lf 999900278654697504) (lf 125355601207428)) (node (lf 14027399365) (lf 1026916379263418414) (lf 14027399365) (lf 14027399365)) (node (lf 136904835899593) (lf 972854491970469900) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375405) (lf 6051198665889813790732) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 6936714439023520940044) (lf 1138821)) (node (lf 3288670245) (lf 1144026463994478599) (lf 6936723459416915230756) (lf 3288670245)) (node (lf 51132458688525) (lf 1116988373153202222) (lf 51132458688525) (lf 51132458688525)) (node (lf 109412288176133264657432618) (lf 828740403405979662) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812062219) (lf 3228009) (lf 6789140487533087719438) (lf 1812062219)) (node (lf 96218744414351) (lf 1144046255673950320) (lf 108863462883376) (lf 96218744414351)) (node (lf 1728659) (lf 1135039055815114806) (lf 1728659) (lf 1728659)) (node (lf 132507057660081) (lf 10067140630) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013756563) (lf 10604306510) (lf 747678908178284564) (lf 12013756563)) (node (lf 16711622809) (lf 1035940075085283404) (lf 127557845188696) (lf 16711622809)) (node (lf 16711885001) (lf 9150621000632472748108) (lf 16711885001) (lf 16711885001)) (node (lf 2039929) (lf 828753597545512998) (lf 2039929) (lf 2039929))) (node (node (lf 10335977612) (lf 1116988374160179246) (lf 108861718052886) (lf 10335977612)) (node (lf 55530505183301) (lf 1035930175722176556) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307497435301) (lf 9372063007504822370404) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293449) (lf 972881979761164350) (lf 3293449) (lf 3293449)))) (node (node (node (lf 106501) (lf 3195205) (lf 828739303424589836) (lf 106501)) (node (lf 1400875) (lf 138547525812302) (lf 7010609514903689986084) (lf 1400875)) (node (lf 114912724033677) (lf 9298276001523035996206) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 1022399588717477908) (lf 1941613) (lf 1941613))) (node (node (lf 13758472331) (lf 3391859) (lf 8560136005003482988558) (lf 13758472331)) (node (lf 62125695688721) (lf 102265185058860) (lf 891813887463702584) (lf 62125695688721)) (node (lf 134154915709076) (lf 1026922976333381690) (lf 134154915709076) (lf 134154915709076)) (node (lf 811091) (lf 972862188551864346) (lf 811091) (lf 811091))) (node (node (lf 711652314142883974) (lf 139648581017726) (lf 7674728321559367811092) (lf 711652314142883974)) (node (lf 9224227824150619963546) (lf 1080981568917209174) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1126021967331868826) (lf 1080989262411497550) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1121531562716496056) (lf 1044959919260631078) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 999886538786652302) (lf 125353386082358) (lf 101165404979226) (lf 999886538786652302)) (node (lf 56630687899719) (lf 981902372551442476) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805189808295) (lf 138000521257008) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277077) (lf 1022431477910601798) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1630343) (lf 3260753) (lf 118756651761676) (lf 1630343)) (node (lf 33538393350181) (lf 1144031961552699399) (lf 6789194543922755797030) (lf 33538393350181)) (node (lf 100949364644900102929465358) (lf 1117004865827602486) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484301) (lf 1022431474555158548) (lf 16980484301) (lf 16980484301))) (node (node (lf 783713206178758790) (lf 3473789) (lf 6493929535256949604372) (lf 783713206178758790)) (node (lf 12550824083) (lf 981880386882322478) (lf 12617220156) (lf 12550824083)) (node (lf 122609976631495) (lf 9298140900131284402234) (lf 122609976631495) (lf 122609976631495)) (node (lf 1728691) (lf 118753900298272) (lf 1728691) (lf 1728691))) (node (node (lf 10268893333) (lf 126450682658821) (lf 7305604289999667413014) (lf 10268893333)) (node (lf 69823216672815) (lf 1117019162029260902) (lf 69823216672815) (lf 69823216672815)) (node (lf 14967038111) (lf 9298140915524447191126) (lf 14967038111) (lf 14967038111)) (node (lf 1139548161054703804) (lf 1130525564072607792) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 11476983971) (lf 102263507501114) (lf 828753594659684384) (lf 11476983971)) (node (lf 5973286983) (lf 1117019159478976556) (lf 5973286983) (lf 5973286983)) (node (lf 108807456308923179341512744) (lf 1022408384273760268) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293473) (lf 811100) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1384583) (lf 3277149) (lf 6789077437138304417806) (lf 1384583)) (node (lf 61026184060943) (lf 1117018059967332359) (lf 11140825126) (lf 61026184060943)) (node (lf 132505178579145) (lf 1135024762163740726) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718439) (lf 792716004433461270) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940557) (lf 136348502523909) (lf 972858889278324756) (lf 14026940557)) (node (lf 31339772698647) (lf 138549069316150) (lf 118760409858116) (lf 31339772698647)) (node (lf 1549287205854838808) (lf 1080976068271784012) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 8121147495) (lf 855774095798157348) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627475) (lf 837765197262700590) (lf 8560027923010472411158) (lf 12550627475)) (node (lf 12685090993) (lf 102258474139692) (lf 12685090993) (lf 12685090993)) (node (lf 811075) (lf 9150612001129799385178) (lf 811075) (lf 811075)) (node (lf 9408965512754617893054) (lf 999900278990553144) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88858040197222780681601030) (lf 1135009369739460666) (lf 12751192096) (lf 88858040197222780681601030)) (node (lf 15638077641) (lf 7527109347266800336942) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052579048063176) (lf 1044959917515800588) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359023) (lf 6051207673089068548108) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3227961) (lf 8560027917512914272268) (lf 1138823)) (node (lf 7046832169) (lf 119855693643854) (lf 7231916400593078714404) (lf 7046832169)) (node (lf 51132727140365) (lf 8855401021365870575662) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941707) (lf 1022425976594284558) (lf 1941707) (lf 1941707))) (node (node (lf 11476770955) (lf 3391851) (lf 90169483231246) (lf 11476770955)) (node (lf 131404458745999) (lf 1135043453861691399) (lf 11811913776) (lf 131404458745999)) (node (lf 14564352197) (lf 1144052852273938486) (lf 14564352197) (lf 14564352197)) (node (lf 8892402629997261095088) (lf 738675007928172570) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1243006692703223812) (lf 119857371734106) (lf 7674638249566820237332) (lf 1243006692703223812)) (node (lf 33539064422427) (lf 1144026466142371916) (lf 33539064422427) (lf 33539064422427)) (node (lf 1794139) (lf 9298276018015710412876) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466164280) (lf 1022421580158320678) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12617678988) (lf 1144009971924451374) (lf 10067083286) (lf 12617678988)) (node (lf 13758931139) (lf 1144016568389681196) (lf 13758931139) (lf 13758931139)) (node (lf 9003056068993060733092) (lf 9298276032309361573990) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244301) (lf 15235268670) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1155205) (lf 3227975) (lf 103363488743436) (lf 1155205)) (node (lf 3959775267) (lf 139647037456462) (lf 103365099356196) (lf 3959775267)) (node (lf 1062963875027697804) (lf 102259816349750) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584194605) (lf 738671709393289236) (lf 7584194605) (lf 7584194605))) (node (node (lf 43433863553039) (lf 3252619) (lf 104463134605326) (lf 43433863553039)) (node (lf 11216124826914660876304) (lf 119857371365420) (lf 114361557975096) (lf 11216124826914660876304)) (node (lf 52232775721031) (lf 1135009369000886330) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056437) (lf 10335576090) (lf 2056437) (lf 2056437))) (node (node (lf 963857191810515078) (lf 95666571690028) (lf 891794096254402580) (lf 963857191810515078)) (node (lf 4094124077) (lf 1026940572411920474) (lf 4094124077) (lf 4094124077)) (node (lf 68725718605901) (lf 1117019159478976590) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007707) (lf 1022418282294476848) (lf 1007707) (lf 1007707))) (node (node (lf 158331889188880) (lf 131950321729590) (lf 8560226083593100328986) (lf 158331889188880)) (node (lf 98531217785703672605851654) (lf 1144031961552699436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076843046387410583718) (lf 2056291) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211543) (lf 1044959921408114758) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598023) (lf 3473751) (lf 666610812324053006) (lf 598023)) (node (lf 59927477723149) (lf 1080983766262743130) (lf 7010591501604692099110) (lf 59927477723149)) (node (lf 62127843434573) (lf 119852807864374) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523751535) (lf 1044959918052671508) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288473615) (lf 3383707) (lf 7969669061156398088212) (lf 3288473615)) (node (lf 4094107685) (lf 1116988375703683118) (lf 108864402407486) (lf 4094107685)) (node (lf 122609976533143) (lf 9371972912422530613306) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131109) (lf 127558583386144) (lf 8121131109) (lf 8121131109))) (node (node (lf 14563877013) (lf 131950455947308) (lf 828744798566613014) (lf 14563877013)) (node (lf 17114325179) (lf 1135039058096914544) (lf 17114325179) (lf 17114325179)) (node (lf 140202699612319) (lf 8855473100950141190230) (lf 140202699612319) (lf 140202699612319)) (node (lf 2089087) (lf 15235153968) (lf 2089087) (lf 2089087))) (node (node (lf 3020202019) (lf 981886982408585274) (lf 936845484885409824) (lf 3020202019)) (node (lf 7047028805) (lf 1135039055815114796) (lf 7047028805) (lf 7047028805)) (node (lf 128108608659657) (lf 1022418279878557708) (lf 128108608659657) (lf 128108608659657)) (node (lf 3195173) (lf 15235530846) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384581) (lf 3375461) (lf 82472901722126) (lf 1384581)) (node (lf 61026049777679) (lf 1144039658604183652) (lf 7305739412282139934768) (lf 61026049777679)) (node (lf 16174948553) (lf 1117012562409111606) (lf 16174948553) (lf 16174948553)) (node (lf 62129454063665) (lf 1022420479572934678) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1543675923) (lf 139647037456389) (lf 6125057704176870785044) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 963872585442574394) (lf 936857580318883910) (lf 93696104730989123407855638)) (node (lf 1549304248486395928) (lf 8855401037858544992332) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 8523800663) (lf 936838889090973732) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698373275) (lf 95666571952174) (lf 91269531746326) (lf 14698373275)) (node (lf 12752224432) (lf 119852807667756) (lf 12752224432) (lf 12752224432)) (node (lf 1859779) (lf 9150666044325327929434) (lf 1859779) (lf 1859779)) (node (lf 3260675) (lf 12348842040) (lf 3260675) (lf 3260675))) (node (node (lf 127005338443943) (lf 112159246368844) (lf 13153894432) (lf 127005338443943)) (node (lf 6107537483) (lf 8412553062806469427246) (lf 6107537483) (lf 6107537483)) (node (lf 9150666052579047833768) (lf 1022398488803180558) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3522863) (lf 82472767504396) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 548871) (lf 3309873) (lf 882782497342226444) (lf 548871)) (node (lf 1035923583082487942) (lf 1035940073541779532) (lf 13959299104) (lf 1035923583082487942)) (node (lf 14698504387) (lf 9371783754641110941742) (lf 14698504387) (lf 14698504387)) (node (lf 893003) (lf 78071969611790) (lf 893003) (lf 893003))) (node (node (lf 1384601) (lf 3359079) (lf 828740400520101902) (lf 1384601)) (node (lf 97318524510375) (lf 1135033558256893957) (lf 8191201142220318539824) (lf 97318524510375)) (node (lf 5839151171) (lf 1117018059967332406) (lf 5839151171) (lf 5839151171)) (node (lf 13577312605488242360368) (lf 1130512368188047382) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10134659219) (lf 10604290102) (lf 7674584206371291693076) (lf 10134659219)) (node (lf 3825655833) (lf 1116994972773449786) (lf 122059079008326) (lf 3825655833)) (node (lf 16711885015) (lf 9371927886321861476428) (lf 16711885015) (lf 16711885015)) (node (lf 17114800375) (lf 1044959919126413348) (lf 17114800375) (lf 17114800375))) (node (node (lf 120409073901723) (lf 1026916381478387758) (lf 828744800982728726) (lf 120409073901723)) (node (lf 5570601027) (lf 138546787041324) (lf 5570601027) (lf 5570601027)) (node (lf 107598678076773038304280644) (lf 9372081016405773746266) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3514795) (lf 1022425979681292348) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 3440955) (lf 7231916387398939181068) (lf 1335435)) (node (lf 15637749927) (lf 126452897726542) (lf 96768029491236) (lf 15637749927)) (node (lf 100344827885064449117683724) (lf 9371927869829187059758) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958059) (lf 1022435872199081998) (lf 1958059) (lf 1958059))) (node (node (lf 11476885643) (lf 3285391) (lf 7674638246268285353998) (lf 11476885643)) (node (lf 8781505959783715618958) (lf 1144050653854679160) (lf 103366441533496) (lf 8781505959783715618958)) (node (lf 16443449493) (lf 8486421110491804434490) (lf 16443449493) (lf 16443449493)) (node (lf 958563) (lf 828747000475746330) (lf 958563) (lf 958563))) (node (node (lf 47832447000599) (lf 131951999623280) (lf 828743701471100948) (lf 47832447000599)) (node (lf 94905178124557991190806554) (lf 131951999451214) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232909840411) (lf 1117010363385823310) (lf 52232909840411) (lf 52232909840411)) (node (lf 136905641238713) (lf 1130512369261789222) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 122606218076303) (lf 8926117942) (lf 7305649328194964455450) (lf 122606218076303)) (node (lf 15369576645) (lf 1144026463994478636) (lf 15369576645) (lf 15369576645)) (node (lf 108203214782563847118798886) (lf 9372081028500401651824) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211535) (lf 107758784053316) (lf 3211535) (lf 3211535)))) (node (node (node (lf 122887) (lf 3408207) (lf 8560172032700990390284) (lf 122887)) (node (lf 12550758563) (lf 1080981567373705302) (lf 891802892347424804) (lf 12550758563)) (node (lf 44535523106831) (lf 1135009369000722486) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389500973) (lf 828743701940862996) (lf 8389500973) (lf 8389500973))) (node (node (lf 9961593105863934074886) (lf 3473785) (lf 108861181181966) (lf 9961593105863934074886)) (node (lf 16174686353) (lf 138549069316140) (lf 127555697705016) (lf 16174686353)) (node (lf 103367511432038939215151174) (lf 9150548933142830039098) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023651) (lf 96763667415072) (lf 2023651) (lf 2023651))) (node (node (lf 5972893719) (lf 9060335660) (lf 114359142055956) (lf 5972893719)) (node (lf 16980091067) (lf 1144034162723766362) (lf 16980091067) (lf 16980091067)) (node (lf 69825364451415) (lf 1144046255204073550) (lf 69825364451415) (lf 69825364451415)) (node (lf 2056379) (lf 1022425978875985968) (lf 2056379) (lf 2056379))) (node (node (lf 158331889188880) (lf 138546787041287) (lf 792723697592205344) (lf 158331889188880)) (node (lf 1035937878814244998) (lf 1144034160575987756) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66528037642343) (lf 1022399588180606988) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162395) (lf 1044959922079203408) (lf 3162395) (lf 3162395)))) (node (node (node (lf 335897) (lf 3359067) (lf 7674512145478718750734) (lf 335897)) (node (lf 1433647) (lf 1135026961925505114) (lf 103365233573926) (lf 1433647)) (node (lf 12396716465226540220488) (lf 138546787237942) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7449927727) (lf 1022401787874983958) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288604689) (lf 3539327) (lf 84672327663636) (lf 3288604689)) (node (lf 7852040213) (lf 10603839542) (lf 127556100358206) (lf 7852040213)) (node (lf 9076798002144061571222) (lf 9150666026733141884986) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114405) (lf 1022408385884373028) (lf 16712114405) (lf 16712114405))) (node (node (lf 50031738707979) (lf 138547391594540) (lf 1044917583901622294) (lf 50031738707979)) (node (lf 140200551866543) (lf 95661135872044) (lf 140200551866543) (lf 140200551866543)) (node (lf 14899937488) (lf 9298239994716249522262) (lf 14899937488) (lf 14899937488)) (node (lf 115457101795695841518534718) (lf 1022421581366280248) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1026913085091496068) (lf 1080966174076698682) (lf 936849882931986464) (lf 1026913085091496068)) (node (lf 14027399367) (lf 837765192095285294) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803301) (lf 891789698677653516) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227943) (lf 7674485122781442850828) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286739) (lf 3473717) (lf 1044912086343483404) (lf 286739)) (node (lf 3288670247) (lf 1135019265209892940) (lf 14898937888) (lf 3288670247)) (node (lf 44535388921869) (lf 981880382318821422) (lf 44535388921869) (lf 44535388921869)) (node (lf 909355) (lf 1130494775464869902) (lf 909355) (lf 909355))) (node (node (lf 1138699) (lf 3539303) (lf 9529720846) (lf 1138699)) (node (lf 97318524477583) (lf 1144040758250029158) (lf 882802290162434096) (lf 97318524477583)) (node (lf 1761491) (lf 1135033558256894006) (lf 1761491) (lf 1761491)) (node (lf 132507191877809) (lf 1130525562327777302) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403111059) (lf 112160790323276) (lf 6494001592850987663380) (lf 10403111059)) (node (lf 8120639513) (lf 963882481047224396) (lf 127557308317776) (lf 8120639513)) (node (lf 1777865) (lf 9298185946023162839116) (lf 1777865) (lf 1777865)) (node (lf 17114783959) (lf 16845668388) (lf 17114783959) (lf 17114783959))) (node (node (lf 12684845197) (lf 1080959577006932014) (lf 7674701301061115166742) (lf 12684845197)) (node (lf 14161600707) (lf 963872580610506796) (lf 14161600707) (lf 14161600707)) (node (lf 134705812644037) (lf 9298240002412830916708) (lf 134705812644037) (lf 134705812644037)) (node (lf 3211529) (lf 12617474108) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597603) (lf 3350935) (lf 96766418878476) (lf 1597603)) (node (lf 12416589993) (lf 136348368306254) (lf 7674674287159932289060) (lf 12416589993)) (node (lf 114912724082829) (lf 9150666020136072118318) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056363) (lf 1044959917650018318) (lf 2056363) (lf 2056363))) (node (node (lf 9887652990688889487364) (lf 3457393) (lf 7674674275065304383502) (lf 9887652990688889487364)) (node (lf 26941189365777) (lf 1144052852877934716) (lf 882806688208945208) (lf 26941189365777)) (node (lf 134154915823764) (lf 9371864826031473524794) (lf 134154915823764) (lf 134154915823764)) (node (lf 974947) (lf 882790196004290586) (lf 974947) (lf 974947))) (node (node (lf 10256777044238889312262) (lf 138549069389948) (lf 7674701299961603538964) (lf 10256777044238889312262)) (node (lf 102816351084699) (lf 981902377114878038) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825607806998102042) (lf 1117012562409111630) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1121531563521933496) (lf 1022435873809694758) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122608365592727) (lf 119855693643830) (lf 96767358402586) (lf 122608365592727)) (node (lf 43435608825923) (lf 136347495546924) (lf 43435608825923) (lf 43435608825923)) (node (lf 135805324288167) (lf 137998776426518) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178773) (lf 13154148420) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1171591) (lf 3178833) (lf 108861046964236) (lf 1171591)) (node (lf 33538393350187) (lf 1135024762902249558) (lf 114360215797796) (lf 33538393350187)) (node (lf 52232104501263) (lf 981896874993221686) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175177933) (lf 891794096724164628) (lf 16175177933) (lf 16175177933))) (node (node (lf 711647915559436422) (lf 3391869) (lf 122055320911886) (lf 711647915559436422)) (node (lf 483379) (lf 918829992099020846) (lf 108864268189756) (lf 483379)) (node (lf 122610110881943) (lf 8486484160886587736122) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056403) (lf 107758783856672) (lf 2056403) (lf 2056403))) (node (node (lf 3825475609) (lf 119855827861548) (lf 6051225692985136201750) (lf 3825475609)) (node (lf 34638576148527) (lf 1135032461027147876) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114587355) (lf 8412697199984778100822) (lf 17114587355) (lf 17114587355)) (node (lf 14020088513050138345532) (lf 936845487771353136) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11208532131) (lf 139646432886791) (lf 936838887815544864) (lf 11208532131)) (node (lf 1646665) (lf 1135032458745249836) (lf 1646665) (lf 1646665)) (node (lf 66527500738601) (lf 738667311346778124) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211553) (lf 1044959922616074328) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1106053) (lf 3490139) (lf 675618011578810382) (lf 1106053)) (node (lf 26941189316623) (lf 1035953267681312868) (lf 108862791794726) (lf 26941189316623)) (node (lf 12396716465226540187664) (lf 1035945568885194806) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175194343) (lf 747680008159674390) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879456911) (lf 95666437472263) (lf 882786895388737556) (lf 11879456911)) (node (lf 11363716799950563344404) (lf 126454441230390) (lf 108864805060676) (lf 11363716799950563344404)) (node (lf 66526426882121) (lf 9372062984415078187066) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007269) (lf 828752498033885220) (lf 2007269) (lf 2007269))) (node (node (lf 10671579275) (lf 95666437537838) (lf 6936714444521079078934) (lf 10671579275)) (node (lf 12819341497) (lf 1116988373152940076) (lf 12819341497) (lf 12819341497)) (node (lf 1769680) (lf 9372081014206750490710) (lf 1769680) (lf 1769680)) (node (lf 1148555360443678910) (lf 1130512370469748792) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1368103) (lf 1135009369000722437) (lf 12348489760) (lf 1368103)) (node (lf 14564270277) (lf 1116988373153005614) (lf 14564270277) (lf 14564270277)) (node (lf 136904835899561) (lf 1022435872064864268) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440941) (lf 7674512144379207122956) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 7231862344203410636812) (lf 1204357)) (node (lf 3825541157) (lf 1144026464598868044) (lf 7010510435711887654948) (lf 3825541157)) (node (lf 51132727140421) (lf 1135002771931119662) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958125) (lf 1022420479036063758) (lf 1958125) (lf 1958125))) (node (node (lf 2885804043) (lf 3260777) (lf 7305649321597894688782) (lf 2885804043)) (node (lf 105015105904783) (lf 1144046255808168048) (lf 936845485690978352) (lf 105015105904783)) (node (lf 14698602707) (lf 1144046255204073526) (lf 14698602707) (lf 14698602707)) (node (lf 132506789224625) (lf 10067337238) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14161240211) (lf 117658348077061) (lf 91269397528596) (lf 14161240211)) (node (lf 136351858360472) (lf 1080976071359070284) (lf 14898937948) (lf 136351858360472)) (node (lf 16711884953) (lf 9298194953222417596492) (lf 16711884953) (lf 16711884953)) (node (lf 66528306077785) (lf 1022418281623388198) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12617728148) (lf 1135002772535476270) (lf 8560226081394077073430) (lf 12617728148)) (node (lf 11953832472922519257092) (lf 1080966172666970156) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9003074085041039229124) (lf 9372081021903331885156) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326217) (lf 1022435875420307518) (lf 3326217) (lf 3326217)))) (node (node (node (lf 172037) (lf 3227973) (lf 8560117989505461846028) (lf 172037)) (node (lf 3154485291) (lf 139646433083397) (lf 7231970443788607258660) (lf 3154485291)) (node (lf 130306155323533) (lf 9372062977818008420398) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194661) (lf 693635713119502356) (lf 7584194661) (lf 7584194661))) (node (node (lf 13758505101) (lf 3424627) (lf 103363622961166) (lf 13758505101)) (node (lf 11215841098488869093392) (lf 112160789856300) (lf 108863999754296) (lf 11215841098488869093392)) (node (lf 1761367) (lf 1035930175722340410) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 84669039869978) (lf 811059) (lf 811059))) (node (node (lf 7895918115861830975622) (lf 139648580960263) (lf 882786896999645204) (lf 7895918115861830975622)) (node (lf 9224218816401005428890) (lf 1117010365936238678) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1126021967331803290) (lf 1117018059967332430) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1121530463204868280) (lf 15235072038) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 999903581552459926) (lf 126450682740741) (lf 103364428267546) (lf 999903581552459926)) (node (lf 47834057990211) (lf 1080981565829988396) (lf 47834057990211) (lf 47834057990211)) (node (lf 9076870068535266394310) (lf 138001058127928) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293461) (lf 972886377807675462) (lf 3293461) (lf 3293461)))) (node (node (node (lf 139271) (lf 3342673) (lf 9395994636) (lf 139271)) (node (lf 26941055082509) (lf 1144031962157006934) (lf 7010555472807673069606) (lf 26941055082509)) (node (lf 100949364644899552838074382) (lf 1135019264605519926) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135039063399366860) (lf 972858890016981012) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1187857) (lf 3506557) (lf 6789077440436839301140) (lf 1187857)) (node (lf 102266595197074) (lf 1026916383156109358) (lf 122058407919676) (lf 102266595197074)) (node (lf 122609976631447) (lf 9371927876426256826426) (lf 122609976631447) (lf 122609976631447)) (node (lf 9224480056518695862450) (lf 6644531232) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393367) (lf 126452763508780) (lf 7674539171474529533974) (lf 12416393367)) (node (lf 1432213954964668462) (lf 1135033560538775654) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 17114587295) (lf 9371927891819419615318) (lf 17114587295) (lf 17114587295)) (node (lf 139105000128700) (lf 1044931877553332272) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 12013854883) (lf 102263641718842) (lf 11140382752) (lf 12013854883)) (node (lf 7047028807) (lf 1135033558256893996) (lf 7047028807) (lf 7047028807)) (node (lf 108807751456828358694338600) (lf 792710506875322380) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326241) (lf 1859676) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1646727) (lf 3342685) (lf 7305586271203111387150) (lf 1646727)) (node (lf 25841409253391) (lf 1117018060974129252) (lf 122056931524646) (lf 25841409253391)) (node (lf 16174948557) (lf 1026940568519524406) (lf 16174948557) (lf 16174948557)) (node (lf 16040911023) (lf 1022413882503069718) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027202705) (lf 136348368306183) (lf 81370034733076) (lf 14027202705)) (node (lf 34638307581975) (lf 139648580960310) (lf 13154091076) (lf 34638307581975)) (node (lf 1549304248486510616) (lf 1135019264605536332) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 8121147479) (lf 1022421580024102948) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111123) (lf 918829990421299246) (lf 90170020102166) (lf 14698111123)) (node (lf 104466222612656) (lf 112155286749228) (lf 104466222612656) (lf 104466222612656)) (node (lf 811043) (lf 9371972930014716657754) (lf 811043) (lf 811043)) (node (lf 3162371) (lf 1130525564609478712) (lf 3162371) (lf 3162371))) (node (node (lf 88859811084653856798556166) (lf 1144016568860000314) (lf 891820483057057824) (lf 88859811084653856798556166)) (node (lf 15638143177) (lf 837765193437495342) (lf 15638143177) (lf 15638143177)) (node (lf 9150666052579048063144) (lf 9396051980) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408175) (lf 6493929530858903093260) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204359) (lf 3277113) (lf 90169349013516) (lf 1204359)) (node (lf 7046897705) (lf 119855827861582) (lf 7305703376888051138596) (lf 7046897705)) (node (lf 51132458639373) (lf 9150548926545760272430) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941675) (lf 1130512367651176462) (lf 1941675) (lf 1941675))) (node (node (lf 13624254603) (lf 3441003) (lf 7674593210272011567118) (lf 13624254603)) (node (lf 7010555477762724118670) (lf 1135043454599921784) (lf 8560289146082511536176) (lf 7010555477762724118670)) (node (lf 14564352149) (lf 918836583800078394) (lf 14564352149) (lf 14564352149)) (node (lf 1085498367919390896) (lf 1022407285701640218) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10268876947) (lf 125354929856612) (lf 792714904452071444) (lf 10268876947)) (node (lf 94905178124558541550665770) (lf 117658348077134) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52233044189211) (lf 9372062994310682837068) (lf 52233044189211) (lf 52233044189211)) (node (lf 13872496543863466033208) (lf 882796793074057254) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 87421577519247) (lf 102263507337270) (lf 122055857782806) (lf 87421577519247)) (node (lf 125907840311491) (lf 963882476215304236) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074083391570215076) (lf 9372063008604333998182) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260685) (lf 16845881406) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1220741) (lf 3342663) (lf 104463000387596) (lf 1220741)) (node (lf 3959775243) (lf 981902375437156438) (lf 7674701308757696561188) (lf 3959775243)) (node (lf 1062962225558880396) (lf 981886979388424246) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389501029) (lf 1022407285298987028) (lf 8389501029) (lf 8389501029))) (node (node (lf 43433863536651) (lf 3375481) (lf 7674728318260832927758) (lf 43433863536651)) (node (lf 11879702697) (lf 125354929586220) (lf 8191327247407931654200) (lf 11879702697)) (node (lf 48934106488855) (lf 1144016568389845050) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007267) (lf 15234973722) (lf 2007267) (lf 2007267))) (node (node (lf 1253401) (lf 8925921324) (lf 8560181044298291658772) (lf 1253401)) (node (lf 8389107771) (lf 1035947771666677850) (lf 8389107771) (lf 8389107771)) (node (lf 191321265094732) (lf 1135033558256894030) (lf 191321265094732) (lf 191321265094732)) (node (lf 1007675) (lf 1022420481317765168) (lf 1007675) (lf 1007675))) (node (node (lf 158331889188880) (lf 131950455947318) (lf 114359544709146) (lf 158331889188880)) (node (lf 98531217821732469624815622) (lf 1026940568519524396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 639588119544446988) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227927) (lf 13288366150) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598021) (lf 3178841) (lf 6051198666989325418510) (lf 598021)) (node (lf 90673421238059478307651620) (lf 1080983766396960858) (lf 7674674288259443916838) (lf 90673421238059478307651620)) (node (lf 62127843434569) (lf 125351037091894) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211023) (lf 9932922900) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957263) (lf 3408255) (lf 82473304375316) (lf 5435957263)) (node (lf 4094107669) (lf 1135002774213197870) (lf 8560226103384309628990) (lf 4094107669)) (node (lf 135804653068439) (lf 8855473085556978401338) (lf 135804653068439) (lf 135804653068439)) (node (lf 991349) (lf 811040) (lf 991349) (lf 991349))) (node (node (lf 14564139161) (lf 136348368306220) (lf 882787994900365334) (lf 14564139161)) (node (lf 12819226783) (lf 1144046257351671920) (lf 12819226783) (lf 12819226783)) (node (lf 140202699579551) (lf 9150621006130030886998) (lf 140202699579551) (lf 140202699579551)) (node (lf 14093884496544902529118) (lf 11812167728) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3020234789) (lf 1026922978548154426) (lf 999895880608120864) (lf 3020234789)) (node (lf 5973352521) (lf 1144046255204073516) (lf 5973352521) (lf 5973352521)) (node (lf 136905372803303) (lf 1022420478901846028) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227941) (lf 15571116136) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646725) (lf 3391845) (lf 693632414114856974) (lf 1646725)) (node (lf 91277957943850287122169894) (lf 1144039658738401380) (lf 7674674293757002055728) (lf 91277957943850287122169894)) (node (lf 16174948497) (lf 1135026961187029046) (lf 16174948497) (lf 16174948497)) (node (lf 13577312605488510992464) (lf 855766399216762902) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812111379) (lf 10604290092) (lf 6493992585651732906004) (lf 1812111379)) (node (lf 93696104703966975552176150) (lf 981886983952089146) (lf 8560226107782356140102) (lf 93696104703966975552176150)) (node (lf 1777879) (lf 9298122895628379537484) (lf 1777879) (lf 1777879)) (node (lf 8523800631) (lf 1022431475628900388) (lf 8523800631) (lf 8523800631))) (node (node (lf 102815008776339) (lf 963865986695086126) (lf 6789194535126662774806) (lf 102815008776339)) (node (lf 12752191664) (lf 125351036895276) (lf 12752191664) (lf 12752191664)) (node (lf 1859747) (lf 9298239996915272777818) (lf 1859747) (lf 1859747)) (node (lf 3293443) (lf 15235219512) (lf 3293443) (lf 3293443))) (node (node (lf 127005338427555) (lf 963882479369502796) (lf 936857579513495584) (lf 127005338427555)) (node (lf 6107553867) (lf 8486340039101441851438) (lf 6107553867) (lf 6107553867)) (node (lf 9150666052578913616040) (lf 675618016075104270) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3178801) (lf 7674539165976971395084) (lf 3178801) (lf 3178801)))))))
set_option maxRecDepth 524288 in
private def p35643 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb1ca26544b9cc6262431187470d3e512c7c8833f28715136a269359067e277aa26c33f13c1512e53c8a7b289311fc04653699cc6262436286bd0e5e17c49b4544794f229eca1653699f224da419e833f179d4da63a393690701398e4c486c50d7a3e4418a87311f02057416f8e62a87b1b1435e872d02be1cbaa1cc343172526264c486c50d7a144439854378a361cc2691c5470a92348a9b4c9e113be50b23eac807038e21e43ea4f9f911a203a4c4d43d0bbe17c411994370c5e188c1b78375062a3e7c34f8f6108fe4da44c48f39054209b44c349898e860c5453f874726b250e44f0835313111e4e3c9811d114e1ed2a22c4fd272701b49c98864a87f50fc3c8544387be054427e84712883218ca1fc8bd10a550f6311943b86ea1a6aa1cc62f0c464df4046804f05511f7e45e87de94ff29f453f808ca86f1b1431186bd0bce1a6c1ba872ea86b03c4046543382be0232a18c2c306fd50be2a48d28a85b0b1c162808c8eb719cc15244b58e821d6a191c323105614ba256c4ad0d8212d2a15c38f071212aa9ebc7430cf24f5a415c82b106221c2a14c7430e1a19d43b753e38e7e0d449f1539d8e824e729ffd3ff0edd216e462885a913b197c22e8615113a114243dc87b1099509e97c858324a1509632e85470dfa4f42a11c15f045e508607b808ca83f20c4415541d90322236458888ca64f155c99353a58c2a4e9441453a38e7e0d449d1476191b6208c39d87610d660c7aa0dd353119950661dc8fc0a75b15cc9d65417868a4fc2a0ac6fb0cc61d7aa09c6290da214e2a08c3b90b49503e36182d309560e74018540d81de033a9e5c4ff0ac14d361f8808ca63f100c2488538a63b1d1c98e8337263e0b4c16a93ca8eb31d1c3ab87590d864d32a05c7cd0f8f23243e35409837e0f54a03c7d3280b4e4c036531d8e8e18c41238249263920763e888bd1039500e11685fca803144c2b4489d913a2344423482190f22082264c48509914fae27f93eaa7ff1b2c19853fd8cba1d7a9fdc6730d3d22864508614a7f319c43b653f78ce60a829cfd39f0ead4fd6387876ca7931d1c36a82d305aa4f2429d48cf8e8e05f429b85350c621b5419c47838f06233a9f9c45d0d094ee639e83fd0c8a4ee23c5c78b119a1d329f8c74704860d6419a53ef848618ca9f6c3a908714fae24784e6a7d31b0c36a84ae90cf237443353e78dda1d5a3b2c6690ec94f963388772a7c71bfc3b153e1821e04f2275c493092a00c2272c4eb0d9213929efc66b0e761bfc1aa8760a7bb1ff49edc73b0df6198c3b045a98ae616a29ecc4ff0acd4f5e1b3876ea7ab089c1108598a7a715ec2bf8202a7a34cb43af53cf8f16226c30a47f78c2a09fc44e88d10fed21be30a88cd11ba226a3c3c78710dd4f36289808ca68b191429e86a98a921cec354874b119a1e2c43388db26891aa62a483ff0cd21cec35286a90ebe4d3c294486991a221a29e5c4092793101c0184401880a100401853c788ba10a29a7d34f10d14f169d988e0a78715f42bf8030a7831bf42a5875ea77f2354422c8b110894ef646788d111554eee99088a8a773237c3c1886911b61e2c466853d0e961aa429453b78cba4ed639d8760904b0ac434247fda732236a142c5730c2a22743c187f71112237c14285a9089e1d9a3c2c573104a20a43c187850fee222445082850b52113430a47898f121ff23fcc7f92767231444553b1847609fa9d7c237056209fa995d32b0c294eb61dc85a8a7572234458885ca7531d9c9cbd39704fd4e9e30a886d274b22c445053a385a20c7a9d0c23b05a20c9a9cfc6c10a651d7e39d875ea73b1bb43a9539b90ce4e6646e88cc8ff722c43fd53978ff622c44715395840219dc102481f862201b440f9393914e1e4a9c8c389078d4e3e021809f086202e20f3c0410442079a9c6c05304460a34100538b8f624e2646587cea70f125c29a538581c206f2086c10d02161b5a9c1c3e709014e0601f815b011947fe2d883eb26f1079e0e781e6a3ef47dc1e983d123f147de8ff83d923ed4dfe1f283e708714de60299378a6fb014c112808ca6f7100c3195379840a00bc1e4537789b6135436b537580aa0fac0465373a42219f490353718af61d0c38686d68fbb232c3ee536780a64d9a9b7c22100a6073c102536d81e603d48ee536b851a4d929b4c053044a4d9e102801901194d960298223040d20ee464883aa6c71d0c383935ca6c311cc046535f8aae15a29aec67906c21dba9adc7410ca21bac3aa535986260c54046535787ea02329aac1850ea223343c5882311660c7c30986b8830b180c30486b9063e22dc4628826830306040c28030a6a7237441153518e760b4437f8327267a1d829a7c78311bd2dbe5b7853aa66f15c43728643266d4d3630f8330a69715e42cb53498f7e22f43d4534783b60aac12f53458e7619a41ff875f0d6214a29a1c3ef0e594d062bc83a90b3d4cfe371864706861d3299ec8df267723444125339859e0c7a99bc1e10b154cd63a39333868a0cc2998c73b10ce21a43c58783119a237c3a586010ebd4cbe39d866b046e1d84996c61511be4cae468889ca6531b6c322874ca64f1d0c1b18772a64b0b44192532385a60812990c8dd11b51d6e376875a91cb1e1c472531f8a721b5419b531d8a722dbe24c849b006117de11d823916dd17d62fa808b0bed) (ReplayFast.packedGroup 6 0x51e4020946f13c549760f985a6a4af0cfc1a1894091e723fc4799110a42f19ac3b0c7390ec123ce323834d0e72010c7aa80330e2a1b8c4cf89b311e625bc11d82cf267215c40f0882311ba21f43f688090b12162c12f82e905de08741ee82af0296207a90ac03f008651fa888c34d204323fc371873900863d5449d894112a24ce431f878a91ff01bc03e8019040251e40218f5511fe5224a459021068600fc020893b12d6255c1aa81f3242e0b94888502180de01f400c820129224854037807d0032080401f803d0082524c4c38a6d06aa07cc90b92652042444412b82e124ae0dd492e549383c20b3437186ff00de01f400c82010082248ca4982e905e2486aa49c5710e7200fc0218811106222eca3852158082266c53e8a8d03c24852a48c93b12d6255c1aa81f3068a4992a45c9b312de24fc31f81e1046e0d0ca45825f12de01bc03e801904020104491826d2435522e39c87f31062236499f49238082490247fc35b2916248c1a188fe9247010c7aa835b123e01f400c806f040251e41ad88ff03c20d6c0208903124648560f983452429523e370948d8c7e1d3639c874ca9170d6c48354798af651e2a44c707287d205e462881705f9521e2b8887d0fda162412f85c105561a6a8b7d22922de0bd490a548585d2097ca41c80f0fe322c43f8548183c248caa3fc511095951f601e804308ee1102a3dc3b924dd4ce611d9338a8f3177c3848a32a8ef078491e53998cde1a6a3b0c74d27321d82425c8b1109551d62a3875e8f171e2c411547385ae1b5a45ac73f04760d3c18f444d889a177c54485c100863d5453c8571116a19cc4b3864305864d8c55586fb0cc61b940f0858910fa220c46e88b11046221c40785a703de51cc1be837f05420cec181824305d20b3c4f8547386b227144f88239067a4e8aa34c2e91dd3220c458880e916b11342ef806f003201f44cb820328d211342ef8a890cce17040218f5514f215c401f80410dca271438181f3059a3ba42d3888911a222d4a38c6b909061ba4259546f83e6486aa36c25f28d7220446287eea8d3010c7aa8a7903c2259aa33c7fb1051519617091e28feb23743fa546383c23bca226c44d00823c2c22680431eaa29e47d885831fbd51861068f349c3f387c036544b85160a4419c544780da387c059543f8ce21dba848c8dd10460c7a142c2370c860a12226c6e9089928ce33785b8889b188c2268aab0e0e19c4397869b06e61dba226c44d14653f2e3858f778a0e1cb2226c44d1edf19cc161869a889b010c7aa8a7900de006403e8967089a2a24384866f040216e2226c07d00de00642d0820300fe006c1e38643132e08dc00a807901a201044e2828583c21bec334873b06aa07cc8489219089a0a127aac5791ea9222e44588c510913d5637385e70b2d3d2628084e29e4f22c444146238c4600fc02186cf0d7a144425847a5808e23243d280c29437198c2d24791917a1e4403647d790ae06fc41787d6931311bc4acd43f00d91b1644088c511a518be0ab808c8c4726244ac862f1436188c34f94470d8a1af4163942d26b250da747c28d0405217e42f87bb91921eea707c51b0119286e2ef85c10ae2013c02a8e0f0e563a3c7938a1a9e63234445a86b89e4f3f2c7e184471c65286e367805100aa1b142748a1b1fa612fc7e14e8f80a23a62707c0510e8a1d0c36286bd0e62383c74c8e8f05ea3e02747c0531e71383e27689d1136226ec4d486630a92141c4d6848507724da2520ce9905ea3ce2317c959288e383c36286bd14821cc434b862f26b11e4e3c9806c9d0f06fc73cd44b0f7d18be7e98f610d9e1b14317862300a2013c02980551d3238cc79c82a31f8613a413784bf1301218643087b191961ec2707d44712b229042ef871500e2035c7074e73867e2e72715c3db09f9383e7078ee29c3f3f843c74e0f9fa6054436786bd09564e447e183d5289a13f2701c7d1038d290623f872b0d2e17cc31786230a36158c283945b26ea014402780530546383c5208e791d1e380c743826f089e25f2520c04f1ce6387c5208e2a9ce7383c02986230c5e013c1518e7314823ddca308f54948313145204e7380a6188c317804f05463d24a308f6e94831d143a18a1b14ae15245204e0f80a6013c0288e0f1ce63c9c79884c5089e286aa30c2f504de25c2a2fc0fd025551760ac8134a71306f43cdd3890f35516e28d9448a8b30d5460249e5988e279464e5457918a205aa2ac6e528a7231445b86b8901723444054863917a218aa28c7cd289f23243d2544d837e218ca25c8bd0fa150f637d866309d2139c2a183ad0ece4f142d2542f911a20a29d5c34f19394da638084c72756169291ac8511fc3232c3cd4fb39f66151ca174fb39aaa152c6984e6386a227961a98bf092b32624a2386cd0d8a188c35e869b0d321cbca1e822f01ee25644f2808d26fa01542dc8e63151525664ac89e58082010c7f08f0f0b063eca4acc0f70d7a1b14397822f287a1d0c36686230e8e02349be802100aa16e41ba837326d2398c4f28a8f137625640f0833f06a248d2731cfe11e72168c7e14989a88e1b3436286230d7a398c4c485e70d361a642cb872f0b3208bc07b8043011a00849b4c22f03c92626a23862326d2262411785f30d35511e36286230d7a17c434c83f30e5926269b48e631312512ca2387471f22)) (q (ReplayFast.packedGroup 6 0x7d602581f4873700ec1cd41fb809607ea08ec0370239225e39f9324877b01341de43bf809a0efa1ddc04d07751d8e39d87628b4f15cc2d3487f91a221fa3ecc8dd0fb1221e46e888690272374409477d914e1df23f4c8a70fd11e7e453879e912b229c44b4805914e201242ac8a710a91dee45e877a907b22f444a4837917a20da3f3c8bd0fcd1efe45e87be8f6722f43d94831917a20f240dc8311035204641888108fe720c43f948a1916222820e6c8b10399226645888ae91032314461480d918a203243bc8c5110120be4178876907320bc41c4857905e215a41fc82f107d21e643c8898900f21e440347eb90f21faa3f0c8790fc11de6465877890e7232c4394835919620d23bbc8c90eed1f8e46487e28d7322ec35c489f91721ae23ecc8b30d71185645286148f2f228c30a4795913e18520e6c7d9039901b63cb806c8f1f1e54036478d8f1e01b23c0c78d00d9004e3c080128efb1df4009477f8efe004a3bdc77b00251de63bc8012a8df239c3b347658e761d9218fc73f063d0c9e39f832686431cfc19043258e7e0c923a5c7390e951d4639c87508e9f1ce43a753298e724ca23b3c73b0ecd14ae39e852a8a5f1cf429745298e7a14a2296c73d0a5916262b885888b1715c42c5525780aa495aa2ec05128b950fe3a19488a86f1d0ca1f540d809e5032519c57b14651d06327947c8c471d0431153e58e864f929fcc74327f14fd63a193f4a72b014c9ca53e78e824f9a9eac57927a94e4602a9390a7c301449f053c18cd24f029c3c745270d47fe11391fea6bb1d0c9ae420180a60802101c0530405081602982048413014c10443c980aa0f221e6c05507990f1e02a83c6878b01541e243cb80aa0f2a3b8c7430ee11dbe3a1876e8ee71d0c3b9476d8e861db23bac7430ee9081e02982068a6f1d1429b45358e8a14d219cc747067114ee3a2853a8a671d1429945398e8a14e23abc7410ead07662bf81d8872315f41c840d1809e034206ac04f01a916fe2bd85be826f014409b413980a204e209ec051027904ee028813a81a7013c06940cd809e0332067c04f019d02e601e80b8826b014409a45998af216622cec5790b3916f62bd85bc8b7715ec2dd45b98af616e22dbc57b0b6d079602081e483db01040f641e9808207a20f5c04103d50eae02183aa86631d1c19843338e8e0cca19ac74706690cde3a38336a67f1ce499f459b8af2166a2cfc5790b3d1d563a087548ea71d043a95217809e485a848c739212126e639c89b8a63f1d1498f444b8082112a7aac64b1ea9504e3a29412a7a7014c9e953dd84b2095480f536787724c223bbc7770025262607583d313114d0e06680a3014b029431940ab8c5618a405593c2a667153c2055323833a065c04d80b891cb198c2d3484d8e7619a422a876711ca213290bc0f1242d495e1c683c6a42f02940675111809e014c15144c1859a1cec37281e105d22044404883111ba239c45d88130ece1ae426082fca1231cf439f8cd4a0432cac2a58b389c1f1b9c2f3872c93c7190c0f0825e93731cf439d8d868e6f1cdc4cfc05509c9236e3749436913742f4137926a8b2f1b9c9a1859691071c2c37485010e611cde38584e509ce0e3c1e347358e6a1aec39b47258e4e1c940b048238ade146628c8e0e889b43cc82e844721e1112e03a802103d10a1637485150e5901be311807d00de11341428f6f0bbe408492b844a8f171ce43c5444b8c4601f403782851ede177c8109363089a010c7aa91110c8e112c4ef89b314da29f411c86e306a2485a225c07900fa01ec7b785df00fe4d9c03782c30ce640842e0936326460a8411a86310896220c37085710c8e1ce40f082cf21221624a438351110223744dc88c5104622cc37d88d3064a1ae43a881630a42120c29c89ae91071b842b886470e72273454682cd0e0607842c494871102237446288231166234c99286b90ea2058c29084830a7229a2225c6e10ae2191c339873913c627dc4cf81e10df6198c1668589290e275444188dd1162221c44d88db101e286c2d3861505d2112c1788766a6471b8432386730e720d341af909112154976990887ca42f198c3b05091847207841679091290d4446311807d00de0a147b785df20424d8c2268957128225ac371893f06a24f740218f55291a2542810c2c30ce6090c1ac82a126464cca491c353069e273247fc93f12760d3c4a048f38ae6199c381925c916f08ec49142858c460a14a44844d11fe495c0218f550dc622dc32388f3130e277c53e823712470d4c90b48f3889a188c47f9257050a22dca4481e1222223cc4b9899b06a2248a479c8f320414446311844d11fe495c14288b712de188ca449021133e0d4c4e650218082078492048f3869e0d544fb48b79276522447f902112820d4c4b5428580de01f400c8623089a23fc92b88f3040251e41a6873900863d548888647050a261c4ef8a6d046e4ce40f987030cce1e145104285889a188c47f925711e6444416686e300de01f400c820128f20d3439c803f008615c41428973131608e418f8703104e231445b9470850b188c22688ff24ae23cc88881e10ae2006400a86470dc601bc03e820128f20d3439c8079007a006c020804300fe08dca3793391046237443e87ed119a521c2c582650ea21894338841f01a20f1c21f8a0513f60a14509546f83c2) (q (ReplayFast.packedGroup 6 0x17b404655d18b86161aae7d3210ebd5736371833f0e99572e9dd875ea63f05f498f55c991e607cc447881b0601571e2f9806f0119571606d81bc8e47055c39487230272044608981110dad570e41f87acab8309040ff8677054111060ac84d1026d10ee220861d08751f5e07487d708d156fe1698247066d56861e88385023a56841cb55bd8b4607daaddc027017156e60748e02ab6f055c1128316ab6b163421983aa8b5716ac1e355b381c200d402480fd0f2556c6348868b0c6556be035806700c65136a2684f4a6d3192c2fd47c5907e1f1241cc385072d201e33a877485731e3c40382b88f470e5c41c87a2a62b4da498a400f8252003c0fa55adab420472ad5c3eb079556a62019496ab4f1aec36484aeab4b19e41b58772ab47185c312843cab4320e43dc559f8e5617f23d2c0950f4956761eb8790ab3710bc21b8632ab33127425186d6ab2f223444f557581da55d2acac4ff29c9564e08a86d6ab2303f408e558f83c61e863f087a0ab1b1f7c3ce80aeab1703fc08e558989ba0f123dec7bd0f620472ac3c0090161561607e811d0f5e1eec45847b78fc21edaac1c0910186560c3d347c9820205ac09587bf0f91560e7f080b0ab03026407680ceaaff1abc35b957da76a55ee99e831eaaf308a40f45577845607a29a6c043269955d604c80b8aae7220438e55718a8e181aab7c6c50b0d55b60808128aad7037406d91dcaad30254061556781d2037c842446d806e00ec01c910288cf119c032846c92b308344ac55658df64f6c9e288aea6ab0f949aa556391022382ab0c66b0ecd557e40682eaaabb0b34a8e555b85c24012aacc2192809555e1ae83452aab0ccc19a86cb0c4e1dbaaa9c79f0f695546379876291870d9c461554f821e04daaa6c2cd05f9552e313833896df19ac5b7554983c21b942c45547859a514aaa2c34506f51ace3598766aa870cfc45955418c120c92a9fc0e1016554f60f082e8aa4b1914a92553b8c7e191c5e555398a221cb2a9bc7830ea154d61ff866d08ad543e3b887730d96543aa99c57b0e221b5aa7cc6e729f154c63088528aa3f1b8c323951eaa5f1704479552d8e0e1dc2a82c6792a0953a637394e8aa571bfc37c8da4aa530b34371951ca95f1914a57552782aa04d2a92c6471745548e38885b8aa431c0c0f988f3283b507417d551f86861d42a8ec5730e06514a9cfc66d273d546e1248334aa3304f49f081110665545e3ec88cca80f501c0de551582b204eaa89c8110d7154461128206aa1f189c19848c38cf2090c461526583e64992a86c4af095a1bbc1d5550b89fe542624784aeaa0f0e7425554bfa97e1dd2a82c3610ee94c760be931caa0708e41678324aa0313b4181871e92b3256423546078de61b6c30354ff8c7e1b843a554fd880614caa7cc70929f152262ed9488a9f71c3433a876ca66317042db460d86b252e2303d3310a52181c306874b0ffa1d7aa7cc5db0b7953de1a28332a9eb4adc25f918aa9cf100c32983a92956158c21c45bd8b6e16f430b867727aa539c10054f389da1c6aa78c7fd0e9953be33b85b6a9db074c0f254eb82fa0d1498e54e98e12176c396872f09da0c4c26383ad0b6e16f430b939529cf073c2cc54e587120f12190c74d28360c82a71c6750e1a16fc2db82270bfd538624784aaa9bf481c9008447211d53761138200a9b721a4294406d872e20e403654d98dba161aa6bc887117d535644085c10e35534e9049201097e45a22cbc5ed0b2d0e9632983a52695534646f886928bd533e79888dea99b028406645158dd2145439854cb8f062302a64c10f298f055c09a54c5846617e2a61c6dd0b8a1c72a60c2330bf952fe3138334a97b0a941538241040952ee1098790a973090c198452ba95e14aaa5bc0a101a952263299488a96b4844904871923dd52ce3c78807057552c68c884bf25c552be9cd87509177087c10888baa95b0d2c9f354ab892252a61d484aaa94f1eec3c054a58dde4d2aa12c70b010e143439a94250e61528e1d4848f09fe1bbc25553ed8ca64fb2a50c0a1019d527e33c949d8e0e1db2a4dc5110e690b0616082bf01195266328939ca92f124429954958cf24fd2a49c361292319e43b9548d8c8a1d2aa45c6530dde52261d4934aa90f1b6ca3fc6450a7a517c9cd874aa8fb03c406954718caa1d4aa2fc4850a7a516e1fe8528a89708a40f65447846217e2a21c3ff0a5150f60878134a84b1b9c2fc541184760c9aa07c22903c94ffe11885fca75f21249d4c85b098d4e8607780d2a73f08dc4505369a4e6168c981535587120f229a8c5c50e35130637e84c0a6871ceca1e533985aa503a3c2c66d0f0926260268988a64b00d4a2343238e7e0c8a747c73b284922761fd889c96df1cec9d44a1b8e724d52472c04f268523762b9936891a311f4a2d46058e8a2dba0c2c6050309165e2bc8596919703a4a2148c98e025042462c745273d230e3a193fe917b0d449a848bb8ae6239245cc747289522ce39f933891630124a2f48af8ae6286a453c0531d1d229633093ae91470d3c9d045878ae2161a2d2c5730b49078e01c81e2873300ec1cc439780760e5a057c035015d02c601a80b0816700d4059412d809204b2095c049025504be024812e8253012409440c1808e0302062c0470189030e02380c2818f011c06341f7809607da0fcc04b03f1) (ReplayFast.packedGroup 6 0x16dab73c3b90b8a23723dec0fd0f7953960a09590a6ef4ddca7256e590ca13eab71c64b0b31564e21a80b8822f045cac956e1883a5b7604896dcadbf17d49a0c65326815b3e13d96ceadbb036405856db80760f64a0256d9803e005c0ae83f301195b5e9c480b0adab0fa404654cd812a5332b69c1ad2b015b3601696ccada303c406756cf8b4607eab66c4d107895b2e2c981e8825b04b4b64c7c5077d4d269a481288b5b16b410186730bf95b1e0af872b062d5b162d88204ad8716c4b60c3eb078d5afe1f383c4ad7b0fac1e256bb8f8e05aab5cc0e5083202c2b5bc09301615ad60a496a49f5b050c743812a904308cc04647c3892214e2188c129062220843e147bd82821ef47d656b38122036406156b18bce192c34d56af87b25a6cb5356ad822204da40ec1bd103a0c42b55c15f26f95aa61f483c4ad4f1f3c0e356a581fa4e2ab51c107035604dab50c22d26e95a6e7f088352d355a7e2488534927324e449a808cad3b1314b36569b883e0e5c00680b0ad330134ace5697802e007c046569583a60b5ab44c015003a02323d1c1a32d1100460088009083e1e8c0585693883e02c2b48c38b07555a3e79888890b515a36026838500d9562e0a4958aad17027404f8632ad13133caa75687806e071c3e787d10f625a163c8800502395a0e2c983aaad031124061567f84f60302b17c2212c5d533622380c28f2700dc3c943bd870a168c1de41a5834a5332aa7c1592a9d0a4e36d874c85170a2c1498632acfb068caa7567b897e04aab3cc0f5085e027c05c5677810e02242d885fcaceb050c0808e87025159ce07f8861829a047443084f48227135c0898136a8bb043ca2e5671846608ac2cc566f891e140437484b0acdb0504ac2566b81ce501ab34c0a3051603429c5c1bf27160472b33c3e529c94d5e07b9356accb00ec1ed9404acc7025406056618362239243fc87f1111597e05093c2acbb014408793c302de04d2b2dce4b1de23d941728e489c47036c711564f82823eb607e81289a2b170c68a4fa39f463eb41ec8fc6a8c3593ca308f06acb31ed408e565781da0264066565581c2594e04980aeaca315e42bf95789c97594472582dd1c7d594616f82e11de5593e10c82131dcd3e8e1f083dd1f4537ae07080e91bd5593604c80d0ac9759247ac820f1e69592610e82131e2558c61f49630ac8f1a5ca625645914220a4192485f8256217c27a564381b25012b20d44f018155de0708093271202ba754c5790afe55da74fcea91d3e0b8471c563f828604aab1ec04d00923a12b1ac6c70da215ec2be83c709d121e62bc857f045a07a23c7c8790f1d58c62bd857d099a0f22aa0cfe1015d4e4e1f683aa89f300fc27c4a759e0e39741708f7a90031de44004989840a0a824b0c7e30f011c8e372858305d116d6223898889f3042404d93c282f72354466889926a6550433f417782f605dc01844e18cba1bcc9da40598092016483e41e7a72613d202ec6170c3e0a9202cce331c62013402590c7214658c42d885b509c20164396872f09a21c8a02cce311c66012c851804d218e58c42da84e102220164b1c90ca80b3079c2c0804b214656dc8598e311c66013486396310b6a138408885b121a2168402e805b0e32175c44a886509f2016409c41e78096428cadb90b3009a431cb1885b121a2079c84e963521961c6453a81e112c158ee0eb82d6ac6b012c8518e311c66013486396310b6a1384088963889c30134863804b214658c42d890d10dd21bbcadb81e72166427427090cb094e58eab18c04b214601348638e331c6258c4102802b03ae58f426c9635027158f602690c70096428cb188205005658e4865936f213a1ba437795b72166138486883eb0bf5138637786e909c24304254963b85c241b2b1cc15909a204e2b18c04b21464dbc84e804b21460894859808705c241b40839631211d016602c805d02b213f486544f9809a431c02c805d096e134427c90ca89c31c642c18a7489b3136427086d6ac6f0d7c1bf56358112021c9bc5633844a0812b18c04d218e015c02c805d027212dc26881bd21961f4443184f4ac5f073c0f254718dda51c2b16c2d3048e0cc2a6ec5bf29ba16daaeac59f045a4d2a943c6dd2ba948ee07b837ca07740ec91d8257250d58ae34a868f0c6558a62018536a7931b549e446058c62091c1248604ac4f121429756258dfe4ed2ae7d5cf117d52bea2f853d295d588ea78875e8d4750b4350c6a30c2e1a82b10c64f08ee1a62464c57311914e6e9cd852cac3f1d2ca65871aac3b0b3438287d8ac3700ac1005619910e2332b0bc8d5113219fa9e4c53b08124f22a3ac6fd28e958563c1874cac2711642e0867eac23172c38d560f85ba1622b06c3930b0d239ea0f88e727694d063779340ac1715349c356098a9a53f2b03c0e3056e02bc7f08800ac0b574c38d56038e36535c2d2480b90162302b00d3b50c1e0c7aaffc71d115b220445655fd8e2216daafdc5d90cde1a62afcc67127e957de450889eabeb558c9da55f38a9e1db2af8c22d03d957be16687d8abdb1b24249872d2bd70fc41d555e987724f042a595e791c657964258450abc708e418f55e18b820aac34055df8b82522aaeec1cf0401576e43f88aaabb355cc47055d78b961624ae9871cabab172c2c355d390fe23022f7c653087210fc9a580f50bde)))) (q (q (ReplayFast.packedGroup 6 0x284068580f87fe4e7a9f7c67327dd6036b2681b4b0171d0c33c93eeb013157c3b858078ab24fd2bcec55d06d2061cbce57cb8bb21a7224cc49909365f2c31954a7a94e04aaa5cc3c329b90d9e1b394b8abdf1be4af758058cea16dac01c0430082167ac00c70f09c55ffe33c836b0ee95ff6201843caff715cc33283ff11414d1e9a38598aff302b40cc481190222362bfbc21d280d5fd631486d6afe7184c35b831eafe311642b355e183fe5782bf7c03d007e0652bf6c3e1280d146e28d850702715fae3739772afd30f843c857e797a2170c5ec57e58e1216dabf1c14f280d1cce36186cb0e655f861fd88a0afbf19b445047e98fd21f4abeec05300aa16fabedc1f50fd21f02becc3fd08515f5e0f988a4afab48d423457d3839e080abe8c65b0b8e1bd42d357cf81865146a2881beadaf024c07096d6af9b171c37a871caf6b15ccbda5473805a00bca3957cb848a090401857c988ba5c12be3c6430b0d5f160b985510a695f0e2b9866511415f069c09322af7f19949e7439f805e0e7cbb957bd8cbe5ee2818d033082e40c2bddc6370b9619fabdcc45d0cfd576eaed867eaf6f15440b996288c231844a2957b58e02514a3fcc27f0ff2169abd9c6750e1a16e2adcc7912b71076612081ff03b1103e2078684af6318ec31b8d0eaf5f00b40c457ad822e0622bd5c0b708755ea695c841920694dee327937aaa8f1be4aa357a78e2228cabd2c0f301715e8e32488a0af430e2c20553f38cbe4fcabcfc24306695e7619c86270c621dd4364853aaf372d5c57a81f315bd575e31b95d6af331f6443e57978c2e5e563128438af27198434057918bb65e3e38485b8af1b06740799322af1717040ed8598af13172cbc043c380aa0f0c01857878c4a14eabc2c5c31b41221e44388a8af07056409b5293a152113c94957818b8e362abbfc051009e06eabbecd851a9615146b6577b9a8e3604bbcc5451ad15dde6bd8d630a8a3502bbad5d50bfa4d2a9e4c171066518160c385510c0a4f2419c57738b3e57540f2436584860d9419c54dba8ea12142a394db11bd5dc611d82d12edf07ccbb6c2fb04fe1fec40c55e18cee0a84af085b8aed717043405769820e04daa4ac55329295d9e31f86e10b1105de2a8976302ee5d9629a85370936102401857638932101c299536188f24d82bb0c23b0cce591639f9644aebf1c1c3b7541d83e650742e288f2ae8b23343079744ac131b942e59752892f125cb04452b87fa14f42954757896a1d5cbaec6170d761dba462c4b50c3a2312affd5ff0d01574e32186e50b965d4cae99548aeb70d0c11b82b1267e278cbacc7f311b153c6a7893b4a89311f4a245757ab9a506caa1575586be0df2af1c2cf067a578a1bcc30306f15d4e18486f90e3913062b884c0ae6708c4b99568f8ae65a3ab43c1492d0d571e2f895c68bdf1b9c2f753438ae64d0a99cc6d5267151360a8944ca6ef0f949bb568d87a25a32ba8c149271557b624e95ec913b18ec44e48e78dfe239ab8fc3e32e3d3eb60808facad9f084cb6756ed8de65bb2b4dc0e12d355d3e0a181beab67050cad955e98cd257a2ae4c7032b9156561f69594aaff182cabf542581125092ba4c2d12e915d1e33a9746ac4b1974b12573182ae5cc2b93c2312e4d5c6e1f1971aa99b037ca66568181be5a021dec3dd077916b611385acacf7051cb3d574d82920472ac1c0d92b0556f610995bcab3f08ccacf54c38dea530a0e6c5770399134e0ac84d2ad9708b4b6555b587ea56d2b51c1552d455b1e11996c6ad070fc4b4156c5844e5b12943c637250d16ae1f585aa9193199446455fb8c9657eaac4c3e72b1155ae06f956aaacf03acab3574b82ae04ea45dc6fb1175549631c9524a9131b9ca44553b8c7254eaa55c6ef295522c60a088b0915f1bec45748a78446229a451c73f1145590606e82bb2c821ffaaeec2212bb959a6077966880b3011c02c564d81da5932403c70d100d195632a84b4a4af0f9c92b46238c36188a9c8c3e52721239e1a888e727455d2611c8351063d5d1e38694dca7f31c1c9fc5745a6a60c7aba1c6010c1255f2ba0c17127e150ce1179432ae7f19dc2dd573d875600a405c573b846217fa269c4d3027113de798881505f513ce279806909ed5ce6377859cae6f2254432573587ce0f2ab99d42d0bf95cc618b870b02715cbe25084a90dad5cb60d6947cae571b9c2cc572981de0344b3480a4ae4f1a4c164429b848a0a6c052572581e252860d394a0ae47141c272572181fe053408e571f843e5c760a98790ae37054c38c84fc800f00ec41b8791000e0e5a43ac79f10e95c661379662ae2f19ec2405715a9c617d2b89c0f101a1564e07a9592a6af08c49ab40a78152029c31957118dde5b8ab87c0f704621a5c164570d8fba5a9ab85c02f03d1109632283fd0a7a1092b84c70f286d5c1e0bc81752785239614580ef11c95c161fd8424ae071b043648730ae0315f42bd86d10d8e138cb7fc3e7078d5bf659d8b2d0a8a2d1a3b6c7430cf21db43638632adf719349ce5349aad204049a456f9a89e1eec06182a7801204a214fc2a70c4e0a7a356c6af0d5a1852b7bc5570aa62c7ab7ac5df0e695bce9e186e907121b5c1698030aba318dcae84113822659f429c56f1892e1564299475b85861d6ab77c6392b995bb636d9622add708ec45e56e98cde) (ReplayFast.packedGroup 6 0x5d4e0449752b01311dc2b757ef8cbe3532328c65130055f2e2ec859aaea70204240560d96ae171c5ae54f38e1e0d8cc0448b585a222d29f9c17303694f8e2a995f89a7f08ec18f49658c764fca430c3890755217e32e867e8fc30384a03477f8c762e92389c6692f451ae633797ca891b1704b0643018dde522c1d485c129e612aa11ec2d10df20d4469f84e111c2515c1808881101a63a4430873f0e2608f40b1816702ca0c2436f960930e25d4c17e871f0ba6174424584850d72551c19f85750aee25943bf81970fc2046c0f182ec8917051c42f423d85a20d4469f84e111be4cec19386090e261e0cae686df05a20d4427088df26760c9c11c98e912ca08f411f86132dd61be447094570602220439f9453091a122c3bf83092ea61facbe682fb0ba607da180c04b00920c02389cd3f27c61c4a9e6c6ef096612bc1d393cca7c718e41a884e111be1e0cae647139a7e19ecc74886106a21d7438a8319313e15e437798a102c606640cb97ef024262fc3a2849129ce582cbe285392aea187431886250812101c9f197a501720ddc038836d00620a8c0eb81ff0e261b5ac50c35109c2237c99d82d1064e08e45e284912f8a2b1ac4fc35109c22384c3888812c122f3ac1ec3d7280d5f8625784b30a1e0eaa69fcd3f067e631abe0c1cf2d954f6e32297e09a7f63a41a88d3f27b60d44c6153db91be4cecaf18bdc9a7f34fc9ed53e38dde048cc1e4d3f86a22184c7493e30df234fc46f933b2bc62384377864b30061d7418c896931d6635cc5093fb313e11dcbe058eb8dde218437c871505a21cfc0b18197024660f418486df1efa4b0c2909452b07b59c418b53e3b1d221849f1983d31422b1ac1ed3e331d21be4c7588e111be4cec1a886f905a21cfc5e798d70ae21b74a298ac7090a14842928bbb0aaa4c5a9f1d8e910c20d4437c98ed314260f49f158ed86a21be4c1e98eb86a262b49da53e386a262f459553dba7c64f6aa73d4e72b514f6ec748bc52afe63a45634d3fa76a4f6c33498ad058634fa9f1d8e910c20d4437c983d06a24ed49f18543315a6324c509020b0d715d42bb986ab1871be4c614d3fb07234fac74c86127cd639e312843eb1cb1b74168830903c2578c19e98e3b0fe209ac70c6df2ea5637e39f82390c7a2282b08c6dd2c2163761f784b2b1b7193c23b979587ee0fbcbca9620b02f62f42a49816b1b3048c18b58d785a20c9c451823916e1635611986a0af834fec7b7847d08fe08ccbe0557f82e655fac69c6dd0c821622c68c3e30f21633e1619636b16711dcc5958cd89ce1c449c858cb86be0a82c64c4ff0ad1631e37c86db0c1d218636f8860b18b171c464557f8aa25a7a430c33b0df20d4416886b92afe2204a2b880d06125d4c175871f05fa03f41f184bb10c1630e27093b50cd23512c60c64d1edd62fe5e298711afd62f633485490ecd62ee334854b0ecd62b633598acb1630d7c0db460f85a20d44ba1874d0c1e622ac57c54d316262bac5cc61d0c4a1a6ac5bc7110cee16e2c5ac08301020c5ac59c64f27f50f0638883c109c562c607b856ab15f125c2a685690ad6141424058ad8cd2305ac55c381271a0deac54c66f0b75629eb3385bab14b1784388866f078216dac51c4770ad562861619754b13f0e041bd82c306d962760da81b706be5932c4dc65d0cd22c9ab75c66b2dd562660b780cb0371625e0b68133036d625605a816f0331624e38d867f2fe313b4bf85891816a101421e588f8e22139ac46c15502715536184954cb1175d0ca78460f919a183c9a993a2b11308ecc4155fd8cee57f2c43c2d1064d62163e681c0b1070c7ca0d8750b07319bcc1c5881b0e63b7ac3fc80d05d161f631c874aaa33068ca8c587b845e4e02c3cc081059161de028804f036561d6aaf88d2a4cb0d54932587382ca059c0e15871b07a1382473c23911cd61be0f9882728ae0beac36c5c70df24ecc44097d105e21c720e1c77d038554c646988cd28a6219ca98586b8efa3b7c0e1c7d30383070403081c2b0d3076c13247fda91a1ff49e055e184825782c33c8a3285e23cac32c6731ede0a7c11394bcb0c70d0ca7858398c9660e2c30c23b306d617e39f82392f470fecbd1585d844e081ac2dc1f32fa161660b18320b0af171c2d258558de64ff29a7d34f28e9614e32e9474b0a315ec2fa8fdeb09f18dc158954928d751ac4f1584d85560c0c1bf584b83c2552477482eea7f70b0c9fd5849859e1bccabec3530cd608ecabe58478b120b6438e58458c620a92c21c73b0ae6198cafb58418c9a12d2c1fd35310f960f646f933b2bc560ee3e681c4b073176434d58378cda0fec9e757df87fe5f7ac1ac2c3053d60ce1a2860cb06339e409753a9a7522382c17c1c70efa1f4ac16c66b2dd960ae325934ab05359340dc57bf8ae65efac13c5c52a914f261a293c8aa2f0b3ca8b95ccb04b18dc45058238c8e5d5ac10c197033a026c0c457618ae65d82c0fc2230591601e0e986d68ab705cc2ad56f1ade21894c035387a5a64b6438c92a68ab31564afc455b8ab64e1abf9d33b2fe64caac0ec24b0c655da60aa9768b03719aca78581991ae52322d4c1f30b511ae639d86b8a82719ac9da4499a826126429c5817a69e510aabfc827302d1ae6abf86b928a6507cc0bc8e12c0155fe309957eb02b190cafb581388f64df2c08c1bb036e)) (q (ReplayFast.packedGroup 6 0x4e744f085ff0c2e5b9c2dd8b02aecb121429e89d32eca27e4c9f8b0307721994b7388dd2bbe2782c9fc6750e1a5f72bb2c6db0dee121402a80530cd251d4470885b1102131c38d83b90b822c0cc54948b13d225844f04cb793ae24342ab85550aa227e44ed8cb713b90606bb181812ec95f962ef97e4af3b191cc9f56a180825a8243ac0b110ea14fab66c3e92d9a58e2819d023206608941005787945a28a40184187830e5e7436586d52f0d65f612e80aeadab12f425f919eaa4f0244be7546782ba041c26781389b4b0bd40fc4da3820e549a6bec0552da9350ec5a837699cf0d1436a8332985f0684a2e4b5b82ae59f21bcc37916b52f6e1a293e68f13218c27e43798f120de46d248078cce519a3c4cc2f19ce201c6be94ad1b462f6c11c83410c8e350c33486ab07fe19a439e87890dc61d34c9088d532f71abc450550f8cd61aaa1bcc55706c60de2617cc2f19270d14ba04c2f992630bc6d1834706b64ec61bd8d8d06f94d6e11782c8992736942ab836906f130be6178c930dfe19ac1aa86e317b6366632398629b1b08bcc5a82c89acb14f4a46488f8686588a403d57f16b51e26403878919cd201e4038c2f06aa324a403c3452e822d6a3c4c8df0f062f6c3c4933f1b451e2611c88df2676238c3f8834b26b60b3c19e8d8d064a190c0f081632ff209921bcc8071b32524c3b98771185e1964378870f1926350c6b281f3275a2224447933b0f12206c1bc8ce7068a543a1bcc34f05a24ec445a82fb05560cec1bc597987ce0f22a18c36128615fd616786e331054eb638093ac8a771d14bfa853ab2ef1bec3b359758e0661bacb9d5e332e34cf4c5d58258ae26092437c5710c7e21bca47478b8f160c92356c6ad3179653e2bd85790bf55f66322853d2fb155eeca788cc8ec33c9caa446ab8ec265c4355957ab2e34ed43528760b2df0d04ba4562586a25892cb6c6390e99580637f9600b2d71aac19259698c821b84cb3c53d0ea116e62df85b9071a5af2a33c34f116a07cca33827eb2cb18e4bab58e3859e550c19f86e331c5658e1198316a9bb56fc19983350d861b2c16a861f0c4e0924bb994dd071200c2123c2d3048e0ce29d6c665275965861d09772b1174c849db5745813600c2ba1d74331165d143a6595fa83634fab73c6652dcd5e1ebc38774b2bb17144644c1b8dee0ee43328c1ab2b705f4aab57b98cbe5ee2cacc66f29b965162b89944b0c31cfcc305957880610e2caac6310871654e9488583244d6546a658292b28f651c58148af8b8a22ba659cc5d047a32cab01ccd5047a31fa60dc5c52c05303e60d854b181d30f69ef8c3cb29f4c849ef57b98b965ee2ca6c26501c6097aca5c2172ecd652665e823d18cd651e11e8c8e98c308f463059458c864e7aca1c3730d41558e27684590add258637998552ac658420fdc96103f5225e11c88968c1f0d04307594197de0d44601593f846e4caac9ec23b2fbd64ee1e98470b2730d74a1b59378dfe1d9ac9ac3fd2bed64ce2a487648d671cec33483fb114220a447186b3063d11962e18b54856b0ad42328684b263170c464592f81ee1202c8ec363323964b637f860eb25719cc9bd592986ba1dba349c6930c65649e1b19436b24b19c4af959238d821aec2a798c72be5648633485490ebd32de1ff8cb6b23f0da4c8ec5570ee1644e56f82b1158d576637995d930a94eee9dd93b4af5b1444a7ec6e90e61165e37386710e0e165aa59c3e90791508ea59821b043a1c722cbc64b0bce5ac470785970d32508c3974ce5814e5eb2671c0a10311338609184ac99bf111c8cc4ccf8a3a12dc2b04cc38dde0ea421d95d526c12e5623b843a90430fd44104b03960652b45ca4cb78cd2536a653c6fd27f92e565ca8ce297ff0d8ca1f4b95b22633942ab8b9519c20d8ca964b95b22633942ab98f919861b6c1b193270ee218943648cb7172a329cc8d8533199d2e56c898ce50aae56945ff991d19be18e465b83630ee21b24c7c8cc30dee1ce4a7e8ccf0a8a0ffc7ed85690ad613b423c9811024a2e54264939f10b96476c898ce50ce24c9ac8dc54528fd6466288856eb22f151ca3f5913996e63e466186690a961bf43af88df0f06644ac8ac6f30ebd16663778598b2274cfc5ca59118a0e15a2143c22303aa0a1c10047bfaac651d2007c7bf0fce003ac87c0910181643609d81350e16044273cc1bf1cf2593a394c3ef0086013c077943289971ca426586d6b2170e4c256590985aa0ce2c3fd51f06860784c3f88d2b0331e1cc0c5907890a1514a215905aece1b14a7f590387b60f7c21259018726046c25958ff8a8a52ba9a3c64b307217649a358bf8c9e62fac7ec0fd0f2563ee1fe88a0b04f190cc1358518af261429f7c74727dd0e7e329839ea6f71d149bd571981ba5c6235cc64b0d71539e37794e6b1771bf4c5d53c986b64f22bd8c6392f6155263219548ab3f0fdcacf56f380aa5bcac7cc555319163de04185fea8d3190caa481e128d163d6327869ab1e705243c958f18b8a3642c77c54f292561be168986f116963b62a786170c3a63aeaf986c90a654e9611d93a5116963a62ab95a4b1af154c9fa551daa3a1e526adcd390a8a356ac63c6250a6560163869804b18708e4afb58bf88ee1a7ac50c34f15c1184e435887128a6507c3098324918b0d2c46254fd8a9e53f2c4fc33d17c9) (q (ReplayFast.packedGroup 6 0x8e4c414ecb9e6e2dcc2bc8c2b060e188430c8345180e60fc2e0869b338d3aae61581e116e52f662bd857f044e0812306ccb70d8e15e430c86bf0e5e3dbc6778d9517c65e04c1f43079e6e2f6430683071f09392e06d8e17a8a20302183ccb71eca5b042bd857f060a0c1c78c820504120a649b5936f044e385c79f8ef32cb63e247258eab09f2377c12b80912c0d392e2bc80952c82170c1af8b50860f32dc7b283070af215fc17a8e7d1f0e3b2c043815503d2392a7c3ccb71eca15e42bd857f0afa041c725887903d23e2404585a3078e3e1a765c135034206ac7558ecb1c2e5c1e06d94512cc55b0602880532f09183679b99a10c19591e1848f7a8c1b18ac3698e730c1a5c1c19b4e739ce6627c67854639ce23a4c2d18e84a877188431598ca97b315eccd08da11e6e30b4a1d857b17b215e46c5857f03d6518aa1dc57b0da61834a1d8b029e6f15ec2bf826704123cdcb6081f3068a15ec5468267336a591ab60d6c10af615fc133820922223cdabc2ce7d05ea3c62b60c57b2f0a15e40f98d8b2d8260fc5ec57858af615fc13382091e6d5b062bd857f04ce082479b86c70d7e32dc2e0872f334e099c2bc857b03e6672cc728d8aa8770d045ec5419869e444658181f3180d32de8888fdf3386444431085790c3215ec65b941928761a6c6cd8c9703e63aa4b608ee6a877506465b943b060618ac369857b05560dcc19897851b36325c67597718e06199c1a79770af0b08bcc6c815f062e1b4ca1d862b06e60cc415586bf0c321d5488883030c4215e434c82c700de0fcca168a7f155e25b41a199bca83332dcbc286d3287618ac1b98331045e0aac35f86190eaa63640af83030af25944a0c83172fce3644675833f29062f7abf3c6bf0c3250ec3aa98d92222188434c8f6f058e01bc1f9899d26b15e1665b86bf0c3250ec3aa99c3222218842bc857f0d365e04ce78c33062667140f48ceb067e5b047794cb7a876670c33d8cb7338e671435f86190eaa6724bc24cb78af21afc30c943b0eaa5e1431586d30af65f9c1b98331339a0cfc65b8cdcb39b50ec7c659c99ce63e32bf3d7e7339a0d0c79f543ba2223f7cce199c906de0dd4888943b338e3d7679b8f5d1f39673ebc28da6b39b0ac4bf359c78af215ec6168c330b8630aac6cd1110d8e1afc39698d9338d672e6cf8c9b03e630dace4c6210c560dd41b782a0b38b188431586d30c1a0d641ba82a0b1b3444430c86210d360b1435f86c70e5a1b44ce298d90961671688886190c421a6434d80f7058a3dbcce186d10af615f435f83ed095e4e041e399c4b38f5e047ef58f18aaa368abc0d7810af215ec1bc98f11b353f3e1eb83d51f9d6706ce08fdeb38715ec2bf9632b3833cdc2d18fc0b36b274454781f313395e162bc857b2f09668e7ef8fb10b063c2accfc17f03064f0a888d9c10e5615e42bd9111298a66361fa856ead8366346c856478c561b4ccd155c7993a0cfc62454198af2667a888d9c10e56186435f91112c8e506418a82c7336a670aa0cc6c70da215ec0288055151e13a451e941914ad4446ce085f10e5615ec2bf8233040a5b0488895c7338b15ec02889d1151e2674b1a81f314ae3cbc73884bf1e45571ece083150c42186434f847f0d7e1d4cae351118c421864ce0869f08fe15ec2bf8233040a18ac35f911105420c541b799c2ac8f15e42bd83f52c8d3d761368f5cb3871d54ae359c18af608cc2bc85fb01120c5acdfc7f304c960feaa4983f2bc566f6a4189f8b3770f7c23859b787ee66dacdcc233331166de118994eb34f15e42bd99a717a166d6310861906ea1a7aa1dc6210c3250ea739c3431ce566ce2bc857b04660fc42fd570793362674b835951b2a21c72cd8c227040566be10b821b1dd966b610d80e7057966ae21a83aab35315ec2be84d10791669630c99a4b34f2f8c2e28bd8b34b188434d59a3ae0e0cdabc2d7851b2d667e678999f17ca0cf477959a18c3212d2ccfcd9703c22f92ccec039042e501a6a0c65b0cbe3502ccdc2cf067e0ba2ccccf0b1efe0b8473056c18af615f4b6057818af65e02bf3c5790af65f9abc0d7810b96170c6cf57818af215ecbc08d94b32f19f47ae5483859e1b9411c81e113c6520c174599587de12bacc9c0092e9966462e29850b31f1cc41fb9446b31b07845ef565f821e597acc5c2cd05f5613e11b984eb3130fd4ca759878c3e189c34d59858aa61dc2cc1c5c716b166060a481bca86b0fcca1a5573aae6234aac1c6390d510a06ac18280aae3191c1495471a532493c12b9052a61b1554c0849e1b0ea1d42462c4852ae116ee2f885f301190dae4eb836b00ee13fcb7d89db13c201c402a804f28e2231424089dd0a8a57e21b5c36b13ae16ec48684ff13b61514bdb89dc8b7727841b589d7262e2434bdb85bb13b90dae4fa836b13d2274c0388077261a275c240845d00aa013ccbfd0c9089e4c02986c36b13d2274c4f0807100ee275c22e848126190dae1b589d2abf34c349838447219d0dae02789e113ae01441b589f9268a27749f9890c86d701544eb8053327e4f94afc8b0313b626841dc926f03e624341b58974b22b2c0cbb2c3fb2bd14d4637a9350adcf19a4c8a539d84ee4caa4f0c9e113ba15444864cb78b862c0a4f0c9d7196e150c2ddc4ff0a2227b402a805300ea01dc27689db090a5d944fa94992df6) (ReplayFast.packedGroup 6 0x50c7d880ab094a591c72a80f32fce10341f780430e5250cc02a8e5107a665e270ec5790afe592cabc9460834b03bc0d24bd981de52824acc0ff0f25232e1f18719043e51123ccc2332699112e0288f9c81671b94c2540ab9dc23ec402186d10af215ec2be86bf08960fc41d584af0246103443c80ab2c8e062c05b99913122653c2fc937500a2013c02280530e2a19ec7468e2301663f147818fb91c4e3cbc1e98039088e2562059c8cb1d663ed4a0c8e888157112c368857d1f6215e443c86bf095e048409183f107563b843148619087a663cc42999f01663d4c776815117b202ac1068f1281570fc4c428f53008615ec5ec80ab1e2658d473b804b26aa38747a340b388963ec41f886190af215f41d58629087a1b4435f84af0242048c02180ab1f62010c22583f10af215f41d586d10d7e12bc09188790c3218a421e8ee70f323b84c42999f331e10342bd96351d1a4d547e78f0304ae02ca773d8850af215ec10599af042a083c2fc8ef130263b9a7e7d63d0166095c7368e1d1df502ce9c480b28f33112c7d883f10c3215e42be83ab0c5210f43cc8dee9c3b0f54cca47999f620fc4c428dd910f2374410a998f1dc205447d883f1310a667c2bd93911bd20134a04444b9f62010c36886bf0ade591c25781230242112c055c0512cba04d409c80ab035a5c02225c56f0af215fc22581eb1dc2036c2bd8fb107da58d49aa8fcf1d1a58f4b23998f0f3237d46f78dc71bd2374425f821903cd1e667d89647331e3b8406d85790afa0fb41d5840d01225b743ce87990f22513c9e982670181112e2bd8fb10ade0fb4b1a93550da21afc25781210246591c77085790afe112c7c281eb1c39112e7708fb12c8e0fb436886bf095e15ecb1a93551f9e66840218579332e387422580aab32f3b8407080350af63ec41f6963526aa58f4021804f01e202341059996b34337046f78dc71bd23e1425f848b1b95667e07380e11bb1665e74694069f9f3f3c7dc83e31f793a360a881431d193876cc7963d1c5e389c7058dc11c0238741f1815104320384ccac4bf03cd664604580753121663e01c80351ba14f4e10593d328c1388e0748e22b2f337f47288e55321f111c3eb58fd806e00e471f589180861b442bc86190afa1afc1d584af312204849e158d99d260f5c742448b8202122ac65c233270162861a88306ac830244b2047a58f4a11aac4fd3911f691fae0a098fc8f571fac3d547c98a3e13143e458858af215ecc42571d87aa5c72c42c697288d609e1a08750afcf1b442bc857d0d7e66541d557858af64e42bc0cfdf332e3f22ba2c2f513591e963d2884ead83198cb1156478af215f41f699aaa8db0d4c1834f6580a2043c7b2543b8f766212a0cc4bf1f5944460708fac9f3b041c9e14f8d835a13a27c2c04f1f093e1e2bd857d32f13d962bf857d007a5d1279fc223051e4f4a79bc09301c602ba79ac21d2d313c6604880ae834b0a440d24f0784661caccc44ef781b2643a765c35116053aae07481be9c27053c9c241f584220bd40fa4cb781ce1f5415b4a8d81b6039c7094a758b8a170c1bc475586122e62306c0e703790c1e546860d060e0d3465b875503de3bdc79b8f068eab32dc1838eab1d961d541a683768eab15e4183834d151a3e342be857f0af63aac102807d0eaa18843158ecb054a032c018826703d6183465b816d1e6e15ec2bf820504163b2c5ec8a751eb206447b24eab951a0c1c1a68cb71dee3cdc79a4a8d8afe15e40f5860d060e15ec1048a8d1dce3c641a78eaa951b15fc2bc81eb0c1a0c1c65b82f11de23aac2bd99b50eaa1834183834d0c561b4ca0c81f306722a34ccf4f199e3215ec2bf82090af207ac30683071dce0d147c381e117393c662bd857f04123cfc3068307069a18ac36983311ce6444478c4f8799ba0d3c61547558af20c1c3068f9d16a20d3465b8b0b31423e1c56481e11e6e1d527cec307069a18ac36993349f1b18843158f89809e014c1544f878c4218ac2bd936f2ca20a827b2c7551d763d946fa4f5d8d024ef4cb64f3f8d7e18643a94ef78c4218ac2bc857b17b20a841618ef70be93c1e7bd82f11e691d567788f0705e22f64773460d8af2322c3068b890c863e3479f82ab0c321afc3aa833b068e3e246249549047251b2306c60d17e63cfc64e8b89046e3e1c19d82ab0af632442bc8c8b196e1b1c35f81e113c61fbc43b9767304e17047ae460d9e7e0b0c79f8cb71dee18327c6c57b192215e46458cb70d8e1afc2e085c51ebb1cbc64d4f3f860e0d342bd857f1e7e08247ae8bf29e7f32dc183834d0d8e188431586190d7e0a845ec872f0d361832183c3070d8e32dcbd643078af60c1c64885791916326c2e29851060e3cfc3108619334a1a7ccc4822d1e163e262bc8c8b03c22e2279fc3071e7e3e1e35f86190eaa32747c68343171118362bd8c910af2322ccc88c9a860f0c1c3068f3f86e23e7277bc6c70af215ec35f998f0e5d3b2e2bd857f04460812306cecb1e7e0c1c65b86c70af215fc35f834519ba07ac5ce81e11de23bdc1848f3706be33bc306873117b23b9c17a8e6d02b2220c09d4f85807e15fc2be80a1021200c279fcecb1e6e3cfa7b2c2570126581a79fc3191d9618342bc8ecb17b250ec79f460d996e591c3064f3f959260fc5a84f37996e1b1c30c86bf0b823dbc39797809de7))))) (q (q (q (ReplayFast.packedGroup 6 0xc1c6f485a3070a015c032803b0af215ec04780130efa2d2441f87cb035a0ef41df816b0a8a37c2030c0d700c2388c04c80ab072618a430c84390171018606d8e3100c211a4027803d01324f0c0b6940c80c3013c01e8099278611a479f88570afe15e4abc805701ae1b4c08c80d104ce22e4546830707360184785439b81f602ac31486d10af6399c7368e711d0a518c0e583852b7a2c0c29c88790fc90c1e2bd857d2dfd01860558a8d0b06026406b80d108d25034027803d27863cfc36386d10da615e42bd86bf08965b4c099853b2ffe3e1c18380611cb2390c7288d230b4635c2030c0ab0b06013c01e8099278603ec030806501ae02e420695ad073602aa546c46910ae3f7a066c1ab0522033243cc0ab007615e42bd81cb0b061de40b38d7090af0fd4c4241198132035c08c80d087770e141dd411988d20264027803d27861b44369812502320a44a1d80fb08d23cfc027806101ae58fc09484b71f0e215c17b82f51f263d9cb3d822f02b650d47cb485781f63c7479182f32cf63c5c797822f2db11ca6bed812888d3667c546804f007a02649e180ab07261b4435f812109650816773958a81573b843948149006e11a47d880ab094a5f9c20682052c8e667c43c88571bba1f3c3e8843d1bb23cd46f44ddd9dc23ec4102964708d2667c6fe48799dc23ec4102964708d2667c39481491c4e382cb538ee11f6202ac2528469333e1ca4bf3840d087a377417088791ba1382e7708fb101561294102964708d2667c39481492fce10347054e279dc23ec405584a5040a591c234999f0e520524bf3840d1e0e382e6fa87adad4e10f67f087b1332602c2102c4691f6202ac25297e70c52186421e87ad1c1608147138fc71eb238d410d8f7a9c4f08142348e2f1c4e087c10e8f3c9c5f3ec42bd83e107ae627a713c7ad0e525a1c77042058c32382c3d68fb101561294bf38629087a389c1028e2f1c6b38d402683d31c710816234857b0afe082c102964a9c733b84394814912b21fac75d8f651d2538be7138e3907a60134055815f0c3211a470587ad1f621294bf38629087a3b843948149081a0fbc02180b726fa38744ac87eb1c5e3a947b28e769c73389c055815f0c3211a470587ad1f621294bf38629087a3b843948149081a0fbc021857b1c6a02dc9be96491c5e13fc9aa8f469c6b1ca47d880ab07de3b847de99a91c7138be01b83e10cfa11c442987b32d09389e055815f0c3211a47058fb1094a5f9c314843d07de010c2bd8f4d1f8e087405b937d1e56012c71383d71f6a13fc9aa4e279dc23ec405584a50f5a1864bf38629087a1ca40a489590fd63acc7b28e889c1702ac7d88e0b0e5666ca705c7ad1f6202ac1f785790af6389c2fa85f90a02082c11693551c5e3b84394968707a6382a717c7291ee20b8477f4e2788d2188430c869e9c171ca477d82e11ed937f6cc087288f5b11a477080e901ce3d32394cfb10156129473044699f6202ac25297e707de010c314861908d210f407b98850f5a397442b8e510e52087c1098e492d56390a394cee10f5a3ec405584a50e5239240a784691b86038401a83ef0c325f9c314843d310a3974026983c8e533b842348fb1015612943d68dc301c200d41f786192fce18a421e98851cba03dc20680430e5250cc6fe8051008a0154b6e8e351ca21e740a1959c8f5b3ec405584691dc21eb407080db1b821ca4b288ddd05c237423d6c7ad1c023b823d6cfb108d215ec7178e270f5a4e446f447ad9c5e389c7058ee102923ec405583ef0c321294bf3862908d210f4c42840d00861eb4058808f000600243c996b51c7e0144cd493c3021e3ac271fc57b27226362717cfb101560fbc30c84a52fce18a4234843d310a103477080431bea1eb4b6e8ebb1c5e013cb2f8e39ad6a3a4a713c04d1dc2052430c8fb101561294bf3862908d210f407b840d07de010c1eb8e0b0fd61e4c00480b11b8e59440288dd128660b846ee4e0b8c323ec405584a52fce18a4234843d01ee0fbc021821f0432084c7058ddd2d563752705cfb101560fbc30c84a52fce18a4234843d310a1034b6e965128c23cfc7054e0182924e2242bd7851f611eb6070958b2aa65ada234c57f0af255e47d8964701561294770846901d2388c72a8eff0e520b847b844699c4e063c7d8964701561294bf3840d1dc2380472a8e391c7e37f474f87ad289e215c3e681bf00d211a4bc284471ca13a7e7d880ab094a15eca6693911ca138fe2bf85792af23ec405584a51c0238fcb238e551c4e063cc7e83ef1dc2010c36886d3009e026479f87292786390c7248119009608340a799a91ca20f4cadc4e019f623b840218e01009e02649e180fb2ea138067d896471dc2380473e857f0af255e47d880ab094a03cc02183ef2866389c0c78e9e9cfb03fcba84e019dc2052402880551e265ad47d880ab094a5f9c2068ee11d0a38041e9990e9c4f03cc2bf85792af23ec4b2380ab07de3b840218e271dda1ca4a198e2300a23d4c73682e51cf93d4eb5a8ee09e273b8471196b51d113c0e1e994049de30f5ca024eed9f6202ac2bf85792af21294b2d4ee78f623a363e781c09c4f3ec405584a50afe15e4abc98fd01e6591c1f78ee1008639540748e2700a20564cd49433011a3944724820b009a0f4cbf14e279f6202ac252857f0af255e471a965b1dc2) (ReplayFast.packedGroup 6 0x2a3250ec5c110bd2866373859c93b3158c21d49d591c6226442f49cd8fe2278a307c6ff0c1d167e02080430ca6167a340c65d0d0126be37094ae934f0d141be4957808629e47aa8a908fd701243f5483f907e290a4a4c03f007a0672127d215049d2516374953891634f044d347cb8cba18e4b11434986960672127c9cd069252b412788b1129227c2127c9450f96093c1a488b1267e233499086ef0dd6273439d89570cd20fec9e089d9148608e419f886e92af27344ea823d134d22c612786c33065093e1a486df295a22c41a48def14ca25345268485139a093c379873b00f601f44e28879062e638416688c11efa3cc24a4c23d138922c6127894506921f2c36d8949267e093c6f789cd06921bcc469888111621c724a4c9cd0db61bcc01f80431aca3744469424f929a37bc3e589450c9227341a486f30e76010402185c12e72252436d89571472296451f82c30ae2654c50e87c50cd24f04b1188e3049e5e8a4abc9cd268a14f44628a189293010c02085c12e722534a568349003601fc53c89490b8a19cc6e583c5135e16da4a6c03f008612c624784ff0961252653c85cb15212516a5689cd06921bcc01f801b008601fc4a686731b86259c4a886db128a12b44d786eb09da25241e293c1183637549988956929b52b43e589cd1bd61bbc4b38def185225326f7c03f008612442594deb939a0d24379895b12a2172c6ea89450dd64f044a44de9892215442994c29a68a2512500c547295d0d263e589cd007e010c3758a49069229cc32886ef1b862a6c2598379092219744fd8a6086931bac52487cb139a00fc01e80430ae219045008a9b0dda5bec61484b306f22984241865d07fa3a3c2a3947511be21a4297816312be066c11c834913d528063e58641139a1b844af86eb14921bf451786690a96223a4fdc3fd0a7a536a3e5c9cd007e00f4020804300fa01fc4fd8a0b26821f2c53949fb939a010402189fb1bd2280c32897390dde370c50785c114121b6c32e87bf8de600fc02184ad0dd612cc27689ff09221c6c3df8a009bd31d7403d8079007e00f4019801b0082010c03e807f268212b421d87410dd6158c2ff8a7114860f1441f9059241e4c6c8a492f9260e052407085d32d1927ee4e6803f007a0104021807d00fe16044fd87cb895a10ec3a086eb0ac617fcad487c5284e4c6a3e2c75d0f8a1f2a4fdc9cd0de6378c27684ff13f622fc466961114125bec4a1933f141d27ee4ff89cd26424f044fd4de3807e010c2564ddf86120b341744ddd807a010c82d92fb08324c3a6ecc1e13209375636e803f008623846e8c8810e3613b42564dcb80fa01fc2fd98c115111c8e39193369b8f19a4b114dc18b8e29b251cca5d0b962962510c6db05ca0b84ca849cd808201f403f8a21242a2a8c6e08a9514fa273450993410bfe00fc01e80430dd612b421d85632b5229a43e2931a939b52b45108dc1152a48545518aab0db629f451c8a691aca234c44089cc94fb01ec03c8041008601f403f85c10b965ce453f49cd9442485455198e1139928e65108dc1242a00fc021849114721bbc2594a3995462aac36d8a951b8e61f446a88990c7629f4bdc8a389b8f12442068a95154601e401f803d008601f403f84b30dde29f42ff8a390902172c22e92f1083e41426e0ca211b821d045094dc194423704b7d8aaa9b8328846e08a690a7a288490a8aa31b8629f436e896b139a0b34184987e9b87010402186ef0c96167a6e0ca21126b1244be289349853124401f80430dda12ca546c57128a9096612c92248e9f18e43a74a21935e4d72295c6450a5526be01f804311731aec36484b2916326bc1848a6090f327141848a9a90c3191c779485793fe151c50047ed8ae24f3c3f689e2907f29fc2a58a208fcb552419e946a8f9728fc2a58a1c8f8b1f2c2a387c48f97294c2a48a188f8b151451c46eb807e010c27f84ac8ca31bac328477580a6013c31886250551160e48d854b122914eeb6e84472fa911a6077981e889703c49c143e581de0b221dec0f109010e6e1f2886086cb05fc16a8364867300d40239642856f09bc15b43378172065218dc0df2db5046624f84a70dad03362e5865d0c7e1bcc9fe88e32dda5764793960e80c302ac1c986d10d7e12ca02bc3e9078d004e03280ab01c2036c23480611bd6370442b8f3f1bea37541838de9070a168c0098dc700ae372c08080cd077e1f14b1f40cd860e37a426284bf1be2158c6f7405781560c1c6f483851f0a5c946e18df1098a5b24458401381c201842348deb10ae37d406d8dc11e7e37541838de90b46015c027965f0025015e05585790af601040668a6c80270184070846901b6370479f8dd51bd6215c6fa83071bd2168c02780ab0d8e1b4431586d30af215ec6e58013007e055402b8ddf066e2c0c18d8de3052206acb51972d09c650d41148b49019b160c6e84057802600fc225806101c211a406d8dc11e7e37546f588571bea0c1c6f485a3015659446e8858306e21b1c310862b0da615e42bd8de306722c0c5a481ad01961dd4a368c28802703840308dcb08d2036c6e08f3f1baa37ac42b8df5060e37a42d180d701561b1c310862b0da615e42bd96511ba2160c00980cd1bc60ce45818b49035a1dd4c508c8280270184070846901b6370479f8dd51ba2072c0558deb10ae37d42c18dc301fe)) (q (ReplayFast.packedGroup 6 0x485437584ad1546294c2768a7d0dee1c6a2c5c03300222a54a568aab0c721b8c01f803d10ae1d32296c34f2ead09ce17091c680df093c00c801b00fe01bcba3407b890a14b2008d21512920d140088949067609cc03d824f132627ac53988b5285e293203dc033049e01ec03c807d00fe0c2437c8dc3130e277c1a7986f14da29fc3869927123d09ce6e189b2802300441398671264e241a139c0110b16252419d803313ee25ac139893514d109ce11d94ad00662aac31f87390e82284c29e9969072a09ccbfa458b849e25ba008c6e512920cec127801900fa0b34100801113260c242c594691275162e019824f133617042e297b31315004603e807b062e0b34372858112920ceca56880711ee2a6c4f5863f047622d41a797f512be20a4413865103c23c9c3f8880d0b160bbcc718265329a0f740a5830500221e4a403d4ad0066201c55589f70c7e248cbab48078df20c24a56880713e20d3cc378a890e1a649c497480786120104a40863f049e23fcbab89408fe707848b7427391aa09cc4e647ef86124a9a3e2d289205e096c91347bf8476201a355c3c91b811956372953c8ca329cc4f5983f12bd167e446841383e64eb21e4c5cb0b8a2a02037d4fb0aa60f12019c03327ce0d2c019c06f082600cc1278079008201f4164922680df01bc0198a910d560f22209c06f00662a441e486ab00de259c32a806f00662a441e4866b0e76093c03c803d008601f411b863d03c20b2453c9291205e3d6c37386510b3e22ac50784132655195603783c9007a2a6c37987bf205e259c12d865525111efe019824f00f201f416446ab8562259a328c0410086600c2ce86352ed517fe20e928c80670f2403780330bfe194490a8a9b0de61956355834513e11946019806f0bfe194433d80410caa51dc4ab4655806601bc328865503c2370c53c465580de00cc2ff807b008201f418b8879245117fe0198651067601bc2ff40338066194401e86550f7e095c1a5903c8f7f1944019865500820d2c91e4655807a01049ee403380660cecc20806f00660cec32885ff867a27c42ff892e80670f2432882370cf601bcb7d803312ae29e4521865515111aae167957c8cab01bc54d86f30cd6271443c8355059a5dba019c06f2df623ec1e48651046e00fc01e8033008207844f187ef10ee4cdcaa483dd0caa489c886901f06ea48cc8e9814b043e1f8232ac0412479194603796fb12cd0f2612783c9131e01bc4cb9841049e01bc1a589968793093c03789970ca2261c1e481e112750f261e4806f049e265c01f803d0082010c355833b0caa25dc3df8fed2206107c88447bf849e19444c386e505be575c90a89928d57093c0378997049e00f402080430696195480a923712ee107c91c460f867e066a2ffc03f007a05c40c943b58de653c20cdc353076901be037867b007e00f4019801b0082010c03e807f0336183c4a68def095a48543e286ab268210ec2ff8563241e0f1498d925120b2452497c8149260e0864070968c8d5700fc02184ad09da066c3078def129a1f1490a806f0cba010450586db0f7e25842e097391405183e37786e900de00fc02184ad0dd613b441f88cd0c1e4c84355419b80de066c3f9883f8db22994cb647f3833601bc32e803f007a37bc3f989fb107e65b442bc33b033920fe36d921514c11fce6f7894d147e1b8c6b2419b919a4c8401f8043242a066c37784ad0dd613b430786ab94924f04517460f919a4c84469888100de1d7403d807900fa01fc37998552c2220fa20ac15303cd066e466932100de1974127894d1bde066c4fd897f27be26aa0cdc8cd2642093c4c18a3f27be22c2037c19b00de1bac522406f849e066c4c7866b00de1cec4fd8a5d1bde1bbc5148a7107f64f044ad994511c50e561a186450ae207841ca93370822547c46a87f10c1e2282208c411083e66fc30a43958686191443e888510ee4f3c3f988d304ca1054a8f419b9b861b8c037824f072a1aac0cd8983268a25ea0cdc03f007a05f41a2819a8d571aac4a88a65291e233499093df127d1aae355933f119a4c849ef89b28d570d0c11b866b00de1ceca47886f11aa3c9c3558413266d1aaea4788d50fe201bc11b864503c209921cac06f0c8a0e5442b89410d56277a42bc33f116d1aae2b8866b0c8a1cec11b933f11aa3c9c3f888a10686078499b860f882609921cac06f0c8a093c01988ef1276261c4b983c906864cfc0f082390c1e0b3c46a88d31e4e1fc44068881266e552412f994d33360bbc1ca821f0296508c40f43c9849e00fc02186f30dfa264cb37897e80df01bc1e487411285130633797e4879301bc4ad43b58476543a174c3410d5501be323824f10ae1bfc037898f06aa19ac371986280df01f4127801904021d2403d803f007a005c00d8041008601fc17494791eaa01bc327897714062814b3783550cd60d0c0f081f3027227fc1e4901322d643f42609219060a0ed4ad991c485d3093c02080430dc6243c99f82cd06120d0c46988cd101a220499082e931c24f7c0f085c12e72261a487c7411415215e4d189bd0686191c39d824f1b861d0450589771406378c335823709fe5bb4437890f10ae0fe46f449a3937a1d24037864f1345299619d89489487192c5214a5986a6550a526c0410086192c2cd8a430b8223cc5414a438082010cbe54a39859a) (q (ReplayFast.packedGroup 6 0x3112054c0a908152536c70894d117d26ae9d693c53175268e00883f32841266e0a28128932f03bc6a144cb8e16132a497c04d125d23be32388ee91630bdc45842b781ba0ada21ec0e108790e5639c839484f30b3c13c499381c25d3a4c7c04d2e39262e39c979c90df1ce443749878c6e5ee24c1c6dd183525fe39e993c8167190c059407f809a01fa210c45d08410c6e023831a8fcb08e43f2497b867a520a4bbc647304d16e631285b892e70d3ccba43bb87a20eea234c28f08d125be06d966292d71c3ccc2418786d2061a47fc48f11fd259e39e953092bf1becc21495b8e065072389c73b0e25255e372946892a31cf4bef494d8dbe57ba4a4c6df2a8d250e36e95d6928300ecb46493f8d8257b249dc3892d7d24d631d97c880335144b40400d843659aa003c419000e1e740588003001a0062497c0e91e0518263c1933b059e5734304831e924f55eca4647618ec2238a491c7112fb9247ec2a925d250d244e24785010c5d243e07e81412b41242e35d86c109d1241e8059203083247ea481c9a92dd625f247fc05500a2140438584e891f705440a7871e91ef2b0455c83b9157523be11c834132d61d3245bc1af026d22c6136820f001d222e2679514910b05440e3487f82ae04d409d84df022121e62f1939890eb00449ac48218022208203fc3d700fd215e06d8e7c907f40e482d871920a9201e11281d705ae505c10047ed891e1c2c7a44785810a020c2fe47418dee197c1dc85c70dd71694355c88b08a119462a58b2e8c5f1ba4257459b81c25ada2c5c3d907c24bb2229c037006a3faa210c3fb0cbe11421e4c87f11910b9e38586e91eed0b6e19e8239059e0784372864311aa234c4668f270fe220349a9933704be6534ccd82ef064a0f7410d814b12b109a616683090ca9093e0d094c880ff00e4aac407d84860a8203cd08723aa09bc8ec406fa3ce421c22391e48087192c2f3972a80830044028862e807f0bccb27403d8bc21a62019c0112f1a0df200cc03b08320f640364017916a506c9944015817e4342008c269006652b4127803f0082005c03794290022006403c8015132e25dc4c58639007a264c37a914b1442494a00cc04100861674bae859a802b004400c807d049e00cc0379429040602fc00a4011806601bca1480110032010c03e807f0bf217f4baf86172fd502fe973827b24f101e6019806f2852005c13480110d5601e401e8a830b8629ca01ec06f007a00ca03cca050b86280a00ac06f002a01e412780d12176006403e824f006601bca148203002a01e4068803f0082428484d906b04da0b9417090a9216a0dd4858406f806652b41b1892f00660d741b1890b002e18e405f852d00dd02fe0198363017d09e637182e6817f093c481406f80660d8c4834017802201bc00b89bc80df0044037827914e200cc2e080bf07920de41348a09007b00f4021975f0037185cc734017849e00444c7803300de170405f8a8103e61c0ca568a9104f229c431f87390032005400b801b2f0e0d341ae89e704761e14aa140bf849e006403e82012f6501be00894ad152209e4538863f0ae2006400a801700365e1c127898f006601f403f806f078e17e4540842106f202fc52294f3124d02fe37a86e30e7209a400a8079049e034401f803d008223241dc8889111a413489f90c524921e0c16d82e5017e02f444f8751090a21d2210c01100661c1cc8e892685cf0cfcc44427984d200445048041268109a61348011145201e403f840d090200cc03e806f144a09e451785fd0b8e377213cc0330e0e6474489426980f201fc008840d0902093c01e804100fa09a44c7845d059251c449d426984d2192411b842107f600cc00894ad04f211745488739267e2354be194fb150109e603c8011049e01f4164807f081a120400a80d1007a0b9c158827904ae19447f342e78c9208dc03c8011049e01f4164866d07f601fc2068481295a00fc0208f4f223a48847a582e705ca4cacbd188ab11aa1a143a68a90884301e4008824f00fa0b2433683fb00fe1034240803f0082010c2a186eb08a6194413482370b163d3c946911d24423d2c17297a311aa1082134c011295a256c13489668dd700cc00894ad08ba2a444ad86e30686154c2a78a4531fe2972210c04100f201fc008840d0902488401f911d05ce3d2c7a794ad0086108420f87ed265622ac3a88a9114f21a0c2e097388b1700cc008804104e20ac412b858b124d1946127803f007a00640208fef203240a4170826f2065114e03c8011049e01f4164866d07f601fc2068481002a0344a56803f007a010402190bf1fce42648338453214e1154210825705ca0b9c423953712cd09e600894ad1522191437187390cda01e403f840d090200cc00a824f01a200f402080431dfa490c84c9019083e249ca4688d5119a4f6cc30827913ce0da491f458b86c648fa134c45d0c7601e403f8011081a120401f804100861ce437182690e9a1d2c2c5841f24860b9489a458b807e00f40208fef05ca4062229c03d008642fc20f8fe684d3117431d866d07f601e403f8011081a12040198015049e034400c807d11aa233442588990d0a19fc2e0858b08a638841d69837300a09a4101909e8b17117431d824f003201f4135826f306e080479440338066004454a858b11a62204a56803315561b8c019803f0086) (ReplayFast.packedGroup 6 0x2941514f8781ba422a7c2c5fd327e02327bdc4352d053dde01281389ee313342594f6d82ae04e2671c1a719c522c60a188b09ecf011c83b4f6581ba038c7f144b3acce0f141c784b29eb30f8c9814f53829a05048b14f4f8286054486e4ef1809a3bc27a6c10f02713d2e0d093e09e93137409e4f478dce4d2a79fcf6f0586017279ecf1d0f3901b601d806c9e6b32cc6974beb86a20d4c5f54f2f9e5e4a0410a92309e5f085c10d92229e573cac797821d041e4982797cf2b24aa084c9414f2b8422087c10d9258839f073c9c64f29ab3602e2791c14f33393c7610f97e89e2f088c1004f13aa3600c2785c71109d12f2e18481f3179528a6199833514521b2c31397dc929b15cc2e3894c9e070b3c19e87e5309a255a005c26f00153bfe223846e945f116477f8a2f25d53bfe20e841720813bf60a587929df73bec77e9057082e412277ec419083a4bda77dd2f320a6107c9854ef3a156111c94a4449abf2112422290c69ddb3fa4223904e937b41b42239140800f0f6400347c58f8a4f744de4e5da25641b487390df222e051472e439d873a00c2774d7d716052f26079935a91a32f2423e847f11a221d4162837e85d308e41744ebba6a64c8416883512c010b6e46a8f2705b65522437c3ff0cbe21ba759c6310c4e153cc754011809e0042758c1d103c93a962c9970b2d053a7e078804f02be2082749c0f70d2e0fd42404e8f81fa58fa744c7392a2d3a16af4867d14d13946578830906f1021e04398789c1f15c4167873f0e025e647074abf804e39424efc9df157d39de8fc841f201139c60a5814f21a539b699e97489ccf1bfc37d86fd18dd2afe55f8b9c9cc303bc0464e5d85ea4d2272cc5932be13956077837e9ca3009416b4e4980a6089c0464e43829e003271fc1d303d52dfe1678b7e9c7308e4c43432784720c9a608c6610cbe196c6084259a076096412a825b2059096612c901a8e470cf43914e358caa3ba499b4e31810a022c1644dc1a35e46fc33e91c297a3187c30b8f88957f2da41aa8b7493bf277c55f4bcf807600e401a9016979b58bc0f682bf05412f2e37f82fa977f170cc1f4bab8e0e50fc1b787308e470b3cc1f95e30b8220a441387351e4e20341818722974300a4017824a972706d4c5880d096ff0b3461f4b6b859a31225b3c297242e18ca55fcb89069e2dca4efc35306a22d9a4a9c87506fd1d661a6837c868f1d645c9834706b62afa3acd4ad179e2dac5e8860516fd1026203840900610d1e1a394ad179d0d1e5bf8b6b17a20d1c5c98605867e1b8cc9643478c0a2dac5e883471796277c5e7953b177e1d643548baa8eb3254c29e8ba1068a37041bd460596fe2dac5e88bcd047a2e4c4a98759177e181455f49df92a627c23accbcd16fe2dac5e8823d17260d1c5e789530eb22e841a2837d06f608bc55f83452792625418b851313bd38be2aa85688eb32dac5e8934517550d1e1a387589797254c288856f179311fc23e88750e6a1a5c1bf47b7839608340f187b729c92dae5b58557157d2dae5bf8b6b179a2f24a964b6b96d64f945e4c363157d2daea498b6b29f62f245e585c730b6223446398e09c4f19d4c944e238dae12ac1c980aa9c4357944364e0f8b8655220bfc2d502fe0cca2d4c6670b51382e18486f90e3d28a69f88a289bfb29d4aed95d09beb0d3c13c4df1859e2a326f7d8dd095d37ae13696069bd3095cb2a4de3835e368a6eec0e12ce9375632686710d3122c64588e029ba300d40719404881f18ec44c840f114122762b983b91139182619f86088e5304040b5400f843e652a005c20f001e1ea4060800900161ca26e5c0d928a23bda6e1c3532ac137062888a5c9afb1bfc38585011106123c17383030b820bf409293429a87090c1ac82a499870d641bd4c298e12176c373872e850b1c242f282849837198ccbb4aab87fa359429e939a95470884be94a9bad1602e254ac2b12f252a4639e98fa95130bd4b3a4a87807200dc8844a838bce1a62540c70b0a0e383a215c645085529fe929924b0b46486a53ec6e90a221c1c3984a7987da29ce07a848094e33ff482a84bf209d29b61f68480936f00ec4db92ca94d323249e293c094cb03cc1644a618c4a525a4d5c355135518161ad8604885700d401d83fd0a7a10aa52ec315062628242b7495592aa52b454349b7806a00ec01b9045032244da4aac9550dc626da4aac34312a926de52e803911a6203401b82ef059a26da52ed33f12a9294e383991c949b153cad44a4982fa1f0a522c27112dd290e1038209011600bc1e34a3f8e020ee4332854507fe12149d78450945f4bf420c904a80230044a1a4a29802253722ddc0110b7528960088d7c830300440c04a218022330a2cbc0110b2d1a8e00886a2942700449e64a0f802252e224cc01109310f0e00883c28c0b00443024a0b80225e32504c01126c105de0088176940b004498e4a03802251224ffc011286527ee008973293ef0044b7949f1802253aa4f5c01126ad17be00885ee8583004416049e780224c8a411c01110451466008851891a3004446849e3802250b24efc01126711006008840089d7004427549cd80224df2018c01100610236008808c8bff27342ff929708324a3a2ffc41f0bfd27368159029082e409a4d5c1f313552716107821b24bd26f681e8257247926ceca0835506a6)))) (q (q (ReplayFast.packedGroup 6 0x5ecca59978306e23f9481581c10f9a1f3c3f187b10dda3dc483b9113228a44bc83396cf22751bb60e087cf0f62410c809438d8a220e3437694990cf6158c2ab850f09665454a719715032a5604232914f229603f48d0438d8cf614442b1838d0d761b243b48def0aae459c8b2958103290e362ab95152aae4d742ab81952b02143c28985110e8619ec8b291670ed60dbc1c687939ece459403087430cf63ed48ab85bf2e8e3924aee81d701ae56643c981c10f9a1f3ca2787b11fe6410c80d91468f273f948b490fb23de47dc07e821b0f25455e2fe8fe7044e455a8b3d42929820dfa8b2cdc1223a3f1473e8fb522b7452c33e9146a2af3f948a88fc5037e44a43e78e5d0f62410a8a8d0fb23de0b848e9514f8cf617d488e8fc508ca5d448a5514d8dc652ba82bc14320ae385c86651499636450e57c9757159d44fe985929d0cfa4c6289bc36306fd44d6a05816aa14f49348539142a26708b4a765043a9ca410a894d207233246fc9388a89257944769b991e0a207051488151198342553a887c09b0171442e9a093ed2c5e16e221cd6670752538a1c6c06109665aa43778029005e0e3432b981c880318643148438873b1864314843e872310041ce83909e2758b40bf8f12a213041cc464c6f8dee1be437a8c6ea2070bd40054f6780923d9a85ac58b216a501a801cf2b20061e42807c03b006a403a880c1591e9943fe0af8316a1fb053c4a050f986c606da804c5cb0b8e34227f2cfe5201143b61f483caa1d7105c4a050e7847259120f5c1d103d5350632e8d4090df08e41a0886ea1b35a5cb4481889313436496f40a3819e009c0518988a1bb19e4a5e50d9a5760bcc8cb507b893e048483d438f871e415286bc49d20aa0eaa86ac33f1605431655a833f158d42fe5f0833f173142ee58390b9867a2b121c8c03109d60e4285ac3dd07ae4ba2858c149029e4492854d293253d429e17092b8a137426c8794273a1d609cc8ec4b8d867e0d0c5c650a1a23a49fc17092208eff18e431e877ea13f18e4b0b9098a137479c17091ce92b305244ac50998dc665b240ec14f103941c601390709fcf0fdca0140eb9fce03aa846d2ff07a24bc2827c0d729423f8a7b3c04d1ecd406e7f281bd0f9e1ec4a72904f043608548805009a036434c0a290ec807f00fc80491849ee3422c01f91848f3f128c1f784a51ee110f63cf843ca04f41ac0a1814f22fe19f48c4500fa01e409a845d4e520130b848b84fe781ce3f9a075cfe701d6038c8044fed806e00e401a8feca10b00a4bd7507baf6658ec9b8446588ca2d342e38b48a0f3069cac047e595de2b8c5598aed0b861f9283bd0772552463c17a9268a0ef41dc8c282f122f541de17982f724bd41d65948afb16462ae42e587e488cb172c232507381e65e94013940f1c62021c118859ca0e300ac0c4462b8c4e18ac54d506f8c3e6552835c143029e461282cc0952f9d41562be9472a08f562ca7291569f0b01d4c9f90471f0a522a826d01b2099413e2368fe5037e1f3c3e987b1125e413c02494e52db644ca827cfe5037e1f3c3d8904321b140060249000a09b1e4c3f580ff2299412e07497ec8b1703a40df87d10fa61e44497858aa00b00ec0749004a0070124801498396322c545898983161d411e492891b125624544c189208397443c88c90ff039643527e2c0e71f890cbe1a2832f032d3e1e7c38fc4a087562c8a882e1229d00fea7287af0f621eec3e781bd01d2036c01f4fe582923f9281bc143306206f23ded1610f7a43ca819c215043647227c3c0eb1f0d08c61188f84a03b00bc1e24e1781224e1470b87cf05625502807d0470cfa410a805c0a7006140161ec9406957f2afc0c45003809a012c8bc50018096011c8394ff9aca208a4c0381e49feb01248194f3d80a6088c0464e1faab64002229c453225208648804453842e087c885443d887a43dc229905d21a63fac876900b21f110f606f80e920b90c1618283e108be10f417090372a4e42c221ed01d2a4e426a182c43d060a5a948c4821922d90c1610b821f060a1ef48ba443d806e1fac21e82e1230e41d47fc96e1008e387a21ec7eb006e3fd48389173083a011c21e878c8f3f11647f18f3d29ca1ed43cf900f200647ac80296e1210d403e905908d2dc2403a79ec4591fc63cf48375049808e41ea822d295208312dcb33503bacfa46ba819c04720dd40ae87d916923ae40648fa502981225a027e3c0e91f8d406e0a5814902824572730c04f1cc107d6b4480b88397072c0fa501985ee1ef280bd017261e0f5c980501787c20f4c984500387c2087c3f54fe79fce038407490289fcf400c07291dc8d131a2484280d920053f8e7f3901701ca037c7f15017a01203648454fe781c203a406d8fe6a02b147c29f501381d239764de8e5c9fe7456c8cc907d299a465279ec047006e3fcc8b3916522ba5b840a58f3c807f42bc83c803f2171402eb7083e10092051410f8e1e9fdf050c6e54fe5829e050c86b4fcfaa0a59327e3c0db21913f16ab59567214d1a2607080db1fc91a1e34486010d0d3d7631c86db1eb93ee694a912123025a749504e679cce1d9a7dad0ab23c2448442b91ae9f63197442f8e6727753e761f883890736176c1e34f978c7218f44b44f93a91e1b84ab74f89a8521dbc2fa86172ee939c60a28e709ea705247a940a5848a) (q (ReplayFast.packedGroup 6 0x569433d83630ee21aec3648def072244041b4d81106d206ea1c8c1b9077a15aa1b4c0f10ad50d261b4991f06631dcc365954a85670acc937432d9eca1a2208ad057233902fe0a4814f225500fe05f803f0316045401f84a513b1045605f803f031602fc01f8109022a069ca5b854f19c6063446141158a9e00fc252867b0a22158c08a857f0af615e431086c72c620d243b79781114e10e4b289780822b19ec28881150e1a1da44ac81150e1a43b43b486cb007e129c25285110ac602fc3d1853b0aae0cc42ce832c86634dbc19694a50c3e0cc483881e5281e08ac1c84117862e0dea08ac03f093e129c252867b0a2202fc3a186d70aae143c08b81151f11045e05f803f093e1d0c253818d0aae4f9c252867b0b16167421e86570ed6045a21ec03f094e12942ce85110ac6155ca1490ed065b3bec21e4115865a04522c5c0bf007e129c24f84a50ac61e8c3a186d7209e58bc0e98ff903ca4004bd9911d201e082c11590ed204e162a2c7c41d082e401a29dc0bf031a00fa21ccefb3346670468441178dae0cb4672403f817e00fc83c867b017e144429d8557007e018421c879328521c3408b818f0a9e0d74c10411787ee1d0c01681170dde0f141a44439817e00fc04d97a50a2202fc01f809b0172063c04184388b1b08bc87f453b8b1a522c28785130ac6155c05f803f0a221e8c29d80f31e7a5ecc229458d8ac602fc01f809b0f465e9429dc983223a1bb4b5a8f7088a7119486892112342452c06d96b4887343fc1c0403f8a2202fc33d803f087214ec3c994290f260fdcb9281a70876114c24e9667065a538c2c793708a7702fc21c9725007e103428887a329422f6404180d721fe3fcc7f2911d0f5a1bb221cc03f0a2202fc33d855708721e4ca14819d0652158c229c7930e1a19d42bd87430876114cb33834888a710ec329858f2ffa339221cc5630a2200fc2068557087210ecb339805087b3f8c80b8465261e416c868853b261110e6a45803e872344747f98f2b006a27ea1a4c3f72e2900fe1a480bf0a2200fc2ab94a1296e020c1b090ff1ca900fe030850f0a26067405f83910a9e155c84296a90cf614442b187a30e8600fcb8a8abf0dde0d343b4876b06c233942c69012860b53948459184807f41c46e0837106ea503c01f843d0f7900fe7f28f671fc63fb421c8453060a00fa2caceb10b2a18ca6e0cfe3223a03e486c820b202e5a1c37647bda3e644743de916106ea0bcc8f34abfa85225661fb93ff22cd23de808920d083a481a21cd01712b10e461a2819c871b036c0708fe885670bd48ca42a9a516460492d9019224108c60c7837a822b045455f400ba3c2423c33e91690016475a05fc67b017e155c2b182b302ba0aa43b4876b0a220e341fb8793087264fc21d8231032202dcc658380871b129421d87430802129c24f86d7016e02d40c8810d0a1e5da40ae838d325241ea1c6d48b1c7e10ecac0867b21da119447b82ab1e7a0e3403a820b045e0e4416987e50cfa4bec01d89fa91ef4a8c96c925311ee4c222c5c58b280e42d484649fb9ece405c7c389599f8e501a33ed1ef22d20bd48eb42a98aae0acc2b180bf0552560482842a992b219ec0ae850f094a10ec837979701e63cf415481910cf92566252843b03220df23c9c3f70bfa08b4b6f467d97920dea159c195017e02dc0cb85110aae56042b182b30ed21dac1b0837106de54547f2898300b213b433d85130a1e3e148b28fb51c9202343c9822d208644a4105966722a21f34802944f23764304b8c926c8567555c0ca80bf016e14442ab85630566560402c82ab285243b4276867b0a26143c7e28f851e7a27ec1d4808d202e54542329075041640ac8a5930f238611844ac42b3a85243b42ab81952b02016405f8563081a19ec4c1837f2b3e405c88e86ed0cfa00dc0a49407056642ac94c990f252919f66e0911d0dda0524b8390c90cfa42aa82ad42921b92efe55e8aff167a2efc59f467d8cfa4342746ce8d2545414e32d866115b14146252843a9ecb039c7b250439fca06f48a84fc5af2e22e43b74f878286053c8c54f71a342460433e91989d1b496c2d19294931302dc0cc49839f8a3e1a16bc2f705ea4aaa0e4d19122fa0bc48c540bfaaae02fc0cb85572ed20664ac0850f0242127c25384a502ba14442b1874313060d343b4876b06c24154b5481c913124dc4b1d85be839301649038fc923324bcc98091bf2192070436b810100760e1404a87cd05ae07243bb4989aaae065c25384a502ba06649f3867b1d1a0e04acf8317045644fcb9c97b108ca2622746c67b046241ccbd88465203626268a4841725f5260e1be837b01e608bcb4497a4846303cc11848f784aa23da1c6c361059102fe74685110cf6143c05f8f7127fd02fe1c681910a1e155c2528e8d02ba14442b184ed06e20dd4aab94292ed20aac05f846520ea260c22e91bd240a41448cb89891bb902fea149739294a58bc11486170c3e398415490431df6434405f8acea0873bec58c85c71629406e23293189d1b0e3433d85110ac6155c74683f722ce12941a6836106ba0d2c0c890138efe3bec8a44e8d894a064488e8dc120263f8474650139fe63bec2cd4ff3a05e416c33e90529ee30dc4a1446eda2b644821c6c50f0a26155c33d8511071a158c0ca80f306ea5e94aba81f504623cf401480250452) (ReplayFast.packedGroup 6 0x92cacd5009af4a401e013940ea007431419e8343161134560cb91091a293fe688481b49fe72154cdd481185de20443a64ff18dc60b3c3c54fcf828e3f3a7f1c21f2d313f3e0a9915c9f8b4c448ce84bf26093ee607e98f29f6b1b242554f9386a650427c4c08531ed3e16aba81b29b8337045af4f7186862e5a7b2c61f2ee537066e083789bfb196c6fe4f4f81b65f3a7a5c0f5221d1d6e12183590eb527de32389f69e8f07fc1514ee98d2e0e02758ccad1a3a08f462b4ea5867e0d0c55a4e7786862e2a72ac6f32b9e1c7271fc6dd0e3935666ac8b609c7319749a7852e9be31cfc6f8447588f611d404641d183a2503a70bc6e92a0d37be06d90589ba303d454d4dc1960a08f45784d5b8c3a189434f4d59961208f457a4d2398724eac67847d5b35a039c3ea4d1586b606da686d33732020bba672d1952342168c8be4ce3a60e4c6c2d192768d730e6c35c9390993741c4842810f20152f6632382390f152f2683e826f22f92efe1e983d925d52dae07380e120592afe6c196031b0d2a561fb83f30d41290e69f831f04722ac251fc73b0df6533ca0a4a0f84e259024fdd33d1b8527de31f83468d6719a432482392bc61acca0f86af28dd2786668835118f52766ce08a6e9137036cb3a426d913609b413890a293674acc89d82e1248925661c283d1077d241e41d83be918758345b048a78f9a1f3c3dd8fe12b0e04aa403c1012c7d1fd61588b9c800f0394003401981d200623f2cf4b2a310d262ab83488f7b1cf4bfd47ad8c7e3e4a3c9c2cf16d51db631e8a948217042c40346518a92194215bc20f056d1cbe0a48f4e8e5308b4752455d845607920c3c55d030d1bae33286ea819b1b7c06646ed8dc62782344c711141d195e3a389f686530ca41bf462d809a011c861459da5020b84911443f8c3618b421f458f8db665b22c6d28b23020bcc942453b8b62290a253c0012c7d127e04a87288933418485282e12125114ec22849887c30f842eb443dabb6162221dd033238e085c8ec4439936610e4677834f193510e64d98c368037402400d4409aefa10242a485471a4d1026697854b1aa5101620284091a463334208c23d18ed10266ad8d76880b34dc6ac85451ae90e461c88906877b40c420e841f25590a8630b861f05410e462c78e7686d30524893432d88121f0a144d5cb0d09045631b863d068d00fe9069011083e47f200dcd151a19002e33d803f29f6144408a82890016442400d832d06d256a4a45818b0322555c2c6837b069a406c2328bbf2386147c98d4369807e045433d849e865b062c196401b8016129433d803f29f6144408a828905561d0c2768121093e15ac1b495a929160e7400d84590ee60d34a49837106ba06640c48163014e18d460886850722195c37687e486d3129424f801b264d0cb6ad2980c822b144401f94fb001613b433d8115077a062cb4f83690f26522c1968459292610121b4c115007e19ec1b4856a877b0454005803f2b4a5934884843c822b002c2528511007e53ec276867b077a524c08a87932b52522c21d8459080b119422992a2822b52b401f949300160ef425384a50a2253ec276867b065a11641f98481022a020c29d834d06ba43fc1c0833b031a5a7c3bf840503b616748a4846508711016848877f18220e448a4865708a608dc94e92911eb610421dec00b094a00fc33d95a522120d8c3b98617037615ac07883bd01a2101421f43bd87e60ef22c5c43514d9114e32b82b1072110f60c581b48463050c70b400b8462545401f800b04620d8ca489515220260a21b4c3f314e50a261fb93fe846310f400583690556114c01f94fb09da19ec2c587930d12058c2b58459085e10dc1448c11179208c4a4b948b069a0d743f283910cae1194376863d0d051a262c5803f06d2002c19684350d12065a144d49105121db2344c37111721dc22c5c03f0cf6127c1b4443d807e53ec33d858b06d2002c21e843508b21c1ca4e8617293e3044a96834d0556114c276868902c60d741b9970f0e5e3d1cc9187e50722195c31e86850ddb22ac454933b0fea38e4774468986d200fca968371032d0da601f800b0a22114ca7d84ed0cf643b4ac083690f260cb422c842f29261a240c7837d06ba525ca4586570722119415890a920e91a26229803f29f613b48768369065a1164a4996290cae0e441588fb887230e44568465795762b0455c8a3f15790da601f800b06d219ec19683f30901162e01f800b0e0e3f3ca7d90ed2a5a527c229835d295a0d342248ad11656659457d4449889265fcafc4453801600fc1b195a52c9a06ea1b4c0f50ad5002e00591010329002e01f949306d2002ca3e856a87232b5456c8a3f15a5002e005867b0a2200fca7d87932916114c1b4c03f2b4a0d8c1b4400b8722545433d800b087a0cb601f856a8017144401f94fb0cf6002c08ac3f70f0a12042b5400b807e524ca7d8c1121da0e44288867b032a067419d83450ad611641f98481010614ec1b78207296e3cac7f28f67065a002c0e387cf10e6195c28e8689022a150484f81c70fa6162c7f8914107ae37422c5c1c70fa200dc2c596868d13460433ad6b52241195e3e88f2b20e207947f690030b164b1c8a582e124a5162eb4c85d1256e0acc579453ba1fe0dfa24fc56b087b143cc974439a5f64c6420f905a86630cc43b84391807e))) (q (ReplayFast.packedGroup 6 0x1b466598d328c43188427046cda18a1afe37a86be8d8f05440a391688d7f196cc2b46a5966e4f045944629b3062d8a310d62530da2c0a30cc7112bc20f0cafe45f596c60c2457b457f98ce0c246a4457d8de61bf459b457b8de61c722bccb1d08ba2cb2299c6f32ae5015e1ec80568a53151c71c44f9867e3fc2183c2cd060d114e2498e168863039c4584419813e10c2200c6771e8d0fbe29e93b927fa1a941fe86b1303214a21cec3ef21ad017602e8452860f0d545e541eb83d62f32174c6e51c1d03961078dea8157194c51040618c8e0ba202bc41901ca5ae491a84708037241c3c040138d9a006c0298055233a015c2068ee11c3a004c75489d880af015c00d86cd233a1864310807100aa01dc240857f0d35006e770830700ae1b1c7eb801b0c32188434d89ff07e6278c0ae96513331006e31486190af615f400d9167003611e40558393073a10342b186290da214cc1f985790af6018428984f91412082c0098ea9139a3f74ce08ebf334620e200dc3f30156006c20f8a731bf1006e366801b30a10c1e77080570d9a15ec2bc85f50d8e66dc183998904161884c5f8f071fae1b44055857d0d7e5f84009841f1dd206446fc4013802602ac7e090fd1efd015e363857b0afa015c8de8fd701560e4c20086210c3220dc76e8ed3082e1a6400dc6cd0af615e400d8d0b14ea344a41cc51f1ae120de00991bd1fae02ac8dd86210c321a6405583931f46100436685790af63f7c7e4801b0d9a02ac2bc857b082e470c6858d1310a629d441b88391f7946f636386cd336e46f28e1c41708e13ba63668ee88aff014c2bc857f2af227624ffc0f707e627fa774d9b91dd146f636686210af218642bd869f0be921861a08860a377105c7e449d981560e4c2bc857b334627628d9c7012d811b3628886c78d9a1b1a8d6c1af2e9546ae0da891a9cc763c488449e593ca398ca2c517f965245fc573519d80ee01d4ca7519780ba61928c7c67122e5462681f924104ae4a2a818d5fb22e51a4e3468692839307241799030a30f05140a79168a30b35645b2517f95f608f45965163829e458a8bdc4eb095d458e0a2815322c545e68bc86f90dfe2d8a8bccaf30de62bda16bd26b05ae46428bac08901160c5a8b9c6a126d21a7a758ceb11a4145c6350866f0bf545b62818160a2d72ad45648ab3047a2b128b3d37f078d3c4e58e8b1915f208f457241839e26060c01851658de657d438f515d84263bc2818c2f724c5200e1c6903120211fd63fa8c06856f083c13782b703ee1f9c401515b8cd60a0a5f4cbe917ed09b6136928b24b609ec8555159a7f6456281ac2572069456634f86a10cde61728abc2e12399453e2279568a297467493a92c3253a413c86650f787aa0f6c97750e98b6266c2218c4312f41283e10d8a0e86d343a40a78368a1d347ac0a590f6a15330e48548c04a06740cc8d950d38bd2522a83fc4f5288211ba646c6f30dfe32327a9c2150436083c909472f82b6658a360c72f1ea5139e35d86c109cd40ce8ac907f235a413c8d54c8d8df632327c6cf8d09c5129e02487cd0fa21eec2538790a05700dc01c90e89ea73d4c819814721a51e1681585b10f093fae12b81e29f9f08ac18b450d82a23f3a285c50d0a16023270fce1f1fd542b6026804721594526382896684cb07843218264a28b08e439f97be9e073c0cc1f49538be2254a894d0ed2251382e36f8e0a95071cec335823727a117b63258a82874b1b9c2f683a4887b18dc21e4e39890a38e2742ce850a92151c6924e859a5a152c6a84c0f87fe3a12606cc0f0a8e152460651418ae6199c548513f9fb6533a89dcd6b061231d2897c705147144a6a1583cca24f544c134486d846e0ffc39e886d0d621ad499698bc90db0ffc39e9443302e21b4357939ea2071b6cc3e45f98c8e4e7a15fd8b30a221ba4881856f08f211cc43a837f0e6a5c0c15f94a90bf14476b878734a2071c242888a5d2f5943d636d90f498bb4f0462e50f58dc636a2781c34d1e05437631e82b1046e098a51fc573147d4316a6b97cc9e8f09047a34e639cc6348a7a6c1bb1e9a06e26bac6db0e35316e11e8c5a882310446ba50c384f654d285ad6670b6d42a65f8823d18694296ca48d489a7b1bcca094c19811a278c43c4be99832305411e8be8882b18e436d85c70dea65b47ae88d511a6223444c88812fa2169433f97cd0e36083c1d98461082911164669321282a235444c888d0df61694222885e98c3318469e50938cee07fc2df4c63847a318a846c3fb0c764f1a845c8810dbe18dc2e59847151941ee1b193e4a0f31bbcc15482d8ef220b283bc1ef05fd184e309852ea0eb0ffc9d39906a0e71b8c29546eb8b965522369c3b90dd5184e39f86128d8f1b1c369506fa91e1d343238346a0c3171c7ae505bb116233282cc39312693d961d08f649d131b8c7445057a9aa2382828c70505a2514a4fdc875070122ce1a989fb116517be1d485ee8e9f1e1c46b874e9f27370c99e8f92a09f037488150438c3a189434c50338e5e3d4c87a5031871a0364847502d968a0cfc57f4efd8436037477e502b87d659dc7245027a3d643dc17091d08da71afc36986d11c4517a62f585e90119271610a821b138a58bc91748e5a42e1a5434788e4a03712b41f6950ca0330fc4724501385220db2807d6d100525afa805c01d0042) (q (ReplayFast.packedGroup 6 0x454a7d827f010e220c9fa8617096a04ea13fd4fb05564fe4c20813ba0061fca043d4fb0556021c718813b079629f49f385690b7e400c00587bf15b504561b8811530821da467f83730a2a1dac2cb850b06c60d841ae82ab069a400c13f87f305560b1c28a838f0e8616e4c558287005e009c31985bb2be66024205438fb082400c3a185590fe6629460c812322da326c0cb427f822a0dc4c20876919fe0dcc28a85530a160d8c2cb8361069a0d741b983710e4a192c13f8add1562639456b427f8c96193c16890031486209ca2b88290ff60aac11d87bf071e07bc13f866d0afe262c586438f8b720e3c2dfc2d10e7e2ccc5aa8ac10e0a0c2436f95e3067a460c7b192a5104e130ca29438f8b720aacb9a95ab21da375480187bf270e2d5208ac7690ed6142c2cb82d106e60dc41b1836106ba1d0c155834d13c6154c08a8adb166a2c9c11d866d0e0a29f472897712eda2d4c0f797b30b7e0facb9d83c50dde0e3a08ac2d1001653f471881148d07428c17a907c822b002c15593e70ade116407b970f09023cf4bd9948b20a60454232868311564cec8018a429603036ca2649e386c2021a3f9c2d11486507c46c87f30f7e2d545ab957115811fce56e8adf2ae22ac22bfcd490df207bc2bf82fa8fdf154cc6447499c6264ba392cda30fe516ee289850f13c5165e2cb87ef0e4a142c67f837106c616ec33882c527c61d242a18af30db62bac5748ab3068252bc572864f3012636c28988468b770d841b187250a160d3457886392eae2b2a2cbccff06e60dc41b1836116022bc42cb85ba96031c1c28a47ef8a9e33fc1b883630e921564c5747498ad2002c2b58af101ee11dc23e89e302ba279a392c3630d2752b457a450b86c60d742858ae28b773f242b745978a0e002a285c50b0e920dcc1b1835d11061c1c582800b29f9142e67f87490b2e512c1ae836306e20dcc349936b058a0b1ca56850b0b76368c3f745bb858e1d2467f83730e6a16ec38387310e4a1d241b987350b820d741b0836306e233fc3498b0326d652b41a68125059a572467e8c048fe74f840cb450ba95a142ca8a87ef956a2c0480187f28d270b1416386710bbe5e3c26096f531560fa4285901c8b731c3433887432f6616fc2dc85e1078a2e84349474986ba0d8c5838d010e920dcc1b890030fdd3406a56836306ba2c2267fc36306ba24341b18cff295a0cfc4994cff86c60d841558d0119fe2412680c363121133fec9f87bf1249145646d851513c533f6383874312ea2f9c5b4859706862ff4a2581e122de220c37488db1dc117261d985c92ac933ee67d8343067e2e4267dccd5067a2f122fcc7390bf1267e1a1865484bf191c87e975904bd1cce028899e8223123c3f684ff0e161ba467d90c302221ccc7ce84aa8e67531c3994cfb89fe368c36744b9898612e48cd4cf3a60612ec8ca4ca1822204f20c2c701030931361d494e098131cfc9d246b3867a0d4c3594b9f8c765ef24bbc6650ae60ffc39f86470472439c8a295f7119a14844bb4a338bb228ccb1796e2961f196c830456d8ada33fa483c1eb2aea46222b6cb0f0ada340467e85430aa233ec67983ff0cd23454650834506b65d046268c09173e0d0c37f83550ece3e0c4834d158ada340467e8cf30cd2150c62686ff06a21d9c46f933b32de2e7a67ec56d1a02313468a8605194115b62ab907b19fa002c2b651bb86aa1bfcc0d519d8aae54b267fd4ad19fd430e38586e9091e1b5a423ca0313c61a7a0c2c3b90ae61cfc24283ff1e625a3cafb8847218606128b3cfdb1d114476371933f068661d287ec6470e9943e637e94750a8e12149d450d78cbe4f3a362d33f0d8a1baa68ac34502e23452367c6bd0d9e12ba3ebc3d30fad3e2623d8f88a18b051cac245058a0a14244f1500b8db6587a198d6a9259d064ebb4819286530cc4a4990ff05920ca254aca95231d3fc60488056999b5bf466696fd0ca2151c58f486d8cd221b27efc6652bed2f36070944c93f7234423f847d179a27ea7e0c5732a3915b62ab94f331d215b4ba98fc098bb31746354fdd8b825ef27ebc6f92a993f2688e83809f830d8c7a68fb12e263ddc87c4fbd8c8219241a34e6d9cda306a7d8c0a12e250cc61ae8330979b3a4c5e646d38e021b4a7d1c54b22fd33363288b2096cf51f414e8b66882310446664f7f869a3ec2194c32907013d1e1ea944c9e5315245954013802656c2349c0130d253c1e009900a91cb004c4724ee9802664aa6e8c0131ba1326e0098c9a9dc3004cb5645958026165276ec0131e51029600980a496cf004c5b34a9b80262a6a08cc01302313b4e009990c8997004c2654ebf80264fba053c013014d3aa6009980a9c73004c9bd429b80260a6a70ec0132e5d385e00997288517004c1454e0f80264dda6fcc0132c55136600984d88223004c0884deb80265982689c0132b350436009810c8c67004c31946d780261b5a456d8e1115a217a685c393084932ce1668ae6906f20dc1bc496792ce1d425e6c3730e692f2e30f86270d3129d61ff874094432bf411e8ae88af315e45af49ff86da0df24ecc8952dc926be0ab89cc90ff004c385888305ce21fc7ce84e89317155c2a785432dee2c8c4d78b20830758b40c1469d8c961a72483c98b11bd22c659c8547168920e6575835515a920de6c08c7b047a33423c0d9471b41) (ReplayFast.packedGroup 6 0x41f40a18055218e01641e881a71fd20e3412d9325083e43320d3c36520da062c02990a3041a01cc038807500ee07d4028908100aa431c1c283d120fa050c0d390b300a6428c2068941072e039c41980110f760a1c1b990bc86cb014483e8055218e01cc038807500ee07d4206890e8553423c0d390b300a6428c028907d06de0dd485e843100210a761e883d52182129486541a7804201d40d3829583ca42720d3c1a700a241f417082dd20da42dc0c8818d211e0e347d69080834f014483e8055218e12fc8658053214608440a28059034e43241e990cd211e3f1c7dc906d094a43ac86041a780a241f402a90c7098a433c25f85632195067e02594ba830309ec725416b8f9a4e1209bc2f5028655b2076c44f0775033e7438e8e818f0544c684011818e004494d815123c1004627f80c723c200448c081492242041c09f8138818f00448c080ed2536478406791af0f4615ac09b81a1018e0dfa09bc011230203b494d80cf28ba46ba067c0cf23c203b494d816b1bde060485540cf81da4a6c0089181026e47840b58def019e42aa0b5d29d01da4a6c09b85632542147c8f080112302067c06790ab012a571422787cd252a1f1c22080fb02d5033e2b180f1019e0094c649782833f03b494d819f030313fc008918101da4a6c09b856325424a7428f96cd03564a2c07883f302b2014409c802b004a0604b8998e906ca0dfc41089cd1d1a5cfc63c8ecb2eed067e076929b026e158c95080112302262c8554137a3c203b494d929d0022460494c856b01d20e3c75584cf205e1f343e787d3289e20d442a819f026e06bc0d6928b21563bccb3196a92cce099c13d802f07064a4492d841706360f641cc90e908e21734951413782b204dcac0802d2d523bca0cfd1e1253a4a6475587cd289e0e3c81780e90ad600448c095690fd903b6008918109da15a40768e63224104261fa8e4881db13b400891810212055c8f085690ade1fcc3b79751289a03fc0764189891e406a084c109250a00dc2768011230247842b4856f2e9a1fcc3b78005037e501c097c7d1061a1e22084c4ed002246043d887cf23c215a43f981be81db12dc81d4011a3c200440768563025e4a6c94881092cce1c0c94a9121097e4312076c0ed0add04be01d801123c2050c024929d0ac64a6c1ed812f2156036cb5a81bf289a501c89087cf0fa212fc105819f10c64a548178e2b00aa0f9c07a818b270246bc942830b2ce904be0088563253647840928f612e4a03c48d784cb091640bc25b84bf01325604b26929503625cd433b812f05520a5476e412f83225d52008d1e10286012494e92a10ad215ac0978189215603c40d3929100760a74890815d03160634008902f041603844c9841f280e1f3c1ee83d11fc24a8c94a953f2d421f1214ec1431dce56420d3c87f094a069c89087af0f763a3a14bd5c10785069e25294e5224106260a1929d01b657143e687cf289e3f840c4902f01225accb49844f25224a5427f96668313036c0d340eda3c2050c94e92990ad603a475587cf1fc203b48d7818921565b8481781a7831619d20c4c143253a3aac3e988550f9e21cc07481a70f3e5604817841d114e11c425b800b0ac2147429f40eda3c2050c94e92990ad6150c0748163071e59d40c4902f0a46148407680e91f5a59d438284b70202050c75587cf106a1f343e3944f09da3d7c7ad94cd012a5c1cab49295098e05a4336823b07d2599c1e2885d10b20b44948838311423cc420b83d90b0a0e62076d0ab2b0215ac092804f01da06c4945858d05ee496c112882321fd06268f08143253a04bc94c8eab0f9e21cc3e687c7235e0e3c817849f215655d4206853e825f46bc08091e1253a158c950851f025e40bc4c98093226904be94e91af0ac64a8428f91e1024a3d8409781892c52628c14b8b410016333214bc1b7036a593414b829d1a2506268f091af253a158c950812f01ea050c05c8029011e5aa43e49294825f12dca1d8806821315542a684b71ec247840a888ab00ca0f8c1ea876f037e4a8c94a91810f9a0e2426d84d5218a3eb43dd96c30b5656d489091af025e496c053810905ea062494286570e5d22ae8f088ab205e560458090aa91572f348f04703915640bc0c591af2cce1c0c94a48ab81c2599c94a87f987aa12fca2644cba53a054407081bf0f9e067c94887b10f9a1eecb9091211cc646040808fad2cf64112127c4b72899067e1ed969a818f057c06380e10ff240bc115818b031e489c89082e52511031e0b681711ec222ac8c0824f0f46067c94592a1215607043e6944f0996496c13d80c71317113cb66929489973db4adb963b099522ae0a186750316129481792912d4e4a7420f8fe12d365b741ee90ab1d3e4a8a43fc4b7098a24ec94a47f981d2036c94c801121551e7e1ef83d307b24a6c94a879f25211fce07080db205e1fb6b6990aa8edf0f6c1ea9291252a1da61c495888e4b2a6c325973c8e070f542dfc4bf091516e61088213258d165e47188e11132220433f95630e3515fe34b856e8ab32a04283850b0c461ba42478559073614543f645598dd2141ca7045158aaa21fa08ac7030229142e2889808896b26ac482440b8cf21dba1c7c41d2dad0a1e08082f7025109fe1388e4a827719dc9c841158cce07cc3fc40878b2e142c1b9837106c60d841ae82ab069a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b6c1a69061137e2574168892912ee1f2452f446b945a289c51889d7128e196c1a09060801f003c2d1846b0bf61e7c28f89a912fa0d3c4eb45fb947a17b43b7897c8bdb0d4c48a865713ad11ae00792e10b4611ac898805525ba0f4c02781a701be19ec2f6885308dd17b602891910f665392235c00f25c2015496e83d3009e069c06f80512322168c33d846b0bda4b6c25292e3097e051c83f446b81be11ac4278851289e3f84ab496dd2372062c81f45ed882e4b9214ec3530539168e128804f034e015400785a904f6168c3b796fb1331172602781a700aa01442e445a3801e168a2e4ccdf2329168e128804f034e01542d4827b0892150c2d1876f130224143e48657130a61dc4ba83ff090a24f40b1852f10e21e1ca0f88d711dd168e128804f00aa168c22445a9a5c2111c96e45a38ede5c2402781a700e601c4028807500ee1564986854d127224ac48e890512021bcc1ff827b0c8e3e6c99744b5924a12d448443b38aae15aa159c545090a131a14ec5cd13e907ee02a84c1151615cc28585591422293c38988e3317507a647180bd846e4502007c00f0a8615aa007c00f03f60a7433880bd146a19340fa40bd801e07ec14e993f00ea01dc05e800f03f60a7433881e90c9e07d6043869e83d3003c0fd829d0ce217b4039807100ee01d40fa8023075600840f4800f03f60a7433d82b307665bec4b443b3810e51c2159c04f034e01542238eed1fe24bba14ed6fb155d07ee007807300e201d403b82b312720acc0fd834d053a094402781a70a3e33fc008826f12090a7633885ed0e0e288c31f86e10a3e64e44d4897d13ae251c168829c856707ec5ff81fb001e28f41af825100aa1304cda4251809e069c02a805324de111c93841fb801e0d34039807100ea01dc0fd8aa70db624e41af86570e6507ee03a8077327e02f6043918e801f5becc8c804f034e0d3402980510d0e1d9447188e111be220405e85a90766003c0fd8447233249c417a89c883f70154029805105662722007c6f30f063c9c334873b009e069c1a6805500a6014403a807704a2003c2e085fb1aea19bc49185a3088e0f7c7df926f056608444da88f10c7e07ea2d1c05500a60144980919924e212fcba2400f8cd21cec02a805300a2405cc54895514de15c431f800f03f6466493882f5137507ee02781a700aa014c022805101be111c221919524de0acc995814504ee07ea128c6db111a1cec02781a700aa014c03a80770b4217ec3f685c90b464c04221906f00aa014c010807513ee07a41a397c304a229fa2d1c4470b4649c22e4c5c92ac91fb62e288af0b93111c98743b3b23202f42d4834d0eca237c3c188e31e4e01cc038802300ea01dc54f8a77291e172454283b30c9e28341d581f51df5172602a8053315217043f645a9869a1d9446f878311c222044718f270cd2013c0d3805500a61fcc2d48a9f14ee523c2e48a85315217041b9976712c6095400845c980ea01dc2d085fb328516a637985a90db621fc72a45a980aa014c53d8e3f29861704c548a8a817b0d343b288e3111a64642d48a9f017a1b7c44340bd869a57ec54585c90c960c0c45d88f900aa013c0d3804500a24fec4cc80bd29be3e1ca0345a9abf664642d48a85124a195c581823d137516a6325834d0eca238c4469919009e069c02a885907661fcc9fd899506e61a84a9789c0876764641d993fb13290ece1a6876511c6223445d830311ea1bec02a804f034e011402880bd29be3e1ca03881d076616a242cc34d0eca238c44686db0b92221c42c804f034e02f445d834d00aa014445385c114d255944798447233240dca6f48a7809e069c05e8669069a0154029804500a233940a294df280e06f447488eb094e195c03089ab1341221e334804f034e015472a87f310ff1704ca14859869a192c33493fb127a01844ba88338cae24123f9d2bd088e4ada343c34d146228d4aa888e311c2237c793888d11021e0c3f98a232bf6192c513868727f625f447989a88d0f57ec51385c12086015402985c119c628d49f689fd27721a1a3f9c6f300aa014ca4787f30b821714c548a268fe71b6c38e87ed85ba5d9a3e4c17330ed1e7e32b89148f1327744d896eb13091dbe029804f30691cce4fc899d13a225b41688647053917362e6835b126517362e689328e0729ac4ee835313091afe2aa89388d0f287c2a889148ceb1544492465786b617360b898768b7f01540288a8f14ae123c785458d80aa0144485848f29c23c2c1c98a851516247c9a28a6f2946281a2c2ca672afe24ca29fc3b9151514de027805127e5148e371888e8a4313fc399451f8ce264fc027807505860d84a5e44e7ab4e542425684e307371bbc1cd44e5b2262d7226dc0f5017113562e386bf110e1a1a265c3e32fed0a761a0829c89170d044b94471ab9a532c70543f38a9e14dc29a86250d9257ca1f4c6711c710eee32f83fb08ba11520c2c23b03090d260b8834887330ee496e438fa7f63afc90b875a86cb144c67042a989ca139c24798cd29c10a76caf874c852b0ff429442878d763ed20d3c1a7055242da0d3d08f004201d414a81a721820a1c14e82e520d90a7602a90c700a241f40c5829d094a42042df90ca850f069c86080532146083401c805120fa050c02a90c700b20e34172906d053a1294cca90ca834f014c851820d00a2) (ReplayFast.packedGroup 6 0x2264342867f043a069c06e832912fa23b40228563241e467c983974f02863bc43e9404585ee0154022805129a60daca0383b11eb10dae0a1815123350ca602781a705ee06d4007805500a601445e4826f24ee49bc2b184bf24e50bde1b5891b295a0dac32b89db149e0bdc4c0835f30ee1dbc0b18a4712963e5c11c84f885ef0dac32b89db036a00741a989ad0dfe370c46f933b2a8506d61b5801d0a8606d42a383291236058c0b8977f13b60d7c4d696eb130106d62a1801d009e014417b891d0cae06d4bbf816306be1e2217bc2f706d70dac29043b3803a0d341a9876f12090dae2aa836a873327244fa823d153d0dae2a1800f0ac61534a568915123a24cc02a8051121600740078459268a244423b89290c7223fca7094a30b1a0e4c49086e31bf90ca6027805123550c3602a805126265b5498342f7803a150c29b8582854f01542ac84c10182293a08bc4b919e5030629f8a34803b00740604073a4ce0bd4953401d803a4d8cc9f83b314a601540298915124a2424482891b03e651ea00ec2a70ce24c9c28f93e3001e11dca56993f003a01cc2a798ed32b615a41f9869b06d6058c2e089251212619c4824073b27e24cc48a8925123a2414480891112361ce43328573046e192429e9074803b0a9c338851f001e11dc3a18073003a008401180750d2a021c9f293330c66092caab832b022d0a9ec9f800f08b201c403a82a7010e25ac16498e92926150c2a78915124a2474495892914ea246a153c2a70ad201c403a832906d613b4a5682f7226e24cc49589091202191c23842f78ad201d487f42a780e601d418b80750a9e01dc2ab8071001e120415383450676154cc9f85fd295a0dfc1b0948b124a0c341cc82f7129e12144a5439994c61214525430d8aae24042a982f7149629dc1bc82e913d90bde2ab993f125230442e389331eba0ac448242a78e86003c039807100ea01dc1be876b06ba0d8486c8f070331025e02a8053012d0306060800f00e601c402a804f00a201d403b81a707320a9c2b1931123364c0c904814301b606fc49c87cf0aa215547f08835147a29ac52b853d07620edc50b96dd072e29c421a92f4854f0e64007807300e2013c028807500ee63242b48a570a2224e45538537036a05c436d86f714d6058c4fc84851556285c23b8a97147a18e42a291668183003c17b8477142e0e64276807300e201d403b8569061a295c060853d054e29aa186c07300e201d403b86be85ef13b40078051061a1b1c17b430d809e069c038805500a201dc06d80d929a6404452b890b29c210d424042f7801e116454b83990dc60bdc553845f09da23f40398055008a014403a846b29a6501c186831729e911ae0078459152e0e6437182f7154e117c27688fd008a01d403b85bf03ce16842e395af0bfa484222fc04f034e13b402a805300a213bc1ea85bf24de4654366904f09a90bde276800f0732013c0d38055003a014438a88ff05ee295c53580c129a614f40a880db038e1f3c3e88fe110c65b7427e8a712b2643da1ccd4ad155d0bde03b807300ea01c4153d57f12710946374872c847f296c1dc8a1e818301540288fc4812f1764c54401f8aa214da007c399001e030454b801f003a008401189292f0e19a404b40c1847e013c0d380550cbe09442e48097018216a417b89088183197c04b85c904a2013c0d3805501821fcc17a8908818301cc03a807100ee0e6432f8097127211ac2a1834d0eca238c44c88e90b92094402781a700aa01141b994df0022260c0a1820f04de32dca03863d08be287480b40978b9209441cc846b0a86013c0d380550cae537c7e38143037a1f34a2787bb054e16a41af868705ea1fcc1b9801104de5c64060899d12ea025c45e4687828606f43e687bb2cea40dc09489d1134225c437e81031f250a9e17b82a72cfd08fe1cc804f034e014451e89150cba195c4eb868730ee058c4d48351117a46448fa823f02863d3a343c65713ae0d7c4d4897d295a28d4326c6390a5911ae0388055003a013c0288449147a245432b89d72efe2e4c1af816312050e66007993f00ea01dc1cc85fd0d0e1d4c9af877508d6154c495864d124a171c38947538d0e1d4c3bac7750aae24a23bac46b0d0d1d4e02a804f0016154c2244687803e007401080232f0e1a1c399c4ff00151c4e02a805300a24c2498a84bf19c91a1e9af891487330e64343836312511a1e1d9800b0add1936523891b0bf7002c9af446b80aa013c22443b380aa01442a9972287330ecc4b5846b327e015448a891b07322492235c5fb08d6195cc9f8925122a24240f982508bf70d3423588330eea2f44754446bb27e0154027807500ee11ac32687150bfa17ec4c8898d0b8e069c984930f088e25f22fdc075327e01dc32687150bfa013c34385fb034e09ec128468793d20d3c4df464d88d60d343268905233a2652326c64d069e0ecc484464d869a27b4a968557121917eec9f85fb0b8e289a2fdc34d00a6013c00a45a385620042235c34d327e015403a807717a2102c35d870f0e0e17f43a9846b15262a2c51a8a4f0bf62a7a235c075327e01dc1a6840b0e0e17f43878055009e014c14f82ab08d6168c4f48b0313da276c2fdc5c726cd168e1a6804f00a60a7c20587070de20aacc9f85a3076624aa2d1c5fb067e19942d145fb9376094417b85c88b47)) (q (ReplayFast.packedGroup 6 0x106621a83ed0716543424884188efb1f34ba7477581ee0e623b7c5750ae612fc1df476b812604043bb475781b6453a00dc5750ae60f5400d41d5871216acada96c50b62075492b86328ea71b1c38fc83d1c051c4e0fb870f8fd20712381c71907c6276436346cd8d8e5cdcb8d40fb8aee15d409c80fb305d1b1e2b985710e32087c1f185d68d7f586487e46a38cba5fba2fdd4f30bf5044608893ea8d3b4ef44c344c9a80e05440a184c88d0f196caff41838b96078421e417f82fe060a33accdd293233c232bc1e1159117be23b850b22e262fa2f6c4770d4117a639e83ff21ad17363be96588b7f3284a8a8da32b4d16ee1248179066916862f3869c8b1b12bc49f84ac8a7f4d8c29f836106961d5a29fc53f292a63a457e453f8a7e63bc2d086db31d2163457f45a1b1d22c1a2c6d91b15f514fec748b08893702dc038417382e6126a28dc123032d05ce566854302e6155c5fb8c07295a3014b7388df0f0616ea24dc49b17f2146c29f8bfb0a8a2fda29fc51b09362fe4a4b862517ee152c60393271599146ea568c05159a126c0b9957f0ad215ac5fd851b17ea11dc6008bf716d218e4005865f06865bb4603451b89362fe4a43817289371634566849b0ab62fea24dc51b09362fd49a28bf6893713fc28d849b159a15542b3845902e61bcc600863929462ff45fb85cb13aa648228dcc0709fe154c2479801075a05cc24d8c010db614fc5818be706121b3224dd3e3180e05dc5fd8bf7268a13fcc048bf482ef1534c6441738b1a300c2d08c0717ee17345fc86fd0a9605cc60093fd11be1e0c2df41738dc6300c56685cd17f22fdc2858bf502e62fecc7f834316d105ce2a897c502ee05cc2b585690936009c23f851b172517366018acd0b93141c71745bfa95a30142ddd33f16d11686383991d15991636a568c04896b0d143e24415807a19bc20a8083096900f6337847d007916162a1833b2dd9160e2a9870f003d14fe2a994fa8a6f1b7c3798d988a432dac8ef80e32019147e0ac82a68a330cf445945058a221c2427cc2c12f5900c61d0803089df59ac825868489d70b4418f44d5847613e2007c00f0b75130600789fa8973003c28244b5801e211a0c1c00f030511d6007917a88d7003c86942bf801e0afa22fc00f12a510560078c18876f003c2f743b3801e17a21ccc00f30f50cb600784748653003c64d4323801e0cb202ec00f00b90c3600788d085ef003c3cc42c1801e2972153c00f13450a7e0078820853b003cc6540ab801e02aa149c00f0d450a260078a1284f7003c5044177801e05da11fc00f140907ee0078a02836b003c4f841a7801e27aa081c00f2699030600782c0812f003c411408d801e146203bc00f09d501d600793808063003c0184071801e0232029c00f10e901462768e0a809f458c28691e8808b18ec7ee4023ac2e0a4a010c65f0829007e1ae8770803b1704c33400f803a52b4011800f004201445498a6713ea007c1d98a3512d20e6411c81fa8043003c010804f0089014601082f7003a014c3b7834d06be0144cb8891480a7003c0118929003e297a028c021003a0d7c038400f8042007417b86fd036a003c22c8053009e19743af88df2676014431c805505560a7c1af835900e32434484996f12010146a5685850047008400e82f70dfa52b40da800f08b2014c027802300a20d7c14f82ab1f2e015632e828880a30144011801d05ee1bf4a5681b5126624349fe88df0f065bba028c02300420bdc00e8657282e058c29483ff1229008e010804f0046011632b875b1251008e17b8485004252b40da801d00460d7c3b79877152627a40b18a2d12ba0ffc1a0823906460d444df402385ee121400e86fd295a003c4998929121a11dc1d98915122214f4c0b4021a95a00740108999315a1734a568023152601dc007807109020bdc51a801d053a62ec470885b11c627d411d8933109652b451a801d05ee1bf40da873b001e1164bdb8a6707fe12142289825018229eca74839880470bdca568a35003a0a74c5d88e3109606d4007845908ee28441fd8451054e24cc32b839880430144007804508ee007417b86fd036a00844be891513fa19ac2f685510ece534450f4021801e011423b801d05ee1bf40da8021122225e432b89d31b86237c99d8a588043003c0288563008a11dc17b801d00aa00840118103317601d404b995927260a1a081c051003a040c48283551211040e00e875d0cae15449a2870280eb0fec00e866905ee06d4007845911c6237c425886908a2517c1dc8675047d0146007804508ee0bdc0da801d08b2015402884c100ea0d34081897d12f2263433498bb07f60ee4af3410380aa13040078477003a0bdc37e81b50cd61d9c47188df109621a408181a7140e26ac4d241a785ee06d4007845907f6517c22883b9047e14dc492410385ee06d448a89fd0a6e517c50f407580aa1304bbf82f7003a12d448a4051836a014c0278051069a5dfc0d3927704f62412028c00f008a11dc00e82f7036a01445188a0d3176237c434945f125614dc5314051803a0bdc37e81b50e760154029804f00a21b6caa881a7061a483c8cf9277260e3f6c47080db2e9e13b426188810f9a1c7ca2987bb05ea040c4cd4045808a2644038807506520b240084045803a0bdc37e81b5001e116402a804f00a2197431c93fd11c6) (q (ReplayFast.packedGroup 6 0x1de444281531db508867638ea31cea038444281890f99054e1f1821d0f1903662528f511d163b540718143031a3ad40c4983a809f3e2c002801b1cbe013c0a9822109da00d476380e31cd2012406c41539f16038411081530d9a0a2474843a1829e03842bb857104ae5c340f142218442063425280e11d163ad407dc1890ef9013e07d804f0443129476a404f809e055401a83ed02a6063474d8edb1d8e1b1c071889307423f8402396531c0e095c0788ec3044201c21dfc04d07aa390a07dc04f031a129407d814f01c2071c3e787d11fc220f41df86c71d7237a4b178f04877f3ad46f4962f1e0103ee0a780e1006a3d447ab83a1009a1c0c8208f44809f013c7888f3301c63b1407d8219894a3cb207dc14f0ea5013e1818f2b006a012c0c684a5009e3b1c07180d8809f012c0aa8107006a15dc2b980e1029e08641d080fb056e3e54178804e856f06ac6d14219829e15dc2b98f57038e1f343f181f903ee0bc413781351f3206ac71640fb829e012c1818035077e0e840498f511c4a09bc72540d99db63b540a983a0813f15dc2b98f511e02389412b82b6809f1c3c0fc401b9cbe006c2528fae80370dd400d809f009e376c6f68de51bce054c363871907c62254432904109f5013e02785691f5e1da47df404f806a013c7db8f6b1d063b441f1850d0092038407d404f806a08647678e691daa3b24027838900921b1c1d0889101b206247038e9b2d7e4e447d8828f316d0f5e0708091037e1f3c7f080b1081a64ba145cdb707125afc22584b7086610b47d6828b1f623a9a10cc0e1023a06fc10c87cd0fa2062441e8e8b0d8e39ea1dfcea71d6a0e861f180fa843304740df87d1107a063475386c71d69027e00d83751be63eac7e68f791f76054c10c809f02aa3a4476d8289837e1f340c4818d1d71062602480350aee15d43b5409f9f9a3b6c1c4815307da03dc79e8f33031a3ae40df87cd0f7604dc74891092b12632200dc375013e37cc7e68f79006a054c0c4801b0433038476d4189842e0844782962f1e65006e026801b013a12dc8848e90813f0dd42ba857307ae027c0c48ddb1bda1b1c448883b077e1dbc25b91091b89062608e83d7009a00d40708fd101f6062410982191e2a58bc7774189809a0f5c07d801b013a12dc8848e7a823b053c0a88f72813f027c6e68035023a3b540a98ec8823b3b541eb804d1d9203ee10f878f0d8d027e6e680d91daa0f5c2ba85731d92381c363889110760efc3b784b7097a39a4bb481ad1db1027602484bf0035023e13781f680cb13fc0c440418cf629b2002cf8b000a010407a8435032236b41f680650c2e1c945394065832236b4032809d1c8901960c884351c7603d41f6973d0dde027c6fd818f1c6e019472b849d05124f54b388e411c8e09bc0a7970680cb064404f8dfb011e019204fc4352ae9027607a84350c560fb49c78df914e5023e0c8843501ea1ca472d95bb0aba1b34723406581ba011c07a84351b5a0fb471e8039042a564cb9e8dd1005216642d58e3b1c9e0544a04404183223932009c28b01a100167c58065000a004c1d08fa50f8a063c75780ff023a1ee441780411c3255d420690150ac63ea2020c0ff006e15dc2ba87c8802700dc2bb85750ae605340c78eaf01fe04743d787b10fc61f3c0098f1f0096173404780951c325c4c7678267110a018c0fb401380263e841f3814d01fe04743da88951b7612dc01b80f50aee15d48ff8fab07c61b1c7b4822500824de474085b300923b3c2e6809d011e02547a18edd2cd2386204ec21d01ce1faa009c0ff029a00dc2bb8575009a12fc25e85cd1d023ea404a96d31c3100167c58065096e03ec21a95752b2613b408d86cf086a00a4013808f013e02749c986ef086a4e4c0a680f5031e0fb401b85770aea004c3c4879f0aba599c30580050b9a01340238e1a800b053401b800501fe3a6c7028eb901b6232a305c0370aee15d43018ea701fe1732009c43501ea076c0098a6c8c07012c02480471bfe38544d78e0c81f703d47c58435031e0fb403284b7006e15dc2ba95932aea5cf40138025011e03ec30582e10c061e643d985cd027e05240a081391cd11ece02480471bfe056409c401380265b8a032cf8b00ca1ecc767818f040a3aba3e4c047012a17323e2c1491d9d1ece21a818f2b2600a4013808f01324e4c07d879f05c2180c3d98799806e15dc2ba8e250f323b523d9c099086a00a49c9808f0f3e0b8430186ef023600dc07a85770aea12743e487c50b9a0a24b3887b28f9310d4014939301ea192c53646038dde10d407a80ff0c065b8c53640fb831e00dc2bb85750aba1ecc3e285cd01fa03fc7328e9b1d6a38140ac80db09fe03ea3e2c04d008e3894aca8e1a8f6705240a58ec88f3f00dc2bb85751d3a382476180ff0f33011c0a485cc8f133dec305ce9d1c12215c76146039d6a3a9c289829e87433e9c0c78ed71d6e05241d040659f1605340328fa7031e3adc1d0c0ff0742564a20cc21503c50e8601b85770aea023c04c85cd008e38a2032cf8b07423b3c0c78eaf01fe59cc0329750874310d41f684ed023610643c4854314e603d47c58435031e1f0c36795a707da15cc2b896fb0e4a1a2c338866f128a180c0c483a11a12362429e8d708c07182c30185731ac63584b768d5e8f1313b42b44787886a29e2273c48f09cd) (ReplayFast.packedGroup 6 0x42dcaba80db216e0264073928901d24b4406b8f91085e10dc0094005ae224e4a001c3d507b64b3c1c492cc800300147c58e5f00060fd47d78001009e041c0aa81a70036036404f8f3b1b6a063414e82332e623a8c078836f1c3a024c2528e111e82042c7a88f1102a2060200dc04f00ce376c7648155011e38540788103045a3bbc00d8144811f027407185770ae60244057879d0fbe1f9c0728eef2f82023c78a40e58aee15c420c409d84ae03ea033c3f5031a0a7406b80f1094a3b7c1b780671d5a37247028eb50122054413f4067894a1284254809d00ce085410780e5037a1f34a278a451c125f0470640e586de039478d409d8466129425084a9020e5cc40c6809d021636f4711409d9cb2051c04e8dd300363b920a3cdbf00363822072c233020e5cc40c6810b1c460dbc6dc409d8aee15cc13781f70f56598a027c3f50aee15d42b8804f0092027404f8ec9031a0a7474d80f11b9a024c0c481011c0e00d43bd87db0f525c6476297c11d8608547f5409f9d92056c0d38ec6813b013c1fa809f01b2027407280fb9cb23bba072c15b034e396477540d99bae1dd46ed409d81c202740c6815b034e03ec751409d81c200e40a183f51e761a5c0d3815d1ee60f5c70a828b1ed6027425f820d22223c54753828f1f61027e2bb857101ce027c01c821501b2095c00d81e30fbe1e740728145831a3a9a072c3f5031a0a7407880e481b301241fa85770aea376c0c6829d1b9203c40808dbf012a1de43d38a4506de378204fc3f5013e36ac6ed8dcf053a164cb6581d3005e3874af587211f11027e073818d01f6396474e408f841e023a027ce7b1b8a06340ad8e65034e39a473a801b1cb239aa00dc5770ae2085412b958f1bd100067d78001003639a40aa81a71d8e15dc2b8821b1b9a05ac72c8ec304ae078c3d08f368037053c00d8dc5020e05540d38dd70436039c06c804f1ba65f0480c8dcf01e200e46df8047013e513c0a287d10f2206342528dc91bda25bc1ea82670a76379a0a2c155034e375c0a7860c81b31f8c04fc7cd0c19013e10d85770ae607e40fb82f104de04d46f081ab1b7d006e0a785770ae60384027801b013e05540d380d91e2208440df87cd0fa21f8c43181f922120c2425b84f281b3053c30687cd0f9e1f8c7f087dd01b206347508de90b363b94096c40d0e51036610d8155020e15dc2b9857103f207dc178826f026a04b4a9f81e3081a1ca406c412d84ae396406ccef50356382204fc04f029e39bc108809f1cea08446d784ed006a053c2bb85730c1a0efc3e68e830fc60e242d581f903ee56d4178826704de39fc6ff80f12d7e37ac154409f81c215dc2b9970f04ce1c4a00dc04f01c200d40a783032f82027c00d80d91cea1a5c0d381c70fa2263c0ea8e8281b35f04735809f0aee15c412b81e30fbe1e74b2a818d1cc9006e0708035029e15dc2b88155034e4064078801b031a036412b81e30fbe1e74b2a80e59e32381206cce11008e501c1ea82891e89006ebe08db301c200d470987d1131e006a04fc217049e39ac0aa81a6809f013c105821704220514be0824f1cd6147c780404f809e0864be084a501c215dc2b88e8b1e0205540d390191ea203c412b8e2503c60244ac6404f894a3a2c0aa81a7031a3ad40498e591ea2027c78082b704ae03947ca40019f5e03640008edf025a013a0a2c2171cb23b92027c145009e0634750412d9f5e000476f812d028a5f041b8824f009e03840df87cf0fba06342bb857103ce3a8a096d7c100023b7c070812d034e406412780f102a6051c77a8e090462283a0a3c0e10aee15c412b81e30fba1f3c0a341539e820bcc0a9412daf823b7c000812d038a093c110828987125b0a127c21704363baa110c0e1006a051404e8f4507423be20e2c15d1ea23c0410d83a0825b0574be080011dbe04b47ca82f31bba063475a4147828a0712096c69701c200d40a28303028e20ec096809d1f7e07562d88785284a4d52096c06b042e1dbc6d9801b83aa3be2000cdcd003603646e997c11b9e085c01c8145025a375c34b83711bc20bcc00080db08d236fa096cdab028a039c04e81d51bcd00062ba85730442379c1ea809d097e00040964221871216c4b7f41e79fd63a720b5c18d1d35054e0709675031a3a8a0a3c7cd028a4e1206cc0d90fc61f340a28df7270a3b7a06cc2110aee15cc6d2404f831205aa001cfaf000a000c6fb401b894a37b2001cf8b000a006c72f804f01b2000c2528fd0823b3f84449400382aa000c0c6811d1eae3b6c75c81510c1a44243e787d1096e3f844318de909e63c1438a8fce823b0f8c08e8ec701c2093c884411d831a04740a88ede823b087407183e3095200d408e8db1221212dc0f3804d00963b44762810b09b1047610e80e307c600d40a387152b6e18343e888632d32067c27a8f21096e24ea001c4ed07da055479d8f791d920f8c10e811d000601c40788e1506721f4c0a940039d92038c10e84ed023a0f8c01a83ed0ae615c4041871f0baa19ec0a987cf0fa23f8406396990006180c7b580b1081a112a0a9cec909da0474306414787c615cc2b8871f0bad036606c8035031a088407181471d2239a473283e3043a0544abb940704ae012c735962f1cdd051e07180350092051c0a98e9b09963ae20a9c1470092038c01a85770aea024c0c481010f9a)))) (q (q (ReplayFast.packedGroup 6 0xbc2d64175ab560f2c23e86a0804708cc54a959e802f05d45a38af705361b6c31c8179163a06d42488b2d07062c2c3c985f50cbe0cfcb778471002e008c46984ed15c21704314880d0cee0bac08d818882f324dc0da8b0b2dde539c8b582db16a105d60bc829b15d608f457f86db02ea65b41dbc343157905e614d9179036a197436d86391d4a588c0bb8fa3144105d6466932109c20d34c2a854311a6220446a88990cba1b6c31c8345119e20e4575979f30da05e40ba8b3f31c2170430c8ccc873b2c649a28b28853752b41ce829b16c62d84583860515e50e765b083a106862b1214dc29b073752b45b0429b87362ca42a98b3700160a6c5a186e332362c642b78459158a0e741a183a1868a000a1cecac50cbe2c1c85d886f213e577c5a6439b8e6615a214dc54f2de20a6a1cbc8a31056589a1c4c23907fe1cecaf197f3283e237c356438586b60d144d3837b045e0c5a0cec4ad0f0e06721c1cf1308ba45fa1a5d45d0ad10ae606e82b886730b3c36f9452866314fc0b9430d8c1220547eb42b58cc20ad2185c3ff077215147109626804718e401142f3831a569a0e8c2292cf229940e88df8811b02342b442f1844a43fa172c1491cf10b5e11e81f8814b19cc05242b797222f0c147c23d16f907e60fc8c6d31f22bb20fcc28f190a5bec57682b70aa231dc242855719161bf41478c8518be150c64481f918a214f43039817190e0d34186991883f30a3c6428aed056e155c6458c5f0cd2154463b84770c9e60240fc84ed21f20ee40078c8310f217ba15bcaed056e55fc63b42b78ad20adc2888c86856f2bb41478c8520f6322c2a382b71912521cc518c50856f0a3cb7d8c84851f0a3c64585fb15d90a6e0058568851f0a3c14d8c41068e0cf41a58002851f0a6c6208c892dde23349908aed051e31dcc298c6d0aaa0adcc888c86856f322414d8c4115da5bbc4669321051e31dc379992118bd0a3e2ad828e854b4cfc1a3429b97b632245768171068e0d0c99f88d50fe20d146498bed2ff24372147cc6d2782317a08ac2370229038e07182ba843b44c41729240841f0874107927885171c244a2428989fe15340038da309cd09fe41385270649093e0e98734846363542f742219e4e5362052c245014a0a6c152420184024e546a14219a23e44541379068841b05c40cc420599020c246c241f98c9e5e520fbc06706fd079e4588b6483c7012482441c98392075628881d38ade11fc23e805283931444bd6949b2b4e17ccc8c81c5824607ea0d6c5a92179067e1a88e6c832715540d080068313569c25784ad073616da0c0c3b90d56104a0b5c403076e145ca554155a1ee4bd41e8930282a70cfc001414d86de000a0a3c141104d01ce37480730a2215bc5d584c080e7019c338864f0d3e11ecc7a85f100a61c1c2f988db0659019e16282c700ce01ca0a2c9e51a45050639f9050825f053427a41298dbe377a085c6dd26a1040e251839c81f721dc84540e98b4240c2072c143094d036639e9074818719a42224047808e3bf204fc14f0fa901763a2805c813b16540f640998d0642ca047c3dd033d01ce046857f0e69019e16282c7012e0c5416281fa809f013c02dc343067e2dd2027cb87067a311a026caf5067e2b8a016cb0b067e2d9200dc1c905ad004e3c08d9c800f13fc154400380064634003912d01fa05048f880132715001e0038003231a47c40a1801325aa006c81e802d094a158c96696af25a100b696a91f10026150c001918d02864b4c2b78459005a5c948db8fad2dae12dc25f841f259e599c966402d800646348f881431f1e3e2c85b8fef012206fc3e687cf289e3f8406196dd015e0fec3368423046e1e5c43d87f908a1006e8f88013000646340a192d500364b442b784a509fe4b3420b802d07060e14198402d87b20e5c41a96a6803747c40098003231a00b47d6801a805b001c2b192d301ea000c8c684b7097e4b3cb3383e7259a00ec1ed801b23e2004c001918d0286012444294072cea1f44105886300ea13f418592a68037062c8db4007a3e2004c001918d25ae050c0df87cd0f9e1eec7f08007096e1314967801b2cea04a48db800903164b542b5903d2d2624ec966401b8ad2001c25b92d70006463426292cf005a47c40a18013037e1f3c0ae80490036501c1058a25094a4b3496a856b2d3603d481e402d80764b3449d856a8037000c8c684a5259a0f7496c91ff2d8e01ca003c003231a47c40a18013037e1f3c7f087cd0f7615a47d6963f236e00240c592d5207a5a4c25292cc8007000c00391f1221244048968205236d004e07080132079000e0018568800f6324001c04d259e5b348f8804f00062d6c8db91ad2592006c9698151037e1f34a278007216e0254b838a452cfe099c9449267045e586c7b64007835a56040c94003809a4b3c02791f100364a9c0a7802d25a6000c04781ad2cce403cac09769259a4b4481e806700b6001a047c04d259e00b4969800323e2013c00d80592212019a016c04d259e013c0ac96a9005a22dc1bd404d809a1e8c8db9467225a03fc8f8801b2ea10136027910925a60f548f8804d009e006c896806716b639f48db4067a25a4b4c8f8803702a2501c95391f102a204bc0e3404fa3e2006c25b84cf25a613747a392ce8037038406d903d2da642da001c3df00065624968401381b6) (ReplayFast.packedGroup 6 0x8bc1a4876b32b61b841ff93d70ed219b42c1835d003e1dec00594290a861a4c2b7868708b20602117c35d006717ec36583670d964cd4383832b06f60df411790ff316a45d42b78033059117ee36594f686cf0d141b3407b87fa14f43a7807a8a4f149c61d455b80ce5ac2293cc9f0e5e149c371855b195217ec65786690dfe18d42b6854b2c46191c5c546358a4e1b8c2fd8caf0cd21bfc0bb8559194632ac2a499212c46238431a863f194a1bbc1c1455b8bf632bc33486ff0a4e18e4b1185490a962be4651855b0ad91cbe73b85268d131ba4288872d2c2615ba313c66f0c961bbcc1585992bba5e9cc5345fb95f2155c83d85fb1951146e3ed96ec83b34fa40ec44a9b12e62640ff420f99de083c6754445801e60221c2c345070a05c428d4333868a0d6cba0970f06f90b56c5193cb30110926123979f066a0ccc313824905aa1a221fac603088a16c204bc08b010a025c1fa8944841f312465f872f195e17d4107853d19ae55fc585420f841e23543978caf11a6220470584ed108a0c241668935072612b408d84a88e5f1cbc2e085cb29163372107c20f0be91cbe2fa98e111821e0c107c7d52131039612b812881bb039400881d3047e11fc23e847706fa0d741ac856928fa158425b80dd15c21da456a8acf268a2b42072c47f08fa00ce23b839906e600ca06ec9e71b46056c39789cd041e2f2441d826f01ba49cc93c80e523ad20ee84790d12196039c072c1c107c603920fac67103e90a9e0ae82a690731ce4a94483580aa16a427a84cb135613ca0c4d4ad0311079ea5681e6906752b48104013a95a004a351d4ad0d45013ea56804e809b52b402644e5a95a1392417d4ad19f520aea5690a4904752b487a4781a95a1e02410d4ad1d612076a568abe8ffb52b485447f9a95a44ea3f6d4ad20590516a5681448fd352b46ac47e7a95a644a3efd4ad11851dfea56877e8fbb52b485f47dba95a400a3ead4ad1ce51f26a5695c68f8b52b4c5647b9a95a42423dad4ad13711ecea568fb28f5f52b449847aba95a24b23d3d4ad15311e8ea568a9c8f4352b4556479fa95a365a3ccd4ad15511e5ea5689c68f1f52b44e14789a95a323a3c3d4ad188d1e16a568c7e8efb52b463a477ba95a2ce23bcd4ad18411dd6a568cbc8edf52b4694476ba95a2caa3b4d4ad15bd1d4ea568d928e6752b45f04729a95a3472390d4ad1a911c7ea568d6a8e3352b46764713a95a3322387d4ad13e51c0ea5689ee8deb52b46c146e1a95a2d12366d4ad19a91b1ea568d548d5b52b45f846aba95a319a354d4ad19391a9ea568b088d0f52b45ab4683a95a3672315d4ad193118a6a568c348c3352b46d4460da95a2d72305d4ad182d1826a568c388c0f52b46b04603a95a35ba2fad4ad19e117c6a568da08bdf52b46b345d7a95a32522ead4ad1b1d1736a568d448b6752b461845b1a95a35322d6d4ad1a4116aea568da68b5352b45f245a1a95a33a22cdd4ad1a61165ea568d868b2b52b46bf457fa95a33da2a9d4ad18151546a568b1a8a9b52b4682453fa95a315a293d4ad1959145ea568d168a1b52b45d244fda95a2dc227dd4ad178913d6a568bba89e752b45d844dda95a2b1a26cd4ad1735132ea568bd6898b52b45ee44c1a95a2d3a25fd4ad1a1d12f6a568cda805b52b401644a9a95a33c488e8b9c894f15a4153856a87d33acc1f444a3890a19b42a280d90d4e1adc4b344a186ba269a24ed4ad23091236a56979a890351f42b743d198a6072462a405580aa12345c4405bb012003cc5f405580aa12745be4055a95a01545c184a116f60f445c3853d16ee60243278b7909da144c33490f9082a0ee45c04055a95a12845bd83d1170e18e402d848117121bf425184a716fa14f45bb850532322e0422c8055181e2de2253d4ad09422dec5c48b870946329c46f87830c7206d4ae68b7480b7016c2408b8880b752b42508b7b170a1bdc5c386db0c720f4432e84a3194e588c253834700b606d45be85970a7a1704a458b76894f52b45c38b85019a128e2508b7b0a962de2250d8f915650f46a568b87091a2e241e88b830c7212845bd817716fa1aa45bc44a1a95a2e1c2468b8907a22e0c5bc958327822df447188df108a1e0cc3e94ff0db21b6c1a38b8502d614442488b7720b212aa1e8c4a107a262cc5bb43d1a95a128c5bd83d1091a2e245c387fd16f10f46a568b870dc21b6c1a383d11709128ea56848d17122e1c0bb8b7d09462ddc9a28b78894762cc250cb79093a2df42468b8909422e142ac806716f61bf42429817069a269c4ef44a1a95a12345c48b87118a4d145bd8b7709fe602224ed57f156512362408b830ce24c9c55944818bf62aca23dc5c10ac2624a225d4ad16c91116a568c39193a104c6d04437a21206ca21ac159037502f632480bc886755240fc410d821a5a5436b440f846e1fc420790dc84ff1cfc2b986fb12be28fca29827e885f078443b880d1a190f2e37a83ca885b1b7cb02954888474b0c95e841d207110662b986f51fbd0e26334838887db53f439a848d050d0a3e1478b9087cf4ac420f9038814b2394a3e80a52da10f5e045808309010ef61de97a9255d0f462f38511049d0f2e2e3868687871bf42a5805483ff62dcafe81ff07850efe091827a8707220440698e12f1604a20c4cb451e522d920bcc6a107d616c411396c322e6)) (q (ReplayFast.packedGroup 6 0x3c1ae82930ac611fca4b861d3172105414f83b3164a0e04591833b02150a4e20784ff163e0884586835d001e072459486f70a1e144c276876b0526356c2e094971aea150c2a788c1117e2cb43c1932126521d8c19d875884430724594840f09fe2c7c37b850f0a2613b43b58477001e0a4cc5f8d5b0b825e5c9f68d7507262c8c463863f0441103e2188b0d08ee193c20781f50035103e2188b0d08ee07245948b2d0de6103c21a98b315a110d6335875f0a861592207c8df0f06103a218c76b0392103421a8b1f27c60a24590853d165a1dac59486db15ce45fc493843106b22b4221ac1c906ba10d40da917e886b153c2b4435d896e1dac0e48b290db62c84a3f8543199a4f9433898d7163e0d34573876b0e720714043835d00e62b44c5f8afb16522c34168823b0db6191421a94fb164a199c2328b212d3e525c0b1801d3171119624283fd1f8110d63b586450a9e2c8429e827888632ca400f8b2d0ed62b9c2188ad10cd60d5429b8ab888632b9c00f8b2d0dfe10d4593843120b6103a21ac2c3134d10c6659876b16522b9c59686ff002e147420788d3119a22049908e0b27fa13b42a18ccd091e10c2207c40f0ed510c6184876b0db6515c440986d31c22c942e0988f316e049483b440fa67e2ae21c5c555036d02a6298838b0151102e1d48b9506ca02dc23543f192261ba427f94e1091e0fc414e85690ade11e428a43e199a633bc2a48cba87331f5411e804e86eb077c3ee4367805e0012136c35132e24e8a113c51109f1042ea4794cb0215047635a86b127a1005600a811d056218a41a18002823b0054113867b1b1a0042030c3730021005600a833b068a10e4136865d06ce018408e817286cf18ac473871884db005421c863d0c3230dcbab8cee841b0d6c0b898290419097e33d91ef216640e40e08f87071a024412d87cf1e9e48cc7f0822901620b2422e80f72579089e001867b00420dec1ad81df86860cf438c411d8e7608dc33082b10c7a4cfc371975b11aa53c412f87f10ff6226435786fb03be43748ad876d0d0a103cb6e811d07c1005600a867b06c600820c3c71f035a35b40c38cc70c0a31ca0e2c361003506b600d8363166d061e5dc871f035a35b4117993906f218e41a2873906864cfc7c588d5166e324c0c38d27183e603c6a941ad98e62ee438f86e30c8e0d0c8dd8c1f19262cda00fc01f014b08bcc9c40a38022022e043801a810b1bbc51940338bb2189a011c6df0df2582418084c080430a6c1bc401b80420054c7494290e860b0c011919700360294b6894310542009cb194021802a63a40108af10cf25d7c1bc840b00661bc4a48854f285218345938b0516822d4c56186db05a201fe1a08976804325ac005801508161aeca489429225263a43a185bf0066153c3dc86f10cf25d7c14d8021022e01fc57f86e1167e2c8457586db0ae66314168959680432ccc48c877b163e245c3ed802080ff005433c975f31d20a6c20586c929221aec4b5800b09560e4ca1480330a8601fc3439487162a0ea43ed84650f5a2d2203fc01508165244c7484850cf25d7c14d80330a9e1ee403f894d15cd01fe00a86792ebe63a4a48896b0a860ffc005829b0ade11643a04023802a63a433c9429010a022c05190548037005433c975f28521a7c8c786a1044e0a8200ac96b002a155c3b885690ad6006c21a8f4c80373ec4b8981b7004a134a00ac015286e00cc35d93e50a9e50a44b58743003616fc894802325ba4b948fa9191028601fc9d0936524d612340e2853d08ee4b840d687d680ff008c8fa8015286e1aec3a193e512d619c42df919102864b94a14912925ba153c019801b002262fc07381bf0fa607149358aa330ba490403f92e6838b123429e8ae5159e07cc58a4023802a50dc35d896b285244a43a185bf287e0714008837f2a22008c136836724024654218926e838b003c162856f038a569a00dcaff165e2cfc56a8b2115d644a41dc834f25b9005600a801b098e2d0200dc01f002a50a44b5860d15b62d4c5938b35160a19b42a2801a830b2d0429e8b1680471204a3e80230d41006e19f86e3059e061200ac96b00164d7c25082ab002a25ac00594290ade0dd40ca80f7033238c4bb4833b07324d94b87801b0e6a1a4c5778b0f0535128600a83f309410dd64b5800b0ade25ac00580f50b1600541ba819109590dd6aaa82038fb6000a00ac96b001615bc2c1819d285225ac005856f0ad2155c240854f003e41c4608845902c6168c10193e10029080e04180f7040609b200ac96b0016160c36085690a9e155c240801f031e50a4608856f08b2058c2d1907100b2082425082c92e1e503c1ba820b0e6a00548a88fed053617441c694068b472b4c56c8ad506162b422c1c18d12d6002c2b7923b06f64d6c1be44c78a9e1dc43b986c9318d12864b5800b26be50a400f84a1098e168c56044c792d650a400f84a1098e168c55d44c78ae650a400f84a10e02004427282b10c722af455a84851d1112863dc817315622b643b48ad515a208e431e83ff2f862354ae6436795a62b641dc8ad086575324c8494c6803f08bc713801f0b06002c11793d706cd007e2c1801f045e4f5c1a4995b166a2b6c5a98b41164e0cac276836786ba0d14250856f06f648ec9ad432b87fe0ee43808573090a1514263885d0bf22b0a00fc3490c1a) (q (ReplayFast.packedGroup 6 0x7d41a680a3089608041bd869306a20d14353420183a61834051806c83eb080434981f50e690806cc68693024e1a1c11088830ef6028c22587350b8209441008c1a84a3028c419844a8443028c22581270d0e0b340fa87270442094447094571af9094618a80a30896049c34386630df64edc3b3860d0a86188c769873684431704051844b024e1a1c331877b040220cc733420191c62234464810a83eb028c0fa86e70e5a1c2c127806d0c1907d616683030146112c09386870cc61bec39d84c10dca0b9c3bd824f0c1a4edc2e188e311c22234a2b955d0b4a130c17e41278e12049c128417b8d26028c225834d06aa0cac1218768824f028c22585c10bbe176c30684c10d261bfc09393b711c63c9caa484dc824f1a4c16685db098217942e080a308960d341aa8769024e0c0c18a80c106fa137419d8956824f049c34980a308960d543b483451985049e35385db0982028c225869306a21c8c26e40a3824e071427280a2826b1c1444f412780e6049c05286a6824f04442a8810b024e1b841fe93e30ef60e6c37b84850e7a006c34982d106c2022c3b4823b026a19b4c1c84c10ae2190436e95f6826b4f8c3bd81270dc2042c2a283fd0e7a1a1c2b98665077204d498284130302222420d932a826b4f8c0458174824f4f8c3bd801b0e861474c92854f07e65d8c349870d069663b41e68687021615ac1dc8b67232a431c98281270a8221cc3e795c52401044600d864f08ee07d200bc7ef002e18345a08b17268a2d7a00bc7ef03fa08043f781fd02f61fbc00b870b04422c4422e81350a860442110c7ef0a9204d422c9918802f1fbc0fe86390cbe008400b8b110a925bb41a18ab6802f4d1400b42018db21ba43778021040208845888b130a920332110c0210cbe11749a28b3d03062af2100cb1d168e2d4429e869d291905ee3f7857902f62c720fec5510312080422e81fc8403042c3f785510312117409ac13511060b9c24784ff0c5e056c37494e1096e08cc17b83f10ade09ec0788fd31c663e7458083d51f8504d6085806d026a1c2cbd686e91f963b8c1f8417b8dc609c209ac65f0cf600840fe8135044214f401682012dcd00b636d8271168e1bbc0da960b16a22c2c01681630b965bbc167817a844304d433d802103fa1b6c31c84b70e962354110889904e2261c3778b5084e313fca70817707262d1c21293bf1ac908069dc8016826b19ec01081fd0c7213fc247865f040209b437794a3163a5b9c471884b113219fc2e38b152a1205dc58883ff08a2048c09083ad026a3c2a136cb512dce237c3c182a484031b6c31c85cb087a19fc454932130aa195a0fec67b0042197c22596e711c622640fe855129465eec26041fd8cf6008422596e711c6226442583bb084225945cf83ad0b8207f43ef406d821619ec061844b0ef620cc03685510c760fec22e826d00425b9c3a083c311c61a1c4258899077610845cf83ad0b8207f605d82ab0cf61394b9f8401093a07f4100426d8216030c036855108ba18ec225877b0cbe4f04bb288e30d0e226414940fb847209b2036c0c308961dec419810b00da4f04471888d0a0a1a1c53499310b82522c260406d881a1dec37e873b0f5e19ec01086df2dce238c4708f27111a226444098c50d0e067426086370b96247c4b080fb10be1a042c483db09e2121c230821500d9067636f86ef2916194c1d483010b82177426e9773073e1b241e2876d21261da2061c10b0cbe19ec0ce827101860a7c1ae8ca70dfa238c47088df113222043c18505004210d406682a4886b1b6c31c94e708f6522a1aec35d0a0a15f21aec75f11be1e0c1ae429f8a8656a432840c384e2067431c810b053e2ccc21a8b310b86030a21ac63929161704061c0c306bb4cfc55d429f84e2067408593c111be1e0c1ae948b0b8229a414f435d84e2042c9e088df0f06238c44682a532620a7e99f8ac084e309c459d819d0216197c14f8b510dde522c32983a92baa0d742ee843186ca10a624d80aa86bb042ca738b4707fe2cec242948b0b8215846668b5907722374bf886d2853f1ce414f848515924cfc469912f15ed0a7e98f8b4684e32c2c16786e31676067431c87390216197c33d95cd11aa234c44c888104e215845a3848507fe5ed45ac8ac910de637c5a886af291652242e09893004109c631c95cd126e539c5a882db159106761388ac904e218e40ce8b1d0dc6042c32f991b168e06d458595cd11aa226446683fb228a0a7c5ac4271833a042c13884292782237c3c188e3113218e432f96ef0a4e4d1422e976506b910a69e088df0f06152c207933f157a1b8ca3f8ab6881f05f4b4f4271833a042c9e088e311be1e0c44c856104e21174bb2851d0c72197cb779099067608fc1aecb03053f005c149c7090d1109c6b7781b50a4d06760858b3b0ada4d140ce8b2e844311741fd88d5119a2114425889926425c1421483bb084225943b2941504e23bdcae18958833b06740da8afc833b1814574410b8442042c593876b15ce1fbc27f8b2d0c0a626c37f8afb068a0a4c2a193d9000e368c0ce42938ed61b8c31c888f157108860858b2704422c7c59686fd0ed61b8c39c8ae71966181457d81b5164233342b09853090a44fa110c76b02162c9c31c801b003e0d8457d8ad10a5a2b9a085c221161a103c27f8b1f0a2613b40e48b290ed6) (ReplayFast.packedGroup 6 0x3dcb8782c9258e16e434a868f018e385c96090b3054e147c77b96b32dba44ac0f6918b07f60b942c082f9265e0d0c19e8674847f594c05791b501220694859423584522992118d4b125b908862b19713037108761ad806706f9074e4cb80d080af40e402b92b0837f1e7c0f085a8835b3e2c60441a389ea0cfc5c7419b8e260cf427a415186c6006a09dc1a329910446051844a821305440df8ff30fa503765b18619067e0b3c4118aa5154255fc5f18d850c8e08e487e82db17b205940b388d5119a36543f886ef1a961ef46cf934706f261ac2f440a58392016c36d801d0a3a14f4a46920d11aa234c46688451102219c990842b02160144c8d8937014a2ceca2d84ff0d6215bc98888fb08b2640cad787e12fb100f601e80d9163a1b6c0e4801d0216152433481092dda0cec1c0837d06060d348b284ed0ade03743ed41098c8e2ada01ec10b007a191c3228ab681b3072402d8b190c8a00f408540a58a8615a427f8ccc80b72d8c052801d00b614740e940a58ab22d8c088805b00e713fc2b7405b88ee0e72028c5492dcd00f6338808b317e006c1b0803d0db601cc052801d069a4f8c0288afd2eae2b4a028d91b228500f603980a5003a006c9f18671035a2c1c1b0805b15ba2c64336823b0a7a3f5406c401d8216044400e803d0c8a066c084805102762d1c66686690fda5bb209dcaff0c8a006c1a683612eae2b52028c19b003a00f4088810900a202945a34051965e1d749e0856111c222042b4805115d5042632281090cd204ec2078585047d04ee33486451442152c28d411783f615ba084c6450db6042459d801b324a0fcc1a6822f15d2058c57e82d1067e0c82084c1b507f6191436d840d02762c2c0848ae10476045c0b184d4822f124429c861d0c4a045c34f811f801e15ba08bc4910a72101c30e853507f6191436d8739081a158cb5f901b2ed2045c0918415059e10645ac4109892219cc161821d02c614d429c85430c62101c6ad98b908b211fc90b85630b820a8c80d86d30212047c5ac8401064508765858af705a245ac0fac34117b104ee2a783f302c66494386801b069a1914a4987db0e9a04ec46a83311606167c571413b8c8a1d3419088cd0d6e0b44c308aca8223042c9f1801d081a0a245a386693192007401e86450336150c1db96ec807b0074206819b0dc20a243bd80a30896042c33493c111c600f430e864b09ba13042b8985f14921a9a01ec1110cde1dec051844b02164f04470888111c6212c46f866907f620cc3a286f30e76103401e81f5098215c432086dd265608d431984072d220f1410e86990b8204ec38d421d8146112c334873b0ae24f0446f83fb0c824cac470888111c6212c79387ab0f5e116423f845108aa0ec410e86dd0de619ec2e086971caa1c6cc698011043613c4126826b05710876c5c96e931520a1c2898f3c83eb028c22586692bf660e42ec845908a20eb4b7498a90d765b8c16195dc82231dec051844b02164f04471888d1096237c33483fb10661d1439d86870ae629a4bb283b90b8a4eb42e0845908ae13045e590430c9618cc37791290ce64c143b4841b273900760cd801d0aa21b843278477092e655c3bd839302160444a7384c08223028c22593c111c6223479386dd32ba1a1c33796210b825f1c26e401d83360074588811103ea066c5a386f308ee1b6c08598a30ade150c27684b90bda415cb7341f588ee074e2b0856a82230444588401d8db6074c00e864f08ee042c24b995707d22cec201839308ee4fb45a8863f088a62fc2f6866f0b822d641e48586803b074c58e8671003664942a7822f0e1a2b942938b152d3e63b40b1808b06c21a6c00e8ace83a7074c08581f5119a4c849e082890ad907d60e981f50db643f455b41f5867608fc19f852683a7042c33486f30db6193c23b8403092e5ff4cab95812cce11242a1875f11be1e0c9f683a320de602419d800f03a60e020cdc39b1686066c58c83e908ee100c24b8b63043a1a9446f8783291e4fb45a6419b968607d410e8b630736191439c8221160e066c56e82c3158a042c11c95cd07f619a41ca88d52f862d34c1c8b5484430e8410ec33b217208fc58341f5873664941178b07067e2bccc92822f160e0b443868b550a9e0e6c322969f292e63bc0b183f92ec22b720e9cd5b27da08c20bdc72b03a50416225866b020a1374051807d0ed2004415682af093a0d1400182550d26028c03e849d0ed2112c1aa839b0de64ed4470880d28ae22041a2807d07360e0418186df059a3f5cc708e0b05da0f8c3f5410582f61da4051844b0d260d5403e849d09ba08dc1cd86f30e761eac3d782ab058a1b7c18482cd2eda07c40fa8373276a45948f78f7d11c623840a887fb28ae2204a2982831fae1c7425d810501b60f8ca534201b012282a0fac34506f658b418b855d02b60874001417b8ed2028c225869306aa01f426e839b0de6183427293b70c7a238c470889911021a1422c8e0b027713b42b74127836a1b8203ec5110146112c0fa807d0d4e0d44349407d80fa07d41a6954480fb07d41a681270146112c349835106aa1a9c3b4824300fa04ec110407d83ea028c225869306a21a9c0bd83550ed208041a6812700fa04eeb1983452c5901f6c1983150e161b0c36a82d30e5a13a41f594c501820a8403e813b2fd5088603393f68403))))) (q (q (q (ReplayFast.packedGroup 6 0x412c936859324f1023e01d8049009a01640049187003208a41b88003058e023c17a95dd204a00d43f083cf00e20b7c88b815d24e60f7c1f192712e1e49e2047c3710006021e04c808700a900ee02680590012461c00c837100060dcc01d808f01de034c04cc35b009d023e00c8009011e0844b1791d6811f404401a8803011e481c847809100920064004837100060b7c87d80992422026c1ef83d9241212948fe409b806a1e347f096b91cb247f204cd2072022423c401803500123c743ce88f72db9023e0248019045200241b980f72e1e0b24908821f001e4824a5a83e3103d013602c829104ce00248c3804d22d241f46e58ffc809b0164148828d06be0d641338009230e00641b8800306e6013401d804e809b013404c804e809b013472582f50122409202cc371000601641ac80be80b30064004823500b2577408f8a4103a1016600c82352c9a512c02c808f0012461c04d8e9903a24664afd8aa322fa084480291930752402204dc019046a023c004944b018e026c0c580cf2e1e0744ac986bd3055033e8c395fb15463f1c02482e52e9e40dc8369117228e1f343e984b704225b6cb7c913926aa26f2063c235018e07440078fc72cea46fc11a867b238240242068108818f38cc44d8ec0811f00248c3801906e645a401d80db046a5934067908f018e062c8d28101289600244cd87c100320dcc0478311296a164cb8791fd0636481a063c00906e2031c00140db86e2000c1ac835f0099033e00c800f0469031e16f90fa811f087c108921123ae1764551403b839e19f200cc00906e2000c00c82dd23a500ae18c83988033002400c837105ba000a00cc019243600241b8800300760d6c047803b0012053c1b8802b0005023e8bb82f5009d00ee00c921b001200ec1b88003011e45dc17a8086811f00241b880c70005006601d8f091e1a00240a7837100060d3415581ef04460a3478b80192b7e069484e808f14ca0b2480f80f701220974129924f1e9e392c33684430fed023e1b8801906b600ec004800300ce023c1a1839a811f0c24043c3430d2500661b8828d03de00ec004814f0006021c1a682ab0faa013c37f801900ce077c1cc81730cd6504c11b93968033088c0f782ab08d22994164909d203e03dc0488253249e392c00c8b6e80773c3c1b88003010e023c18c80db04460a3478b82070732075c3ee8067019e11a4532910d071a380401d40dba43600240478319029e0dc4001808700aa0bd48bb80db06da00ae0d081ab035e46a4015909d1ff249446f7844f249613442b440db811e0c641b88003017f0d7c3ed408f80120dc404780bf2435031e6d1802a817f015417a91770006031c015408f84460dc41468f0f0012053c00180551e2e081c0eb82df221a033c3aa95bf034a023c05f40cf86e61c2408c94fc818f378cc649108817f000c16e909c811f036c0c581bd0f3600ee84e8f19203d00ae16f910c80130dcc8f78009207200ac01d81a5034242cc7c3918b01b606f43e787b1011d00ee015837323de46d401d918b035606bc85992c501b6025406380cf1e9e55a405f87a9020e44244189639096e4adc07684a52561033e22796cd256d031e1b9802b0076462c05ac1af0ad100ee1b991b5005647bc1b88003069a0aac09280490286040401d81b12166036cb838def012a06f4b3a866d0f9a1f4c3dd87c7100e05a425b870505a20c74bb681f1032e02d496094f52cca599c95840b58ac6129495e9005256100ee1b9812500560024c4e903880570dcc015918b23de015c0049039018e42cc06d81bd0f9e1ec43e687c70f76513c01d92c5011e46d440395690a8a127a047c18b29ca44aa01dc3730056462c8f78057001240e406390b301b606f43e687c70f760dc40018087007646d40c5912b019e12dc3ed817d0ac100ee4038ccf093d00ae015888b00560dcc8f78057001240e406390b301b606f43e6944f0fa20dcc962815923de031c85980db00ae03cc05a856b094e564c0d3822325624b1c931803b011d03ce07997a5221e00948da84410eae4ada015c56906e647bc02b80092072031c85980db037a1f343e38371005646d404a8203063205a46d180ff225500ae1b992c123de015c0049039018e42cc06d81bd0fa2218c1b8800300561f6a063c2912cad00ae08787e51b463d2425b912b256e0f54097400986e600ac8c591ef01c2002402b81c70f9e3f84056808706e2066496181a521665b747f7840d08460f9c13380f714da0294082402b86e60dc400191ef01c2002402b81c70f9e3f8411f825b246608a43e98035010e07b4063962f281e53b4931802b2b7e0d2c09e8f811e92135c26f92b70dae45742c892c6818f015c1b6901304ce372c8594057817e368c7c3400986e647bc07080ad06e2000c1af80c703824af43e687cf289e3f8411f825b246608a4095800906e2000c1b9867b07ca097a004c37323de031c95e81c10f9a513c09587cf1fc21eec1af8371001203bc85990292d66015c96287f3099a38ba095c1ab035e42cc81492c48013000c8f780e1047e096c91980ad0256002421180b08257462c8f78f87025612dc02b90b3200e034202bd2bd015a0244b5980572cce1fca063c37306be0dc400191ef01c207043e78fe1047e096c91995dd24c6012c114825d0f9a513c3e8835b006a3e047be8087069a) (ReplayFast.packedGroup 6 0x2d7a069c0670a8a023c32386690dfa148a058c37906865bb2048d3c906661b2c4a2405180a2023c323806707fe1474058837901222cd42a286f701b62d7c46280d31505036e058837900a2024459a86f7046e19b4047864700ce0ffc28e801f160a2bc41a08c090946034e2b880d30309024604783790db6019c28e81510152036c6b484850dee0244a3f80a6812308dc336806707fe023c39c809105964f241678cea81b70de40478647068660b2058c05100ce147404787150a22036c0a880a93232116407780b118e21bf437183430a3263fc62183d106b60d14229817e816319b4047864700ce0ffc39c86ff06aa21b43b3884d0a7a238c46f80bb328a17e4434933b0d6a14bccb7816301620d6c67381b3221218ba077c0670a3a02a433683ff011e35a464b81811b361414371834331fe346a06dc66d011e191c03383ff15e2036c5af801b14fa007c1b78b05013a06b206dc06700a2144428e875d0ac215a2028c06707fe1474047873901b61fbc00b8b5f01362d2cca288e300a203b61bc80e18e16089a06dc7ef0aaa023c323806732220de406386db01b602743a688cd26424d4cc908c97116a083a06dc267068a0832067c09d011d031e1bc86f32a56325a058ccd90136149a057c08f016227da053cd1b01363642033c08f014e02bc668833f014e031c03380af106e0de40478cd100360d84612823b069a1b6c275941f11b2036a057c0a7003e360418c80af01d9029e0da957f00ce3704047854f292e0fe41f98163018e033c3868a4d2926029c19d8b05162e2d4c56d82d10c8a5d82053c08f01562b0c5828b5315b60c0c245406780ce06d4053406781de03840639363003600241a68067011e2cd45828adb021608ec0798381067613ac414941f111a2364209948f16a630a45a540f3811e0dbc0a940e181c203bc58240e181de03845af40efaafe029e05380af815e023a053cb4102a2360405380ed968233446498c25018e023c3718bc10c8e46ea053c0671aa2029c0768d811a5a65cc5e040ed82a22d02053c319018e27841a780a680cf05dc5a08177178203b41ad80671b02031c0478343068a05c4649962d0492309410492651af1019e03380ed8fde05dc66881771b0203860638605011d031e0638c7a81b7023ca47874d1ae6191404d8d0281a7026c5a540cf8a9e2984af940c7aafe2bc205fc08f0e9a41bc058c09b2a49019e2af8363068a05c403340af86862f02055c38100120dea053cc2526c6360204dc0a701364d04a45822d075222e425685110a263f9c13d910a814f522c053809b0156143ccc640aba682522c11683a90bfa02ac143815d085102ae9a0948b045a0efc88540a99d0a02a2053c09b074a05ac0538e85015629f4bbd40a9aef2351a053d48b2682023c89980a701520d0c05740a9814e4d04a459133015202be9e48ac28153023c323808f0dc60e94a44809b29161704054888911be02ac53e80af1ad250546ae40af811e02bc6a391b31a7502be46493c11b3502aea45829d02b602dc05540a98dc65852053d4890136522c2e0808f013a029c5818cc5172e32e446486e30d7d029ea44811b0136522c2e0934103b6023c053864702364d040ed86e3059e2042053c08f17a62eb45db86e3059e0bbc7cf88c8813b0cfc7b8409b81361d1c247948b26821bbc62685011fce44cca99409b891e1bbc9a0948b0752313411683f7096214042818fe700e21c4405b843f0219023e04798f90c19023e04785d6813315dc0e18ecc812315c4c0a408f812216ac04783490c190246047860d1926023c30681710bde02442ca8547090a1cec38285b30cd60d543b388e106b60d149e48247066a05fc36182cb0c3e2a34cb085d4812306d4047c08f0b4216ac1a885ef0b9a65cc262408f82a21832043c5db29f25e44b33962f1431019e11794be80c70f4c95a924705c244f202dc7c50ecd00ee60d803a80b31bcc37e8186809b016c1cd400f85860b14026800f0ade11dc34b86950d1e07ec2b48059031a0d141b286cf0152029c6fc809d06ce092a02cc2c5001e15bc0fd868f0d2a11dc09181950d9e3742026c00f058a0b1c0268123022d0136c0489e680771bcc34140358dfa1df200cd9192e1e526a004c01900760d6c004837100060264184837480330dc401d803503420064114835f00ce29940cc403b806a0dc400c803b185e000c3ed83591b4608a4a1e808104020b2201dc01906e2000c3ed95bf281d00d6004803b00c645f4108804b22d201647fe80e1006a01348c3801904520dc400181bd0fc21f3c3e883cf1fc2021c047907d01223d3cb6e845b23325c3c8d0971f1fc60f748cd91952b2a464a047ce6103620b7c86f815d0ad1021e01d804d010e4e8483e4087807645a402c8ffd01c200248c381bd0f9e3f84031917d0422012c01a87e11d2a3a5c026837100060d340488e4b1e9e5b74057997d04ee09f4c1b97a3081a116c42088e323325c3c3a491a100ce00741ee9933084a0442031d62f003100ee00c962f0012021c108821f00c600ec0268059003249e4812970f24e2023c851974f01221f3c7f096b9016204b4936408f8012021c108804d043e49e479c8019045203bc16497270d1a385a043c019289600ec02680590012006411483710006023c16480f7010e01248c382f52bba40949388035200a)) (q (ReplayFast.packedGroup 6 0x27fca5b818f01f102beabf8008814b43543c040a3a6be0022045c02509b501b60a9814300e1006e72183bc802f005c00d404ba0ba16d48784049890a1844294402d809601248be4023836e0022010c59d223d005600a8732803f015426c823d0e65007602a823d09b1005e1b18009802e007400f829b0012006a00fc0170036007c38387db029a5eb200ec017011602bc00d80230012036200bc01d0046005c56480a300da528c07080b116a1005e00e8023163a008400b86e316c61ba4c8c845904e201b200bc01d163a008400b806c8043029401140178216007458e80230cbe005c22e851d00590076011801d0216030c0108177002d0086011801d0186042c24b80e1004202f406385490d8a2af2063c0cd004502f6011801d0186528c24b810b167a152413640b18d8a008203bc4ff29c201dc2b3403d91f613ba00ec0a30046072400e810b268a003c01e40a38392007428e825a80fb1bf43e540578bb60a2a004c01f0fb6008c1a6800906c2000c008836f00fa1be4166830923de015c07381bd0f9e1ec40518ab5267e447446994e5102d028e18482cd00461b6c521830d104e5394aaf407d80462b8c02a9823159501de22c8d0a80c310cc02a403188ea01dc09080310955008e011807d0161008e34980610aa2008c05188e1110201f41cd98e10b8202a2051c1110dfe4f7c3b482430422042cc9086e0804701842a886930146044405e807d0736008c0c4985480470c2436f81110dfe238c470889911025f34b0480230d0e1304247819c817b018498f855080c306d437080a302fa1dec0f381050222614c4708693090a1cec37f8a3909820ff4093865d068a066405688e31132505c3b480c706aa216c3fd87f10c761ebc3d584dd0fce08dc99780bd114a1db486e868504c21a1c109846305ba28a426480611d9105f6082840d014607f40854127820a1034088816302fa1b8414a877b002e042a082c10507fa049a082c27d09821904007840d0d260444082861709ba094c1a683550ed207ac10f95750969094e08284dd0c2e09f42608571001e044434986ff265e1da41ac8907043d04160518253020a1da213ec07d0736003c08886930dfe047c0dc82530d0e1da41aa941311c2515c18340f38c8a659a028c0f300a103b6076805081a719ec069401d803a014200bc67b002d00f601e805081b30364028426b88160142052c0a500a1087610e805082f705ec028400f801e0142042c08500a100ce019805084bf19ec3a4420f8cf6083a12ed71100a1096e16a805084ab19ec1eb417582ea01420bcc17900a107260e4805083ab075402841f783ee0142127c24f00a102be0578050800b001402840a981520142129c38f00a109463928050849b142c028424b8ab20142124c67b2ea5091e9fb8050847f41e40284235a2e60142074c0e900a1033e0678050846311ac02840cb81960142117d6e900a108a62ad805084470ecc028421f8eb60142108cee900a108366ad805084130cb402842078d720142101c67b325d080633d8a7283f73cfc02841f1b1720142021c04300a107b6cc3805083bf62fc02841d7b19e01420e9d80900a10746c548050839f5e9c02841c5a7f601420e1d8a300a106e6c1c8050835b07ec02841ab8cf6511a0d2cf5500a10686a3c80508317188c02841859ede01420c0c5d900a105ae2f5805082d3179c02841538bc601420a1c5e100a104f62ef8050826b1a4402841338d160142097c67300a104b633780508257193c028411f8c96014208cc5f300a1045e23b8050821f11fc028410d88fa0142084c69f00a1041e350805081ef08c40c340f3801e269a076c00f06b6269a068c35b02e24f241a285bb066a03b40778989065e034421b40ef868a0cd49e4832f033244247c240ed868a0d6c0b885bb0aaa172406dc1d30371034e1a293b0819f003c8ac40cb801e117a026c6ef189900860268020818f18ec15a40bf8cca0c2a058c7e9022102be33898be8153003c2f6409d8dd2163204dc54910d9023e2b795010155019e28882c080a3014404880ae80a3014465c80b100a2351c03380af0aaa64441bc805118c5019e0288cb9011e031c1bc86db01620144033851d145602a4692948719ea026c69a8bad013a0b6c05f40c7815e02c402880670a3a023c0638d470152349437e86e3067e52bc4598cf518260d7c15f40c780a232e2060c5110ad102c60a880af80a2042a053c2d10269014602880a7012263e40574091870a0244c8c40af972e02c433480670a9203045db8b6d06be02bc033808f013a5bb43718379295e0afc5d140c18cd2019c1ff808f0e7208ec1a980af176e62ec46f809d2fe502c60a88bde814f2b0c028c051011e191c033851d014e02c459a801701b6152433480c12dda03b2060c343011d02c6047864700ce03042a48669018e30742aa99110161031e33480670a92023c32380c7192633141a08c7106a20e22063c08f0c8e1554c8883792dda324c06740c182a2023c6b48c3309fe15541549911018e325c098813306f21b6c0608c9319d503061af848f00ce023c16881f500fe058c6cd81b90e220f047c680cb01820a5a053c05100ce023c2a280d301b60544619835f192633ac1a080a7057e453468d40a7811e0d0403384850e720de437186f731fe029c2b88c9705a2449a06dcadb038a) (q (ReplayFast.packedGroup 6 0x624a0ffc0dd0b1e07fc1a0823d00a9094e069825283ff03742c7910301a607fc03f853d04a702bc41741ff81ba163c06981ff0b82172ca45943883ff034c05780dd0db62e3441785492bb20c2402740dd83fe00241c280dc83ff18e4004865d04a602bc30795cd067e1814466932105aa061c27f85550ace31f45f7845906be626484f98970b8231940ff8c8d32410b5631c82532b9a233499080af30a64f04697425381a602bc16a86e306ea1f2c37f8c4481a70024061835b01a5037606e8252824b0b5c25e40a58dbe049200bc0170149020e00b8082841f005c10742dd802e5e220dfc017037d037600b80dc85b7005c1fa42d5802e0f82015c01700550b4e00b8834840b005c1024013802e004a165c0170f010b2600b86d0858f005c40e42c5802e1ff2161c0170fe90b0600b8be8828b005c0a242b9802e102215ac01708090abe00b8438855b005c6a042ab802e277a153c0170f250a9600b87d48547005c3e442a1802e1ed214fc017146d0a7600b8a3a8537005c5ce4295802e1e82149c0170f3d0a4600b8798851b005c5f94289802e3242143c017139d0a0e00b89ca84ff005c616427d802e332a13dc0171a5509de00b8c2284e3005c52a426d802e2942130c01718d1097e00b8cbe84b7005c6a54253802e33ba125c0171b09092600b85608487005c624421f802e335a10ec017184d084e00b8d568423005c6bd41fd802e32020f5c0171a65079e00b86a883ab005c30c41c9802e18220e2c0170c0506f600b85f4836f005c2f841a3802e16c20cec0170b51066e00b85968327005c5f14189802e2dca0bfc017176505f600b8bc682df005c5de416d802e33720a8c0171a71053600b8c2a8287005c6bb4137802e362a08ec2390cc609fc87385250239049ebdb8008824b0b3418486f9101a515c09482eb05fa1edc17d4121868a0d6c0b88a28822b0c2408a40d18ff2034208ac6f903e6662a088c19b0686068a07ac0370072441a077c029210a0cda068c7130c0e1df44b987788177408c7ff81371ff502c636694750e2502661d2934129160ea41168430812f03440b940498cee021a022c5710e725874166887d101202c44cf4041b1be15d404c400b859e1b7c379873b090a012419c816301b5001e00586a3001201040b1800b0bea1aa4168807f015e165c1fe80970c321be436f85b1000e180c24285450056184a003c00b00fe058c0b680970c321b7c354830902de17d431d85550326001c27f93d909ce04940988255031a011418b8377028a0aac74981ff079617c204bc5f5015e165c2e486a90c061c1424283fd0b62117405f85450be20e5cb13860910d619dc6f880870f3d010600586a9001217d402080970b921ba4c8c8511221212bc12484950271025e00580090c321b7c35486f90bea0b4403f80af0b2e0ff439f87990f4218ecc7c80db0c0616a424298c2808b18647eb88152676578c2d44041815e165c39f87990f4201fc02086190b6201141a6838b036e06cc3018543017612141dd884901b62522022c5b10c321b7c18486f905a202bc2cb873f0f321e8431d98f901b6180c2428545014e13dc4bf81ef008a1822020c07f015e165c1fe80c13232150c22c85b101de010407a80f100a706641b781b280831444c8c805300820a1c04b40ef8a2238bcbd6949b0c061c242e086d30be1036e2bb857531023af2051c5770aea3adcc398ed6808b212c44c8421075a0ee42f880452e7d002e3f7800b0145023e1fd83fd0b3501fe047807f002e16b203fc00902a2036c29380ef059e023c06d81c9174e149c19f8d1f0db6003c0578d070e7233e4c7c8c590ada1be4242807f1a3206e46888571224d03be004808f02a2036c29380af1a0e03bc2e4856d090a023c16786e3142a1ce4b7788d32f6a2e9c68c8709128a0b6c2ed8d1081df00240a8808f1a3e1b6c31c80db0a4e3164168833f2dde11c418488d309da203444082eb2c126384be6811b1a22170468c84ad2b4e1bbc2de950b2ccd023e047800901b705c41ad80ef0aaa17240b8834501860d6c2dd80da821700240b886ef068a0d6cadf817f1eca0cd2047c527011e1814293810b015e313a085c08f189619a42a483ff00aa1b8c19f873b267e08e432388d532f6588a073c1a9001103862aa8008811f14fc073808f01c21974088993711c2237ca2b933b0216154c06185272bc61432088c08f0a8602bcc88854d0a8e15b2085c53f011e0b34070865d01ce1bfc39d810b0b8202bc2a6811106065b1ccc595210ade15a428b84590a86176c2bf9937097e0ffc471982504ee2132088c5c10156143419d82b1309e045425f85db0a2d042e37f81110a4e042c18187350a1a141c28c856d0a8e02bc2a6410b81ce1bfc085411181ce1bfc1a280ab0606042ecc581f30516145a047c53f01ce1bfc3ae872910420d14061850d0aa619ac08584e10efe0ac447188e11132220434284590dbe023a085c75d104203b400440e18a7e075412580ab0ada1434070857e820b087400440e780a20d4429340e186760d1407d852681bf0424083811f2be1036606f87a4819b4c8475d93df02e5031e09581c4817b003c1bf4051869a014405e80c3069a034a05ec34d2a8a0c54189834d017a030c4d385110ade09ec12f40c39926002205ec1d503ed02c618183ec8107020c0078235025e) (ReplayFast.packedGroup 6 0x452201ac0c300320024153835f015e019c15286390e7208e4371875111aa23349a9832502c600d41368271042609ec05185e8806b08e400c800b010e07ac01a85710ae6050c0248210806b197c00597a30069021e4338019090a641c14e829f04c2028cb0e407da29a087a033c0af0012019c00580c30e72006403e807f0a7a0304109821f03d6150c11c865f113a0e541088057028501f61af82bf0015019e0058019015e05f429e807f3232030403380990a0a11cc124949b035658da03dc041001501de0fc816d1bea0532029c63900322c0c13f8df5051101062e48008803b076410f4019801200740058019015e172402086c70b361e141a8997309f5010600580c10a861724057801d0c0a007400c8c6b0dc60cfc03e401d8032002c00485c9003a00f40578cc10dfa1b8c0608543105e1f2a00ec01d007b0244004401d803202bc3664019801200f400e863900161724c8c80c108b2150c1f7807f00ce1414a4d80190b823dfc1bf403d803a0d7c00582bf018201fc2a183ee806b0afc03f401d803a030c00585c9006a1df43b7871309ea04441a8863d071100d600e800b0b920d7c0619919057e116403f80350eea1364c8a80c30f0e002c16685110cee0a1414580872e2e170404e84bd2476046c19d80b2806b002c1af82bf00fe14742e487b30e7600d41a886ab00aa08e444e87890cee0a2c04385c11e0607e201ac00b323211642e4802b0a3a1ecc32e876711c2237c42d8869267600d4af184cb2eca13ca00ec015003a1ab404b860b0dfe62f446f933b2bc613f201ac4850016144406099190dd21c24142850529d21cc4100971700fe027407883fd1cc614bc0b1805280571bfc01a401d8016007437f86fd0b921df200ec0150cba4ed44718899003a002c2e4991905a6116431e8824803b197400a93b511c6226400587090016089c3bf8688802b01440a2400b801601dc3158009015e01dc00586f50f4e1e8c0698719019a19741a8962505a2238c46f933b002a1ccc1af832702ca059c39083ff0081002e06980cd00ee002c31e801c801701dc06986df001202bc16380cd0cba1cec03d823d00560b3c02a984930e20b141a6800b007a1df424793d909fe11640c181f90dde528ca8584ab00fe046c091839307fa069c000811d059500f60058077019a01ec11e87970f1e034c36f80af058e1bcc32e873b0a8e614c24288e311c22264440833931263b642e885d30079002e03b80cd00f608f43cb878f01a6002405782c70a861554c2a800b0ef901ee066807701a61b7c00480af058e197439d87030e1e1e1c18480b10a861554c2a95d90e26238c47085d10ba6121444c88811292382c278807a816301dc069878706121c3c38186df015e0b1c066865d0e76036c38980b10a8e121447188e12bb2226444089490ba2174c7058ed909e213ba06dc0d300ee1e1c06693d908b222b403b80d309b203343c395d3097a13fc377848f09560e9ca85812327b2528c25b8309015e0b1c2e8882b04aa08041018549062e14848f6944d257d002e00588e0819b01dc06d81c503ce07540698007019a522c9a082a50b82076cc70880b0251036e03b81d503ce0c2437c80d309fe001c0268293037e250a066c0770012001c0ea81bd0e7e0b3c14997b7033615c436f86f7090a1f6443e86eb033901ee2778ede80ef033406980dd041e01dc015858e80ef01dc02a81ff00ee033406d80d3041e037436d82a704c20ffc32f8287050623349a988d504ce07d4c6f95e302ca059c2ba8577105a0d5a03bc8d31102203406680d3054e083c06d80dd0db618e403b807b00fe0a94072830908e2638417584ed0b820b7408d86772b4e42d425640e58dde194c1c1407b83fe2354422842b0a7a01dc469880d1132033406980dd054a01ec13d816f12ca0394846407b83fe14f406680d3041e037436d848500f6646c0a08163053a028a03bc0dd0df2234c44088d5113221140ff800901b60d7c06686db0c7215549ec84ff0552123c09881a7055a624c2e082dd29161bbc03b807e834f6264c4b87110952138c0d3829683ff033406982a7041e036c05780dd0db618e40fe82052b9a0cfc23888d309da2034440812905d65824c7097cd03b6046c0a185c104225ce4ad386ef074e53bca8484b281b7033406980af01ba1b6c31c820f054e07640ff823b04a60a0c14382610546163c3c588d502c6036c4bf4253819a034c107864d03ff18e405780cd01a6083c0ec82a701ba1b6c14686f92b9a0cfc184847111aa234c2768845101a220409482eb0e3a5824be681db023617040a6827f26825ce42cc93e92b4e1b3c377807f074e185c2db8e0f00ee12ca0ecc1fd0a5a0872066c0d301ba1bcc0ff88cd26421384066992103b20b041a98c3c83b307fc466932101ba0b542e098550a8613841a6800904a612a40ec425383fe233499080cd30a60374379992101a6316c65841d983fe233499080dd0de60334c9082d50b8e034c6308b02819b002405780dd05aa172c06984110b8e17040ff88cd264261542a184e1069a2dfc14780cd187e31e45f584a918b90336377825301ba07fc466932130aa150c270834d11a6220440680d300121b6c31080cd31320c247058129223a13b40ed811b03b200c216ac0dd03fe233499098550a86234c44088d511321bcc32e86db0c72)))) (q (q (ReplayFast.packedGroup 6 0x7c41586490135008602e856f07ee008428980708043001c007805700ba019c039856f07ee15ac03b80e9046a042406f861b004202bc1244021800e003c79780d70ad615bc0558345067602f40d481af0362078c07c819106d2429c8138021038e40143e98805057601ec29d85af020626dc5df8e43255d01ee003800f206639f410c4077800e15ac0558345017a003c30b8077035e06c4067914a80ef001c096856f07ee15ac007820d0492020c3e14067800e019a02ec007035a144c02e406783ae002202ecfd9000e06b40918007026a04cc6e88569035a02ac1a280bd02c206540d7832902ee4f8202bc00702f609340c5811903ee64640878133026a06b46e8808d001206a4091819480a71d8460d401582fa00545e14045859e1b8cc1f804502fa1bf4ba140459402011437b819280a31b8c0288a010a7a376414d4051843e334c5c8856f0dfa13b4216404180821b8c38282cd00860134500804502d90136208814280870b3438286e3008660fc0228049856e05f2022c4850a7a286a021c6e300862e44500829a80870b346ec89570a7a0c24669404185420b1c00f8033090a15c43729549307e21f4b0e8786807b1b7c38d900b118e14f47938d4f2a922ed201ac0091e9a055c0dd4033801604943a9401f803e002a018c0ad0322642c213401d8db615ec72a88c10c02585200ccc451a7a090a00ac6db0a664ca2005c007001600541148007001600540d280432c5e068401e801926aa07140ce807f0c9206dc2b981e70cb204bc0e482db034608dc0f993b307f60ee479287948033001c0b482e6802b001c01881b703aa002c00e8015036a066c00c826b00fd006606181c900a201040ce81e70c920ff401a4015806200540f381d50df200cc01e807f033a192400e81b7038a0104057856f0336068c04784ed003100f6003826b001500ce003801d006206dc00a804103aa002c1358459037a15cc0e281e70df2067403f8649015e066c04781a3090a15143de8019014e1c5c3694031800e003c0dc800a802b001c005811f0dde005402683a90a06575411882092f55005600e804103ce07540ce800b00fe192401e8031039200540198035036d00ce0038032806b15cc333811510361852018c00703aa002c01881b70e220212018c00703ce1be4005811f006217040c2403180161bbc0208035048a090427f80308083067411b82390392030c0de4035800e01fc01e819d0c9215cc00e800f03ce068c33297a3265620a444485a711e607bc0e4824701860d3401a403d87f6068a00ec73f008a0a82005c01d038a002c01e8303110500f60058293007a001c0f382cd033a170409e8957036e0a9406180512a42072201ec00b003a0b9c0e2400b803a07140f382cd037e0a4c0ce86430ae2075418486f900160a940618051039208dc01e81ef05f620640d18951036a066a01ec00703ce0754184800b054a030c0e482cd00a2256c0db812d0df20674a9185c12a923c9c4638e3e8017001c0f381d50df20c2437282cd033a190c2b88295052209a471a8957101e20242e085cf0b8a1fc44099353036e073c0f782ff05f6014400a81bd0016099c39f823912f604043ec8265329a073415d83870126200200ec1bf05260074020803d000e079c0ce81d504d220249a9880f0fe20b3418489570b9e066c3728571036a06f4005873f047222d44bd961d04ca038c24480932d761ffa020c01d033606d4152403d852606fc00e819b033a010401e873f008b06d40de4041800e003c37281e7059a120c37481b5085e06f44138897116a578c0b181c9069a1f0c004812f00ba07c406480ca807b001c00781e70e0a1b94166857128a6587441388090caa0c0c1bf80ab069a0d1401ad5e3037900760f386e5059a06742b8873d090a587443e88092a92170400e81d5006a012432a4035800e0cec08282a4803b1b94166830904d20bb419d82a5023600240b8819680330ee4be1885d0565002e0de819d054a540a003c01d0032002c0cd81b500320074005819b024e001a005c01d0032067400e8019001600f40de400b806a0064005801d00f60714242831905d2001c28281b6806b007400c8035000e002c04c8292806b007400c810b052500763718019003a010403d803d054e0a9401a8045068e015414d816f00ce15c42428146808b006400e8041007a0a940058045006a18e4158805300ee07e40b6853d0f7e01fc282813680a7011415882370032002c01e82a7054a18e40f0984f290a1704024c3032935011600c801d008200d431c800b03121b8c0a6807b0a220a3413b8485008901060858019054a00d4020829b04860b0c0b986e300922c0c02988d52131014e0f98573046e198400e86390fe21fec54887bd0502098a024c2370cc2007431c800b291201fc29e80f311aa233454888670d6a516c2a180c08083002c00e80490a7a0102024c6e3003218e401a82a7054a002c3a888d5119a4d4c033804900ae014a033c189055634fa024c65b0ae6007431c800b04722a44020c09900fd00760578035003208740be975b028600640fe817d006a08740048639267e007446a805102421fecbeb8210806b002c02080af00ce030c00c82a50c7200d43718751119a219c0b7817d320e05fa01ac0670186006405782a7006a09f410f825f04861b8ca8f84850a8a) (q (ReplayFast.packedGroup 6 0x1fc099845902b6020418180570b820d94367825113ce065419d8163003a41cc153801503d6084c4ab83fb0da601340c08210806f00341198057062d00be39987190a3218a2006c0af0019008610f9757043900360108543319200343d9800a801b001c02b802101560d1402c807f0a86632415c800d021e15a4289806d18de088c15a8fbd09da1704017803c804f446409c808b0329008600380ab068a0164006810f004e00dc0778065006e0924a008020806f001c01380bd31f2008428980b502c10086003800d021e016403f802101560d1402b85c1035a088c020853d009a00bc5da8f03198100be003805900fe008429e80ab068a0cec05e834d00ae17040218045187d009e00380ab068a015c02c807f00420034087833b0b82046c09181ad0446010429e8b7f009a009c0598bc2804f2dfc059828f02f9006e1628c0d0a7a0872006c00700b201fc01080ab017a003c106856f0ad6006c00681b12aea03ac013803701aa099c14c802f0f8606347f28039038e426c20e8e1e8073001c00780eb0f9a1f3c3e987e30f62201401c90a103961074a728ff68073001c7a982ba806f06c405087c3005f13fc1244027800e08b40f280df004e04bc06a400d800e02f4010800f041a15bc2b5801b07ee016403f800d2be23964116962f03ca06040178027078e00dc040815d00d100de003800f130602f4106856f0ad6006c055822301f2063c0c88037082e00e40e087cf0f623974ac594e522a500e6003800f23ee457c8f1908923b643bc07e8046806f02ac0c8818f006e45848fb936d21e627143f5403783821f3c3d8904721ca449486d8a892225006e0ac8060801b001c007800d0036012c4c180210ade016403f80ab20d6071c3e687cf0fa61eec3e387b1100a00dc85082bb057a192411b8039031e02bc1508305220e43948338e53224a436c17182d91f5a59d424f82750e0a1214c9a4039800e003c006801b1306012c83581c70fa62014055802100b215bc3e687bb006e4284a3882bc806f001c1fb807f02ba06440c684a501f20ef42ff8e49013e02ec20f82572485006e4e29221042e49fa006c0070096003c4c180210ad615bc106805900fe02ac05e84170072018c03080511ece00dc02f801b03223f94006401b979e006a01bc0ab00d60f4c01b8191145d014600380bd0042003c106856f0ad6015c02c804b0072018c030807f082e260c0558345067617040bc84cd200205d4b5e818100da124c07c818f032214e47f2846d03821f4c402806f280e116c03882bd00e63c0c3ba8051196101ce65a81f902a208f469b4071a4f6446c170921c80df01ac7a9805e80c7001c00789830ad615bc03f80bd010204fc284815902ba0034b5e802900d1003623684171ece00dc035805f001a0854915405f800e003c93d8f23243900e62b78513000e01640258039001e081c4c1856b0ade083403f80bd00c212947b38fe5006e12640e3806b0fa62154237844724fa3c8c90f4039800e003c103807f130615ac2b7820d017a01bc03084a51fca00dc0e3806b042a086c3e99095245a215477f4037800e3f940e387d310aa018c01b803900be441477f905e80c7001c7f281c70f9e1ec43e98f67015602f4a03892f08b6018c0c7807121c637bc8324071ad6a562c8aa406f8a2615ba034c0b900c7039c0ca404b800e00842b7805900fe02ac007843b00d2018c139909b2056105c02580710a2601ba038d465239501be00380bd0042003c106856f0ad601847fa8059087601a4055806304e6426c815807f082e012c20e8e1f031e260c103904d07a6455c8f2404b800e43bc103804a80c7018c03f4069800e003c2b5856f041a016403f80ab017a04fc0308fe500c70644252839080c306bc26781130491016600380ab001e103408b80c703be04b4ad19797016e59340c781911cb24e444c1805900c209cc037909b0876421c81591a323ca119c04a85b5109e04fca27901900f20312030c00700c201a40a490b120c6448c870844701b10186003800f1306071c3e9885500c2018c95b4061800e003c4c181c70fa620143e887cd215a42bc93f922f236203d44d989c5224a02546f782bd01fe1e440ee83af0eed0166003800f022e031c0ef95a32c9a260c0969797272239640558191031e04ac206806100b2053c0e387d3100a01c485089c520ce0aec13780cf222501c6003800f1306071c3e98855137a119a02cc007081a04ac08b80c7001e077cad1964d0156063c0c897971cb204b49c880610386150c0e9834500ae09cc84d843b20561134025830f1ce2096c65d8baf182a133c02c851880c3001c007803702960b840308273213610ec84185b52399018600382e10296003c4c181c70fa62154030924f00c7001cc9d4061800e003c8d39097243e5c1c13780cf2431008600380ab001e008408b80c703be04b4ad197972c9a064472c93910c5a260c1b48a87204e429c7978063280d0086010800880a717dc5cc403b801600ec02d4041800e002c0b5815301560d1405e834d00ae170400f803300a6004a010c00700fe00840b58fbd01560d1405e834d00ae02bc0eb804100160b1c162801f013620aa020c007015e01fc010816b1f7a02ac1a2833b017a0d3402b85c10dc61d4446a88d31e4e515c03082cd008263e40c38fd7061259b4376405d858e) (ReplayFast.packedGroup 5 0x42b480a9015600547a5819109fe144c0138017b13a002200ac015000e00042b484ff00ce02ac1a280af069a0034054807f02e60b1416786e3002e006c60688610311005e003800d015201fc03380ab068a0b1432286e302e60b3c000856909fe0cec057834d0062046cc2c8194802b00042b484ff00ce02ac1a280af002a005c15c8019001600ac0174019800e003415c80ab068a0cec054807f0dc614f400e8bc31a5e1acc1254017800e019c0558345067602bc1a6800d015201fc36f80170c8a14f4164866d076a008200bc007000215a427f806701560d1419d80af069a0034054807f00160b1c00f882b00561ecc02d88b30c9208dc471878712a20c247ba4015800e0034000856909fe02ac1a280af069a02a403f8017002a01740054015800e1b7c055834506760034007834d015201fc322875104f2234c466880d2642005400c4017815e0ae498b40159a7a0c24094829b206a4a02000c009000e003400781070ac6150c1a6810d021e02a403f80ed015e38bc1af81a9002a046c00080ab033201d4115822509b600a41e2800503a208fc7de803300620cfc0888375054a2e340278017135605ca019c2c7003e0b1400981e9007500060038015023602bc150835f001a003c08385631c5e03b42a1834d015201fc19d836f032200c4005808f058e007c415802b058a1f14324802f00b608dc04d883f11c6228420f80008063001c00686e3003a0b3c01888612bc614f4413880d05de076c0f0825d009900c63228055006214f40244031859e1b8cc4186ed0612014a00ac00703520d7c006800f020e158c71780af01da150c1a6810d015201fc0cb8195067602b426d8029078a0054371801d059e00cc02a8007001a02a4007810709b600a419d810d08b201fc25695a720360eac11784830b0200c442180a510722f52018c645015a00c4bec83fb175100ce00380a900fe1914007810704720c7c41484ad0fe261a4002401d82e6007403e827c803b1914c1681871402334a00ac007001a003c083856308b202a403f800b011e0b1c00f882b00561924c5e88e3108a00c2006c007001a00dc040815f02b6074c00a836f13cd0056003800d006e057c0e9807f00ae02bc00a808f001615a42a1856f08b2003c2e089a706fa007c415833b003a00cc0c080130da60024717877d033e1c4a00ec007001e0df419d800d00ae02bc00a89a7003e0c0c2e08f0312ae0b343c34015801a00dc0af856901c2001c02b801d030e00dc006815f0ad2092407686e30a86074c03f83030b820dd4a57801504963cd466980fb18f900760038037011200340af85690ade0924076854303a6))) (q (ReplayFast.packedGroup 3 0x158c2a1800106fa0cec4d3810f08b202a403f8163294206340fd80e105e612b4b33822f015e005436f8c6f00161914295801d0592371c0ec400b80160b1c41580d1017e004a00ac007001a003c00081070006158c05e813b021e52841be818d134e0384256966703f60abc07b4003800e003c00080bd001a041c0f6856902be0bc412380031f6213fc01a40038046002411084ff1eed0006000856909fe001c006800f020e00042b4801506de02a408790ff13ce08ac0579109002e443c00480ed0006002c00f87b304b1000e00380af001a02a403f86e3000604441529917105d005e00b8198802b001c006800f020e) (q (ReplayFast.packedGroup 2 0x93a000c007001a02a40078107000202f4001800b000a158c0ab8e63032a136c01294c71c5e04e2002c007001a003c0548001017a000c0058007020e158c086810f00fe07b400880091c5e06ccaba819500ea082c1158225048e00b4b8980292d7e00145e78155007e0dacb35400b800e003400781070006) (ReplayFast.packedGroup 0 0x1c00680010a22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35643 : (runProg 6 (evenMask 217) (s35643,get4 s35643 0) p35643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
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
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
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
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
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
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6073 := (m.poolC false [6, 34] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [6, 51] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 34] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h48 h64 h78 h80 h86 h90 h91 h96 h103 h106 h112 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35643 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,(R Z6779 u80 80),(R u1 Z5 1)⟩,⟨(R Z964 u91 91),Z4482,(R (R (R Z7473 u64 64) u80 80) u128 128),(R Z964 u91 91)⟩,⟨(R u117 Z1903 117),Z5231,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2721 53),Z6034,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z168 68),Z3778,(R (R Z6931 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1152,Z4694,(R Z7639 u110 110),Z1152⟩,⟨(R Z2079 u103 103),(R Z5487 u91 91),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R Z2881 u64 64),Z6201,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4052 u15 15) u86 86),Z7084,(R u1 Z398 1)⟩,⟨Z1367,(R Z4973 u15 15),(R (R Z7822 u64 64) u128 128),Z1367⟩,⟨(R u106 Z2271 106),Z5679,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z3013 57),Z6381,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z638,Z4220,(R (R Z7237 u64 64) u128 128),Z638⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z5097 u86 86) u91 91),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2560,Z5834,Z2560,Z2560⟩,⟨Z3327,(R (R Z6532 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3586,Z6809,(R u65 Z26 65)⟩,⟨(R u68 Z999 68),(R Z4530 u103 103),Z7506,(R u68 Z999 68)⟩,⟨Z1943,Z5283,Z1943,Z1943⟩,⟨(R u117 Z2742 117),Z6077,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3806,Z6969,(R u65 Z212 65)⟩,⟨Z1177,Z4725,(R (R Z7686 u64 64) u128 128),Z1177⟩,⟨(R u106 Z2171 106),Z5523,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z2910 u128 128),Z6241,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4100 u15 15),(R (R Z7117 u64 64) u128 128),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1470,(R (R Z5004 u15 15) u103 103),Z1470,Z1470⟩,⟨Z2302,Z5707,Z2302,Z2302⟩,⟨Z3087,Z6421,Z3087,Z3087⟩⟩,⟨⟨Z743,(R Z4316 u91 91),(R (R Z7292 u64 64) u128 128),Z743⟩,⟨(R u106 Z1746 106),(R Z5132 u86 86),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2613,Z5868,Z2613,Z2613⟩,⟨Z3378,Z6601,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3671,Z6856,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1062 117),Z4592,(R (R Z7538 u64 64) u128 128),(R u117 Z1062 117)⟩,⟨(R Z1976 u110 110),(R Z5425 u91 91),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2759 53),Z6117,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3859,(R (R Z7015 u64 64) u128 128),(R Z302 u15 15)⟩,⟨(R u96 Z1216 96),(R (R Z4916 u15 15) u86 86),(R (R Z7726 u64 64) u128 128),(R u96 Z1216 96)⟩,⟨Z2202,Z5551,Z2202,Z2202⟩,⟨(R u121 Z2933 121),(R (R Z6292 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4134 u86 86),(R (R Z7157 u64 64) u128 128),(R u4 Z548 4)⟩,⟨Z1509,(R Z5032 u15 15),Z1509,Z1509⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),(R Z5746 u103 103),(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6457,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R Z4360 u91 91),(R (R Z7391 u64 64) u128 128),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1799,(R Z5168 u86 86),Z1799,Z1799⟩,⟨Z2666,Z5954,Z2666,Z2666⟩,⟨Z3427,(R (R Z6650 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3726,Z6889,(R u4 Z152 4)⟩,⟨Z1099,Z4638,Z7586,Z1099⟩,⟨Z2040,(R (R Z5459 u91 91) u103 103),Z2040,Z2040⟩,⟨(R u53 Z2810 53),(R (R Z6166 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3883,Z7057,(R u4 Z345 4)⟩,⟨(R u26 Z1302 26),(R Z4936 u15 15),(R (R Z7786 u64 64) u128 128),(R u26 Z1302 26)⟩,⟨Z2235,Z5578,Z2235,Z2235⟩,⟨(R u57 Z2951 57),(R (R (R Z6346 u64 64) u80 80) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z595 u80 80),(R Z4179 u86 86),(R Z7196 u80 80),(R Z595 u80 80)⟩,⟨(R u96 Z1588 96),(R Z5054 u15 15),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2453 u103 103),Z5809,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨(R Z3233 u64 64),(R (R Z6492 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u26 Z882 26),Z4400,(R (R (R Z7433 u64 64) u80 80) u128 128),(R u26 Z882 26)⟩,⟨(R u4 Z1837 4),(R Z5190 u86 86),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2698,Z5993,Z2698,Z2698⟩,⟨Z3495,(R (R Z6712 u64 64) u128 128),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3563,(R Z6787 u80 80),(R u1 Z12 1)⟩,⟨(R Z969 u91 91),Z4498,(R (R (R Z7482 u64 64) u80 80) u128 128),(R Z969 u91 91)⟩,⟨(R u117 Z1917 117),Z5249,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2725 53),Z6045,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3786,(R Z6938 u80 80),(R u68 Z172 68)⟩,⟨Z1157,Z4702,(R (R Z7651 u64 64) u128 128),Z1157⟩,⟨(R u57 Z2099 57),(R Z5497 u91 91),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2885 u64 64),Z6210,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4064 u15 15) u91 91),(R Z7091 u110 110),(R u65 Z418 65)⟩,⟨(R u26 Z1398 26),(R Z4977 u15 15),(R (R Z7832 u64 64) u128 128),(R u26 Z1398 26)⟩,⟨(R u112 Z2275 112),Z5693,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u121 Z3027 121),(R (R Z6397 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z651,Z4232,Z7246,Z651⟩,⟨(R u65 Z1689 65),(R (R Z5101 u86 86) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,Z5855,Z2582,Z2582⟩,⟨Z3339,Z6562,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3594,Z6823,(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),(R Z4538 u103 103),Z7512,(R u68 Z1008 68)⟩,⟨Z1948,Z5298,Z1948,Z1948⟩,⟨(R u117 Z2747 117),(R Z6085 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3826,Z6980,(R u65 Z219 65)⟩,⟨Z1181,Z4729,Z7699,Z1181⟩,⟨(R u106 Z2182 106),Z5528,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2917 57),Z6250,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4108 u15 15),Z7126,(R Z514 u15 15)⟩,⟨Z1476,(R (R Z5009 u15 15) u103 103),Z1476,Z1476⟩,⟨Z2316,(R Z5723 u103 103),Z2316,Z2316⟩,⟨Z3094,Z6425,Z3094,Z3094⟩⟩,⟨⟨Z747,(R (R Z4328 u91 91) u103 103),(R (R Z7319 u64 64) u128 128),Z747⟩,⟨(R u106 Z1755 106),(R (R Z5140 u86 86) u103 103),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2639,Z5872,Z2639,Z2639⟩,⟨Z3385,Z6617,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3683,(R (R Z6862 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),Z4610,Z7550,(R u117 Z1069 117)⟩,⟨Z1986,(R Z5430 u91 91),Z1986,Z1986⟩,⟨(R u53 Z2763 53),Z6126,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z315,Z3866,(R (R Z7026 u64 64) u128 128),Z315⟩,⟨(R Z1231 u86 86),(R (R Z4920 u15 15) u86 86),(R (R Z7740 u64 64) u128 128),(R Z1231 u86 86)⟩,⟨Z2212,Z5557,Z2212,Z2212⟩,⟨(R u121 Z2937 121),(R Z6305 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4154 u86 86),(R (R Z7171 u64 64) u128 128),(R u4 Z557 4)⟩,⟨(R u78 Z1536 78),(R Z5042 u15 15),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2415,(R Z5750 u103 103),Z2415,Z2415⟩,⟨Z3158,Z6468,Z3158,Z3158⟩⟩,⟨⟨Z811,(R Z4364 u91 91),(R Z7400 u80 80),Z811⟩,⟨Z1815,(R Z5178 u86 86),Z1815,Z1815⟩,⟨Z2674,Z5965,Z2674,Z2674⟩,⟨Z3445,(R (R Z6670 u64 64) u128 128),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3735,(R Z6897 u110 110),(R u4 Z156 4)⟩,⟨Z1130,Z4646,Z7599,Z1130⟩,⟨(R Z2052 u48 48),(R (R Z5463 u91 91) u103 103),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u53 Z2820 53),(R Z6173 u80 80),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z3898 u15 15),(R Z7068 u80 80),(R u4 Z352 4)⟩,⟨(R u26 Z1310 26),(R (R Z4957 u15 15) u91 91),Z7797,(R u26 Z1310 26)⟩,⟨Z2239,Z5582,Z2239,Z2239⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6351,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4184 u86 86),(R (R (R Z7201 u64 64) u80 80) u128 128),(R (R Z620 u14 14) u15 15)⟩,⟨Z1595,(R Z5059 u86 86),Z1595,Z1595⟩,⟨(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),Z5813,(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128)⟩,⟨Z3256,Z6501,Z3256,Z3256⟩⟩,⟨⟨(R Z914 u90 90),Z4408,(R Z7439 u80 80),(R Z914 u90 90)⟩,⟨(R u68 Z1853 68),(R (R Z5211 u91 91) u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2704,Z6002,Z2704,Z2704⟩,⟨Z3503,(R (R Z6730 u64 64) u128 128),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3570,(R (R (R Z6792 u64 64) u80 80) u128 128),(R u1 Z16 1)⟩,⟨(R u4 Z978 4),Z4508,(R (R (R Z7488 u64 64) u80 80) u128 128),(R u4 Z978 4)⟩,⟨Z1929,(R Z5263 u103 103),Z1929,Z1929⟩,⟨(R u53 Z2731 53),Z6053,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3793,Z6946,(R u1 Z176 1)⟩,⟨Z1163,Z4714,(R (R Z7666 u64 64) u128 128),Z1163⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5502 u91 91),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2897,Z6225,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z427 65),(R Z4076 u15 15),Z7098,(R u65 Z427 65)⟩,⟨(R Z1419 u32 32),(R Z4994 u15 15),(R (R (R Z7845 u64 64) u110 110) u128 128),(R Z1419 u32 32)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z5697,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R u121 Z3039 121),Z6401,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4240,(R (R Z7264 u64 64) u128 128),(R u78 Z695 78)⟩,⟨Z1706,(R Z5107 u86 86),Z1706,Z1706⟩,⟨Z2601,Z5859,Z2601,Z2601⟩,⟨Z3353,(R (R Z6568 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,Z6831,(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),(R Z4544 u103 103),(R Z7518 u110 110),(R u68 Z1015 68)⟩,⟨Z1957,Z5308,Z1957,Z1957⟩,⟨(R u117 Z2751 117),(R (R Z6098 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3830,Z6990,(R Z250 u14 14)⟩,⟨Z1186,(R (R Z4904 u15 15) u86 86),(R (R Z7711 u64 64) u128 128),Z1186⟩,⟨(R u106 Z2186 106),(R Z5533 u103 103),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2921 57),Z6266,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z526,(R Z4115 u15 15),(R (R Z7144 u64 64) u128 128),Z526⟩,⟨Z1495,(R Z5023 u15 15),Z1495,Z1495⟩,⟨Z2336,(R Z5730 u103 103),Z2336,Z2336⟩,⟨(R Z3101 u128 128),Z6440,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z751,(R Z4340 u91 91),Z7347,Z751⟩,⟨Z1770,(R (R Z5146 u86 86) u103 103),Z1770,Z1770⟩,⟨Z2649,(R Z5894 u80 80),Z2649,Z2649⟩,⟨Z3413,(R (R Z6626 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3690,Z6872,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1081,Z4617,(R (R Z7565 u64 64) u128 128),Z1081⟩,⟨Z1998,(R Z5448 u91 91),Z1998,Z1998⟩,⟨(R u117 Z2784 117),Z6142,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z330 u103 103),Z3875,(R (R Z7036 u64 64) u128 128),(R Z330 u103 103)⟩,⟨(R u57 Z1248 57),(R (R Z4926 u15 15) u103 103),(R (R Z7758 u64 64) u128 128),(R u57 Z1248 57)⟩,⟨Z2224,Z5562,Z2224,Z2224⟩,⟨(R u121 Z2942 121),(R Z6321 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4166 u86 86),Z7177,(R u4 Z564 4)⟩,⟨Z1566,(R Z5046 u15 15),Z1566,Z1566⟩,⟨(R u112 Z2431 112),Z5792,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3183,Z6473,Z3183,Z3183⟩⟩,⟨⟨(R u65 Z843 65),(R Z4368 u91 91),(R (R Z7407 u80 80) u110 110),(R u65 Z843 65)⟩,⟨(R u4 Z1822 4),(R Z5182 u86 86),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2683,Z5974,Z2683,Z2683⟩,⟨Z3471,(R (R Z6685 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3741,Z6903,(R u68 Z160 68)⟩,⟨Z1137,Z4678,(R (R Z7622 u64 64) u128 128),Z1137⟩,⟨(R Z2056 u48 48),(R Z5477 u91 91),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2834 117),Z6182,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z3914 u91 91),(R Z7075 u80 80),(R u68 Z367 68)⟩,⟨Z1346,(R (R Z4962 u15 15) u91 91),Z7806,Z1346⟩,⟨Z2252,Z5586,Z2252,Z2252⟩,⟨Z2999,Z6358,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z628 78),(R Z4196 u91 91),Z7209,(R u78 Z628 78)⟩,⟨(R u96 Z1634 96),(R Z5071 u86 86),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5823,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3260 u128 128),Z6510,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z922,Z4414,(R (R (R Z7452 u64 64) u80 80) u128 128),Z922⟩,⟨(R u68 Z1860 68),(R Z5220 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2709,Z6018,Z2709,Z2709⟩,⟨Z3531,(R (R Z6747 u64 64) u128 128),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3577,Z6800,(R u65 Z22 65)⟩,⟨(R u4 Z986 4),(R Z4518 u103 103),Z7494,(R u4 Z986 4)⟩,⟨Z1937,(R Z5267 u103 103),Z1937,Z1937⟩,⟨(R u117 Z2738 117),Z6069,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3799,Z6953,(R u65 Z202 65)⟩,⟨Z1172,Z4721,(R (R Z7677 u64 64) u128 128),Z1172⟩,⟨(R u121 Z2126 121),(R Z5506 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2906 u128 128),(R (R Z6232 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z436,(R Z4087 u15 15),Z7107,Z436⟩,⟨Z1447,(R Z4999 u15 15),(R (R (R Z7851 u64 64) u110 110) u128 128),Z1447⟩,⟨(R u112 Z2285 112),Z5701,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3072,Z6410,Z3072,Z3072⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z4248,(R (R Z7282 u64 64) u128 128),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1735,(R Z5112 u86 86),Z1735,Z1735⟩,⟨Z2608,Z5863,Z2608,Z2608⟩,⟨Z3372,Z6593,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3641,(R (R Z6838 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4550 u103 103),(R Z7527 u110 110),(R u53 Z1032 53)⟩,⟨(R Z1971 u110 110),Z5312,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2755 53),Z6106,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3839,Z7003,(R Z277 u86 86)⟩,⟨Z1205,(R (R (R Z4910 u15 15) u86 86) u103 103),(R Z7719 u110 110),Z1205⟩,⟨Z2191,(R Z5538 u103 103),Z2191,Z2191⟩,⟨(R u57 Z2929 57),Z6285,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4120 u15 15),(R (R Z7151 u64 64) u128 128),(R Z543 u91 91)⟩,⟨Z1499,(R Z5027 u15 15),Z1499,Z1499⟩,⟨(R Z2346 u110 110),(R Z5742 u103 103),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6448 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z755 u80 80),(R Z4350 u91 91),(R (R Z7369 u64 64) u128 128),(R Z755 u80 80)⟩,⟨Z1782,(R Z5162 u86 86),Z1782,Z1782⟩,⟨Z2661,Z5918,Z2661,Z2661⟩,⟨Z3420,Z6634,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3718,(R (R Z6882 u64 64) u128 128),(R u4 Z145 4)⟩,⟨Z1090,Z4626,Z7576,Z1090⟩,⟨Z2030,(R Z5453 u91 91),Z2030,Z2030⟩,⟨Z2806,Z6158,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z335 4),Z3879,Z7046,(R u4 Z335 4)⟩,⟨(R u26 Z1290 26),(R Z4932 u15 15),(R (R Z7768 u64 64) u128 128),(R u26 Z1290 26)⟩,⟨Z2230,Z5573,Z2230,Z2230⟩,⟨Z2946,(R Z6337 u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z581 68),(R Z4172 u86 86),(R Z7184 u110 110),(R u68 Z581 68)⟩,⟨(R u96 Z1581 96),(R Z5050 u15 15),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2439,Z5804,Z2439,Z2439⟩,⟨(R (R Z3208 u110 110) u128 128),Z6486,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z859,Z4386,(R Z7423 u80 80),Z859⟩,⟨(R u4 Z1831 4),(R Z5186 u86 86),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2693,Z5982,Z2693,Z2693⟩,⟨Z3483,(R (R (R Z6700 u64 64) u110 110) u128 128),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3756,Z6911,(R u68 Z164 68)⟩,⟨Z1143,Z4686,(R (R Z7632 u64 64) u128 128),Z1143⟩,⟨(R u112 Z2071 112),(R Z5483 u91 91),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u117 Z2847 117),Z6188,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z384 u80 80),Z3966,(R Z7080 u80 80),(R Z384 u80 80)⟩,⟨Z1361,(R Z4967 u15 15),(R (R Z7816 u64 64) u128 128),Z1361⟩,⟨(R Z2266 u42 42),(R Z5662 u103 103),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3003 57),Z6373,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4208,Z7220,(R u78 Z633 78)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R (R Z5091 u86 86) u91 91) u103 103),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5828,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3319,Z6525,Z3319,Z3319⟩⟩,⟨⟨Z941,Z4420,(R Z7462 u80 80),Z941⟩,⟨Z1871,Z5226,Z1871,Z1871⟩,⟨Z2715,(R (R Z6026 u64 64) u128 128),Z2715,Z2715⟩,⟨Z3539,Z6753,Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3547,(R Z6781 u80 80),(R u1 Z8 1)⟩,⟨Z966,Z4490,(R (R Z7475 u80 80) u110 110),Z966⟩,⟨(R u117 Z1905 117),Z5232,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2722 53),Z6036,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z169 68),Z3780,(R Z6932 u80 80),(R u68 Z169 68)⟩,⟨Z1153,Z4698,Z7641,Z1153⟩,⟨Z2083,(R Z5494 u91 91),Z2083,Z2083⟩,⟨Z2882,Z6205,Z2882,Z2882⟩⟩,⟨⟨(R u1 Z401 1),(R Z4054 u15 15),Z7087,(R u1 Z401 1)⟩,⟨Z1394,(R Z4974 u15 15),(R (R Z7826 u64 64) u128 128),Z1394⟩,⟨(R u106 Z2272 106),Z5683,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z3014 57),Z6382,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z639,Z4222,Z7238,Z639⟩,⟨Z1659,(R (R Z5098 u86 86) u91 91),Z1659,Z1659⟩,⟨Z2576,Z5835,Z2576,Z2576⟩,⟨Z3331,Z6533,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3589,Z6812,(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),(R Z4532 u103 103),(R Z7508 u110 110),(R u68 Z1002 68)⟩,⟨Z1944,Z5284,Z1944,Z1944⟩,⟨(R u117 Z2743 117),Z6078,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3808,(R (R Z6970 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1178,Z4726,(R (R Z7687 u64 64) u128 128),Z1178⟩,⟨(R u106 Z2176 106),Z5524,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2911 u128 128),Z6245,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4102 u15 15),Z7121,(R u106 (R u78 Z479 78) 106)⟩,⟨Z1471,(R (R Z5006 u15 15) u103 103),Z1471,Z1471⟩,⟨Z2304,(R Z5719 u103 103),Z2304,Z2304⟩,⟨Z3088,Z6422,Z3088,Z3088⟩⟩,⟨⟨Z744,(R Z4322 u91 91),(R Z7296 u80 80),Z744⟩,⟨(R u106 Z1749 106),(R Z5134 u86 86),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2623,Z5869,Z2623,Z2623⟩,⟨Z3380,Z6606,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3674,Z6857,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),Z4598,Z7540,(R u117 Z1064 117)⟩,⟨Z1981,(R Z5427 u91 91),Z1981,Z1981⟩,⟨(R u53 Z2760 53),Z6118,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3860,(R Z7018 u110 110),(R Z303 u15 15)⟩,⟨(R u96 Z1217 96),(R (R Z4917 u15 15) u86 86),(R (R (R Z7729 u64 64) u110 110) u128 128),(R u96 Z1217 96)⟩,⟨Z2204,Z5554,Z2204,Z2204⟩,⟨(R u121 Z2934 121),(R Z6293 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4142 u86 86),(R Z7159 u110 110),(R u4 Z551 4)⟩,⟨(R u26 Z1518 26),(R Z5033 u15 15),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2401,(R Z5747 u103 103),Z2401,Z2401⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6461,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R Z4361 u91 91),(R (R Z7397 u64 64) u128 128),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1805,(R Z5169 u86 86),Z1805,Z1805⟩,⟨Z2667,Z5958,Z2667,Z2667⟩,⟨Z3428,(R (R Z6652 u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3727,Z6890,(R u4 Z153 4)⟩,⟨Z1100,Z4640,(R (R Z7587 u64 64) u128 128),Z1100⟩,⟨Z2042,(R (R Z5460 u91 91) u103 103),Z2042,Z2042⟩,⟨(R u53 Z2817 53),(R (R Z6168 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3884,Z7061,(R u4 Z346 4)⟩,⟨(R u26 Z1303 26),(R (R Z4952 u15 15) u91 91),(R (R Z7790 u64 64) u128 128),(R u26 Z1303 26)⟩,⟨Z2236,Z5579,Z2236,Z2236⟩,⟨(R u57 (R u26 Z2953 26) 57),(R (R (R Z6348 u64 64) u80 80) u128 128),(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨Z599,(R Z4180 u86 86),(R Z7197 u80 80),Z599⟩,⟨(R u96 Z1589 96),(R Z5055 u15 15),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u112 Z2485 112),Z5810,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨(R Z3234 u64 64),Z6493,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z887,Z4402,(R Z7436 u80 80),Z887⟩,⟨(R u4 Z1838 4),(R Z5191 u86 86),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2699,Z5994,Z2699,Z2699⟩,⟨Z3498,(R Z6716 u80 80),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3564,(R (R Z6789 u80 80) u110 110),(R u1 Z13 1)⟩,⟨Z970,Z4502,(R (R Z7484 u80 80) u110 110),Z970⟩,⟨(R Z1919 u103 103),Z5256,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2726 53),Z6046,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3787,(R Z6940 u80 80),(R u68 Z173 68)⟩,⟨Z1158,Z4704,(R (R Z7659 u64 64) u128 128),Z1158⟩,⟨(R u57 Z2100 57),(R Z5498 u91 91),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2891,Z6213,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z421 65),(R Z4066 u15 15),Z7093,(R u65 Z421 65)⟩,⟨Z1403,(R Z4978 u15 15),(R (R (R Z7839 u64 64) u110 110) u128 128),Z1403⟩,⟨Z2276,Z5694,Z2276,Z2276⟩,⟨(R u121 Z3028 121),(R (R Z6398 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4234,(R (R Z7247 u64 64) u128 128),(R u78 Z683 78)⟩,⟨(R u65 Z1692 65),(R Z5103 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,Z5856,Z2585,Z2585⟩,⟨Z3341,(R (R Z6565 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R Z6825 u110 110),(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),(R Z4539 u103 103),Z7514,(R u68 Z1010 68)⟩,⟨Z1949,Z5302,Z1949,Z1949⟩,⟨(R u117 Z2748 117),Z6092,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z225,Z3827,(R (R Z6981 u64 64) u128 128),Z225⟩,⟨Z1182,Z4730,(R (R Z7704 u64 64) u128 128),Z1182⟩,⟨(R (R u106 Z2183 106) u110 110),Z5529,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u57 Z2918 57),Z6254,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4112 u15 15),(R (R Z7127 u64 64) u128 128),(R Z515 u15 15)⟩,⟨Z1481,(R (R Z5010 u15 15) u103 103),Z1481,Z1481⟩,⟨Z2319,(R Z5724 u103 103),Z2319,Z2319⟩,⟨Z3098,Z6426,Z3098,Z3098⟩⟩,⟨⟨Z748,(R Z4334 u91 91),(R Z7328 u110 110),Z748⟩,⟨Z1761,(R (R Z5142 u86 86) u103 103),Z1761,Z1761⟩,⟨Z2645,Z5874,Z2645,Z2645⟩,⟨Z3388,Z6621,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3684,(R Z6865 u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1070 u86 86),Z4612,(R (R Z7551 u64 64) u128 128),(R Z1070 u86 86)⟩,⟨Z1988,(R (R Z5443 u91 91) u103 103),Z1988,Z1988⟩,⟨(R u117 Z2780 117),Z6130,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z321,Z3868,(R (R Z7030 u64 64) u128 128),Z321⟩,⟨Z1235,(R (R Z4922 u15 15) u91 91),(R Z7744 u110 110),Z1235⟩,⟨Z2219,Z5558,Z2219,Z2219⟩,⟨(R u121 Z2938 121),(R Z6310 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4156 u86 86),(R (R Z7172 u64 64) u128 128),(R u4 Z560 4)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R Z5043 u15 15),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2418,(R Z5751 u103 103),Z2418,Z2418⟩,⟨(R Z3179 u64 64),Z6469,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4365 u91 91),(R Z7403 u80 80),(R u1 Z814 1)⟩,⟨(R Z1816 u103 103),(R Z5179 u86 86),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2677,Z5966,Z2677,Z2677⟩,⟨Z3446,(R (R Z6672 u64 64) u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3737,Z6899,(R u4 Z157 4)⟩,⟨Z1132,Z4648,(R (R Z7604 u64 64) u128 128),Z1132⟩,⟨Z2053,(R Z5473 u91 91),Z2053,Z2053⟩,⟨(R u53 Z2821 53),Z6177,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3902 u86 86),(R Z7070 u80 80),(R u4 Z353 4)⟩,⟨(R u26 Z1311 26),(R (R Z4958 u15 15) u91 91),(R Z7799 u110 110),(R u26 Z1311 26)⟩,⟨Z2240,Z5583,Z2240,Z2240⟩,⟨(R u121 Z2977 121),Z6353,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4186 u86 86),Z7202,(R (R Z621 u14 14) u15 15)⟩,⟨Z1599,(R Z5067 u86 86),Z1599,Z1599⟩,⟨(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128),Z5814,(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128)⟩,⟨Z3257,Z6505,Z3257,Z3257⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4410,(R (R Z7440 u80 80) u110 110),(R (R Z915 u86 86) u90 90)⟩,⟨(R u68 Z1854 68),(R Z5214 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2705,Z6006,Z2705,Z2705⟩,⟨Z3505,(R Z6733 u80 80),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,Z6793,(R u1 Z18 1)⟩,⟨(R u4 Z980 4),Z4510,Z7490,(R u4 Z980 4)⟩,⟨Z1931,(R Z5264 u103 103),Z1931,Z1931⟩,⟨(R u53 Z2732 53),Z6054,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3794,Z6947,(R u1 Z180 1)⟩,⟨Z1165,Z4716,Z7671,Z1165⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5503 u91 91),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2898,Z6226,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4078 u15 15) u103 103),Z7101,(R u65 Z428 65)⟩,⟨(R u96 Z1438 96),(R Z4996 u15 15),(R (R Z7847 u64 64) u128 128),(R u96 Z1438 96)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z5698,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R Z3050 u91 91),Z6402,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4242,(R (R Z7271 u64 64) u128 128),(R (R u78 Z699 78) u80 80)⟩,⟨Z1712,(R Z5109 u86 86),Z1712,Z1712⟩,⟨Z2602,Z5860,Z2602,Z2602⟩,⟨Z3355,Z6574,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z35,Z3632,Z6833,Z35⟩,⟨(R u68 Z1016 68),(R Z4546 u103 103),(R (R Z7521 u64 64) u128 128),(R u68 Z1016 68)⟩,⟨Z1962,Z5309,Z1962,Z1962⟩,⟨(R u117 Z2752 117),(R (R Z6100 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3833,(R (R Z6991 u64 64) u128 128),(R Z254 u14 14)⟩,⟨Z1189,(R (R (R Z4906 u15 15) u86 86) u91 91),Z7712,Z1189⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5534 u103 103),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u57 Z2922 57),Z6270,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z532,(R Z4116 u15 15),Z7145,Z532⟩,⟨Z1496,(R Z5024 u15 15),Z1496,Z1496⟩,⟨(R Z2342 u110 110),(R Z5731 u103 103),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3102,Z6441,Z3102,Z3102⟩⟩,⟨⟨(R Z752 u80 80),(R Z4346 u91 91),(R Z7349 u110 110),(R Z752 u80 80)⟩,⟨Z1771,(R (R Z5147 u86 86) u103 103),Z1771,Z1771⟩,⟨Z2658,Z5898,Z2658,Z2658⟩,⟨Z3415,(R (R Z6628 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3691,(R (R Z6873 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1084,Z4618,(R (R Z7566 u64 64) u128 128),Z1084⟩,⟨Z2000,(R Z5450 u91 91),Z2000,Z2000⟩,⟨(R u117 Z2785 117),Z6145,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z332 u103 103),Z3876,(R Z7038 u80 80),(R Z332 u103 103)⟩,⟨(R u121 Z1279 121),(R Z4928 u15 15),(R (R Z7762 u64 64) u128 128),(R u121 Z1279 121)⟩,⟨Z2225,Z5563,Z2225,Z2225⟩,⟨(R u121 Z2943 121),(R Z6326 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4168 u86 86),Z7180,(R u4 Z566 4)⟩,⟨Z1568,(R Z5047 u15 15),Z1568,Z1568⟩,⟨(R u112 Z2433 112),Z5793,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R (R Z3205 u110 110) u128 128),Z6474,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4376,(R (R (R Z7410 u64 64) u80 80) u128 128),(R u65 Z845 65)⟩,⟨(R u4 Z1825 4),(R Z5183 u86 86),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2684,Z5977,Z2684,Z2684⟩,⟨Z3472,(R (R Z6688 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3743,Z6904,(R u68 Z161 68)⟩,⟨Z1138,Z4682,(R (R Z7626 u64 64) u128 128),Z1138⟩,⟨(R u112 Z2067 112),(R Z5478 u91 91),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u117 Z2836 117),Z6184,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3915 u91 91),(R Z7076 u80 80),(R u68 Z372 68)⟩,⟨Z1347,(R (R Z4963 u15 15) u91 91),(R (R Z7807 u64 64) u128 128),Z1347⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z5654 u103 103),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u57 Z3000 57),Z6362,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4198,(R Z7211 u110 110),(R u78 Z629 78)⟩,⟨(R u96 Z1637 96),(R Z5072 u86 86),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5824,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3261 u128 128),Z6513,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z935,Z4415,(R Z7455 u80 80),Z935⟩,⟨(R u68 Z1862 68),(R Z5221 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2710,Z6021,Z2710,Z2710⟩,⟨Z3534,(R Z6749 u80 80),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,Z6803,(R u65 Z23 65)⟩,⟨(R u4 Z987 4),(R Z4520 u103 103),(R (R Z7500 u64 64) u128 128),(R u4 Z987 4)⟩,⟨Z1938,Z5277,Z1938,Z1938⟩,⟨(R u117 Z2739 117),Z6073,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3801,Z6957,(R u65 Z206 65)⟩,⟨Z1174,Z4722,(R (R Z7681 u64 64) u128 128),Z1174⟩,⟨(R u121 Z2128 121),(R Z5507 u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2907 u128 128),(R Z6233 u80 80),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z440,(R Z4088 u15 15),Z7110,Z440⟩,⟨Z1450,(R Z5000 u15 15),(R (R Z7852 u64 64) u128 128),Z1450⟩,⟨(R u112 Z2287 112),Z5704,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3073 u64 64),Z6413,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4250,(R (R Z7286 u64 64) u128 128),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1738 u42 42),(R Z5113 u86 86),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2609,Z5865,Z2609,Z2609⟩,⟨Z3373,(R (R Z6597 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3642,Z6845,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4551 u103 103),Z7528,(R u53 Z1038 53)⟩,⟨(R Z1972 u110 110),(R Z5419 u91 91),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2756 53),(R Z6109 u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z281,Z3841,Z7007,Z281⟩,⟨(R Z1207 u32 32),(R (R Z4912 u15 15) u86 86),Z7721,(R Z1207 u32 32)⟩,⟨Z2193,(R Z5539 u103 103),Z2193,Z2193⟩,⟨(R u121 Z2930 121),Z6286,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4122 u86 86),Z7152,(R Z544 u91 91)⟩,⟨Z1500,(R Z5028 u15 15),Z1500,Z1500⟩,⟨Z2347,(R Z5743 u103 103),Z2347,Z2347⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6449,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z756 u80 80),(R Z4352 u91 91),(R (R Z7376 u64 64) u128 128),(R Z756 u80 80)⟩,⟨Z1787,(R Z5163 u86 86),Z1787,Z1787⟩,⟨Z2662,Z5922,Z2662,Z2662⟩,⟨Z3422,Z6645,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3719,(R (R Z6883 u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z1093,Z4632,(R (R Z7577 u64 64) u128 128),Z1093⟩,⟨Z2031,(R (R Z5455 u91 91) u103 103),Z2031,Z2031⟩,⟨(R u53 Z2807 53),Z6161,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3880,Z7047,(R u4 Z339 4)⟩,⟨(R u26 Z1296 26),(R Z4933 u15 15),(R (R Z7775 u64 64) u128 128),(R u26 Z1296 26)⟩,⟨Z2232,Z5575,Z2232,Z2232⟩,⟨(R u57 Z2947 57),(R Z6341 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4174 u86 86),(R (R Z7187 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R u96 Z1582 96),(R Z5051 u15 15),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2440,Z5806,Z2440,Z2440⟩,⟨(R Z3209 u110 110),(R (R Z6489 u64 64) u128 128),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z864,Z4388,(R Z7426 u80 80),Z864⟩,⟨(R u4 Z1833 4),(R Z5187 u86 86),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2694,Z5985,Z2694,Z2694⟩,⟨Z3488,(R (R Z6705 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3763,(R Z6913 u110 110),(R u68 Z165 68)⟩,⟨Z1146,Z4688,Z7635,Z1146⟩,⟨Z2072,(R Z5484 u91 91),Z2072,Z2072⟩,⟨Z2859,Z6189,Z2859,Z2859⟩⟩,⟨⟨Z387,Z3967,(R (R (R Z7081 u64 64) u80 80) u128 128),Z387⟩,⟨Z1363,(R (R Z4968 u15 15) u103 103),(R (R Z7817 u64 64) u128 128),Z1363⟩,⟨(R Z2267 u48 48),Z5672,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 Z3010 57),Z6374,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4210 u103 103),Z7221,(R u78 Z634 78)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R Z5093 u86 86) u91 91),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5831,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3321,Z6526,Z3321,Z3321⟩⟩,⟨⟨Z942,(R Z4470 u103 103),(R (R Z7464 u80 80) u110 110),Z942⟩,⟨(R u53 Z1874 53),Z5227,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2716,Z6029,Z2716,Z2716⟩,⟨Z3540,Z6758,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3548,(R Z6782 u80 80),(R u1 Z9 1)⟩,⟨(R Z967 u91 91),Z4494,(R Z7477 u80 80),(R Z967 u91 91)⟩,⟨(R u117 Z1907 117),Z5233,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2723 53),Z6037,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3783,(R Z6934 u80 80),(R u68 Z170 68)⟩,⟨Z1155,Z4700,(R (R Z7642 u64 64) u128 128),Z1155⟩,⟨(R u57 Z2095 57),(R Z5495 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2883 u64 64),Z6206,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4056 u15 15),Z7088,(R u1 Z402 1)⟩,⟨(R u26 Z1396 26),(R Z4975 u15 15),(R (R (R Z7829 u64 64) u110 110) u128 128),(R u26 Z1396 26)⟩,⟨(R u112 Z2273 112),Z5685,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u57 Z3015 57),Z6393,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z640,Z4224,Z7242,Z640⟩,⟨(R u1 Z1663 1),(R (R Z5099 u86 86) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2577,Z5836,Z2577,Z2577⟩,⟨Z3335,Z6534,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,(R (R Z6817 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),(R Z4534 u103 103),Z7509,(R u68 Z1004 68)⟩,⟨Z1945,Z5288,Z1945,Z1945⟩,⟨(R u117 Z2744 117),Z6081,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3809,Z6971,(R u65 Z214 65)⟩,⟨Z1179,Z4727,Z7690,Z1179⟩,⟨(R u106 Z2177 106),Z5526,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2914 57),Z6246,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z493,(R Z4104 u15 15),Z7122,Z493⟩,⟨Z1472,(R (R Z5007 u15 15) u103 103),Z1472,Z1472⟩,⟨Z2308,(R Z5721 u103 103),Z2308,Z2308⟩,⟨Z3092,Z6423,Z3092,Z3092⟩⟩,⟨⟨Z745,(R Z4324 u91 91),(R (R (R Z7306 u64 64) u80 80) u128 128),Z745⟩,⟨Z1750,(R Z5136 u86 86),Z1750,Z1750⟩,⟨Z2634,Z5870,Z2634,Z2634⟩,⟨Z3382,Z6609,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3675,(R Z6859 u110 110),Z88⟩,⟨(R u117 Z1065 117),Z4606,Z7546,(R u117 Z1065 117)⟩,⟨Z1982,(R Z5428 u91 91),Z1982,Z1982⟩,⟨(R u53 Z2761 53),Z6121,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z304,Z3861,Z7020,Z304⟩,⟨(R u96 Z1226 96),(R (R Z4918 u15 15) u86 86),(R (R Z7731 u64 64) u128 128),(R u96 Z1226 96)⟩,⟨Z2207,Z5555,Z2207,Z2207⟩,⟨(R u121 Z2935 121),(R Z6297 u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4146 u86 86) u103 103),Z7161,(R u4 Z554 4)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R Z5034 u15 15),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2412,(R Z5748 u103 103),Z2412,Z2412⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6465,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R Z4362 u91 91),(R Z7398 u80 80),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R Z1813 u103 103),(R Z5170 u86 86),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2668,Z5961,Z2668,Z2668⟩,⟨Z3430,Z6654,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3729,Z6894,(R u4 Z154 4)⟩,⟨Z1101,Z4642,Z7588,Z1101⟩,⟨Z2046,(R (R Z5461 u91 91) u103 103),Z2046,Z2046⟩,⟨(R u53 Z2818 53),Z6169,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3885,Z7062,(R u4 Z347 4)⟩,⟨(R u26 Z1305 26),(R (R Z4954 u15 15) u91 91),(R (R (R Z7793 u64 64) u110 110) u128 128),(R u26 Z1305 26)⟩,⟨Z2237,Z5580,Z2237,Z2237⟩,⟨(R u57 (R u26 Z2955 26) 57),Z6349,(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨Z618,(R Z4181 u86 86),(R (R Z7198 u80 80) u110 110),Z618⟩,⟨Z1593,(R Z5056 u15 15),Z1593,Z1593⟩,⟨(R (R u112 (R Z2501 u110 110) 112) u128 128),Z5811,(R (R u112 (R Z2501 u110 110) 112) u128 128),(R (R u112 (R Z2501 u110 110) 112) u128 128)⟩,⟨(R Z3235 u64 64),Z6494,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z4404,(R Z7437 u80 80),(R (R Z911 u86 86) u90 90)⟩,⟨(R u68 Z1848 68),(R Z5192 u86 86),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2700,Z5997,Z2700,Z2700⟩,⟨Z3500,Z6719,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3566,(R Z6790 u80 80),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),Z4504,(R (R (R (R Z7485 u64 64) u80 80) u110 110) u128 128),(R u4 Z973 4)⟩,⟨Z1924,(R Z5259 u103 103),Z1924,Z1924⟩,⟨(R u53 Z2728 53),Z6049,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3789,(R Z6944 u80 80),(R u68 Z174 68)⟩,⟨Z1160,Z4706,Z7661,Z1160⟩,⟨(R u57 Z2102 57),(R Z5500 u91 91),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2892,Z6214,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z422 65),(R Z4068 u15 15),(R (R Z7094 u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R u26 Z1409 26),(R (R Z4991 u15 15) u103 103),(R (R Z7841 u64 64) u128 128),(R u26 Z1409 26)⟩,⟨Z2278,Z5695,Z2278,Z2278⟩,⟨(R u121 Z3036 121),(R (R Z6399 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4236,(R (R Z7256 u64 64) u128 128),(R u78 Z684 78)⟩,⟨(R u65 Z1698 65),(R (R Z5104 u86 86) u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2598,Z5857,Z2598,Z2598⟩,⟨Z3351,(R (R Z6566 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3608,Z6826,(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),(R Z4540 u103 103),Z7515,(R u68 Z1012 68)⟩,⟨Z1951,Z5306,Z1951,Z1951⟩,⟨(R u117 Z2749 117),Z6093,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z228,Z3828,Z6985,Z228⟩,⟨Z1183,Z4731,Z7706,Z1183⟩,⟨(R (R u106 Z2184 106) u110 110),Z5530,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u57 Z2919 57),Z6257,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z517,(R Z4113 u15 15),(R (R Z7136 u64 64) u128 128),Z517⟩,⟨Z1485,(R (R Z5011 u15 15) u103 103),Z1485,Z1485⟩,⟨Z2320,(R Z5728 u103 103),Z2320,Z2320⟩,⟨(R Z3099 u128 128),Z6429,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z749,(R Z4336 u91 91),(R Z7339 u110 110),Z749⟩,⟨Z1765,(R (R Z5144 u86 86) u103 103),Z1765,Z1765⟩,⟨Z2646,Z5882,Z2646,Z2646⟩,⟨Z3390,Z6622,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3686,Z6867,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1077,Z4614,(R Z7553 u110 110),Z1077⟩,⟨Z1990,(R Z5445 u91 91),Z1990,Z1990⟩,⟨(R u117 Z2781 117),Z6137,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z328,Z3873,(R (R (R Z7033 u64 64) u110 110) u128 128),Z328⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z4923 u15 15),(R (R Z7747 u64 64) u128 128),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2220,Z5560,Z2220,Z2220⟩,⟨(R u121 Z2939 121),(R Z6313 u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4158 u86 86),(R Z7173 u80 80),(R u4 Z561 4)⟩,⟨Z1553,(R Z5044 u15 15),Z1553,Z1553⟩,⟨(R u112 Z2428 112),(R Z5752 u103 103),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R Z3180 u64 64),Z6470,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z833,(R Z4366 u91 91),(R Z7404 u80 80),Z833⟩,⟨(R Z1817 u103 103),(R Z5180 u86 86),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2679,(R Z5969 u80 80),Z2679,Z2679⟩,⟨Z3469,Z6681,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3738,(R (R Z6900 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1134,Z4674,(R (R Z7611 u64 64) u128 128),Z1134⟩,⟨(R Z2054 u48 48),(R Z5475 u91 91),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u53 Z2822 53),Z6178,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3906,(R Z7071 u80 80),(R u68 Z361 68)⟩,⟨(R u26 Z1312 26),(R (R Z4960 u15 15) u91 91),Z7801,(R u26 Z1312 26)⟩,⟨Z2242,Z5584,Z2242,Z2242⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6354,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4188 u86 86),Z7204,(R u78 Z626 78)⟩,⟨(R Z1605 u91 91),(R Z5069 u86 86),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),Z5815,(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,⟨(R Z3258 u128 128),Z6506,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z4412,(R Z7441 u80 80),(R (R Z916 u86 86) u90 90)⟩,⟨(R u68 Z1857 68),(R Z5216 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2706,Z6009,Z2706,Z2706⟩,⟨Z3527,Z6734,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,Z6796,(R u65 Z20 65)⟩,⟨(R u4 Z982 4),Z4511,Z7491,(R u4 Z982 4)⟩,⟨Z1933,(R Z5265 u103 103),Z1933,Z1933⟩,⟨(R u53 Z2736 53),Z6057,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3795,Z6948,(R u1 Z186 1)⟩,⟨Z1167,Z4718,(R (R Z7672 u64 64) u128 128),Z1167⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5504 u91 91),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2901,(R (R Z6229 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4080 u15 15) u103 103),(R Z7103 u110 110),(R u65 Z430 65)⟩,⟨(R u96 Z1439 96),(R Z4997 u15 15),(R (R Z7848 u64 64) u128 128),(R u96 Z1439 96)⟩,⟨(R u106 Z2282 106),Z5699,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3052,Z6405,Z3052,Z3052⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z4244,(R (R Z7277 u64 64) u128 128),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1724,(R Z5110 u86 86),Z1724,Z1724⟩,⟨Z2605,Z5861,Z2605,Z2605⟩,⟨Z3357,Z6581,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3633,(R Z6835 u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R Z4548 u103 103),Z7522,Z1023⟩,⟨Z1963,Z5310,Z1963,Z1963⟩,⟨Z2753,Z6102,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z263 78),Z3835,Z6999,(R u78 Z263 78)⟩,⟨Z1192,(R (R Z4907 u15 15) u86 86),(R Z7714 u110 110),Z1192⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z5536 u103 103),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u57 Z2926 57),Z6273,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4118 u15 15),Z7146,(R Z540 u91 91)⟩,⟨Z1497,(R Z5025 u15 15),Z1497,Z1497⟩,⟨(R Z2344 u110 110),(R Z5739 u103 103),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3103 u128 128),Z6442,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z753 u80 80),(R Z4348 u91 91),(R (R Z7352 u64 64) u128 128),(R Z753 u80 80)⟩,⟨Z1773,(R Z5157 u86 86),Z1773,Z1773⟩,⟨Z2659,Z5906,Z2659,Z2659⟩,⟨Z3417,Z6630,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3692,(R (R Z6877 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1087,Z4619,Z7567,Z1087⟩,⟨Z2001,(R Z5451 u91 91),Z2001,Z2001⟩,⟨(R u117 Z2787 117),Z6146,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z333 u103 103),Z3877,Z7041,(R Z333 u103 103)⟩,⟨(R u121 Z1280 121),(R Z4929 u15 15),(R (R (R Z7765 u64 64) u110 110) u128 128),(R u121 Z1280 121)⟩,⟨Z2226,Z5564,Z2226,Z2226⟩,⟨(R u121 Z2944 121),(R Z6329 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4169 u86 86),Z7181,(R u68 Z574 68)⟩,⟨Z1571,(R Z5048 u15 15),Z1571,Z1571⟩,⟨(R u112 Z2434 112),Z5794,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R Z3206 u128 128),Z6484,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4378 u103 103),(R Z7412 u80 80),(R u65 Z849 65)⟩,⟨(R u4 Z1827 4),(R Z5184 u86 86),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2689,Z5978,Z2689,Z2689⟩,⟨Z3473,(R (R (R Z6697 u64 64) u110 110) u128 128),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3746,Z6906,(R u68 Z162 68)⟩,⟨Z1139,Z4683,(R (R (R Z7629 u64 64) u110 110) u128 128),Z1139⟩,⟨Z2068,(R Z5479 u91 91),Z2068,Z2068⟩,⟨(R u117 Z2843 117),Z6185,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3962,(R Z7077 u80 80),(R u68 Z373 68)⟩,⟨Z1349,(R (R Z4964 u15 15) u91 91),(R (R Z7811 u64 64) u128 128),Z1349⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z5659 u103 103),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u57 Z3001 57),Z6365,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4200,Z7213,(R u78 Z631 78)⟩,⟨(R u96 Z1643 96),(R (R Z5088 u86 86) u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5825,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3263,Z6521,Z3263,Z3263⟩⟩,⟨⟨Z938,Z4416,(R (R (R Z7460 u64 64) u80 80) u128 128),Z938⟩,⟨(R u68 Z1863 68),Z5223,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2713,Z6022,Z2713,Z2713⟩,⟨Z3536,Z6750,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3583,Z6804,(R u65 Z24 65)⟩,⟨(R u4 Z989 4),(R Z4522 u103 103),Z7504,(R u4 Z989 4)⟩,⟨Z1939,Z5281,Z1939,Z1939⟩,⟨(R u117 Z2740 117),Z6074,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3803,(R (R Z6958 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1175,Z4723,(R (R (R Z7684 u64 64) u110 110) u128 128),Z1175⟩,⟨(R u106 Z2164 106),(R Z5508 u91 91),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2908,Z6237,Z2908,Z2908⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4092 u15 15),Z7112,(R (R Z462 u14 14) u42 42)⟩,⟨Z1455,(R Z5001 u15 15),Z1455,Z1455⟩,⟨Z2295,Z5705,Z2295,Z2295⟩,⟨(R Z3074 u64 64),Z6414,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z4252,(R (R (R Z7289 u64 64) u110 110) u128 128),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R u106 Z1743 106),(R Z5114 u86 86),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2610,Z5866,Z2610,Z2610⟩,⟨Z3375,(R (R Z6598 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3645,(R (R Z6847 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4552 u103 103),(R (R Z7530 u64 64) u128 128),(R u53 Z1041 53)⟩,⟨(R Z1974 u110 110),(R (R Z5420 u91 91) u103 103),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2757 53),Z6113,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z291,Z3854,(R (R Z7008 u64 64) u128 128),Z291⟩,⟨(R Z1208 u32 32),(R (R Z4913 u15 15) u86 86),(R (R Z7722 u64 64) u128 128),(R Z1208 u32 32)⟩,⟨Z2194,(R Z5540 u103 103),Z2194,Z2194⟩,⟨(R u121 Z2931 121),(R (R Z6289 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4124 u86 86),(R Z7154 u110 110),(R Z545 u91 91)⟩,⟨(R u26 Z1505 26),(R Z5030 u15 15),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2356,(R Z5744 u103 103),Z2356,Z2356⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6450,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4354 u91 91),Z7386,(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1788,(R Z5164 u86 86),Z1788,Z1788⟩,⟨Z2663,(R (R Z5950 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3424,Z6646,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3721,(R Z6886 u80 80),(R u4 Z147 4)⟩,⟨Z1096,Z4634,Z7579,Z1096⟩,⟨Z2033,(R (R Z5456 u91 91) u103 103),Z2033,Z2033⟩,⟨(R u53 Z2808 53),Z6162,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3881,Z7048,(R u4 Z340 4)⟩,⟨(R u26 Z1299 26),(R Z4934 u15 15),(R (R Z7781 u64 64) u128 128),(R u26 Z1299 26)⟩,⟨Z2233,Z5576,Z2233,Z2233⟩,⟨(R u57 Z2948 57),(R Z6342 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4176 u86 86),(R Z7191 u80 80),(R u68 Z587 68)⟩,⟨(R u96 Z1583 96),(R Z5052 u15 15),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2443,Z5807,Z2443,Z2443⟩,⟨Z3211,(R (R Z6490 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u26 Z869 26),Z4392,(R Z7428 u80 80),(R u26 Z869 26)⟩,⟨(R u4 Z1834 4),(R Z5188 u86 86),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2695,Z5986,Z2695,Z2695⟩,⟨Z3489,(R (R Z6706 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3775,(R (R Z6916 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1148,Z4690,Z7636,Z1148⟩,⟨(R u112 Z2073 112),(R Z5485 u91 91),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2878,Z6194,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z389 1),Z3970,Z7082,(R u1 Z389 1)⟩,⟨Z1364,(R Z4970 u15 15),(R Z7819 u110 110),Z1364⟩,⟨(R (R Z2268 u42 42) u48 48),Z5676,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u57 Z3011 57),Z6377,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4212 u103 103),(R (R Z7226 u64 64) u128 128),(R u78 Z635 78)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R Z5094 u86 86) u91 91),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5832,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3323,(R (R Z6529 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z950,(R Z4472 u103 103),(R (R (R Z7467 u64 64) u80 80) u128 128),Z950⟩,⟨(R u53 Z1879 53),Z5229,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2717,Z6030,Z2717,Z2717⟩,⟨Z3543,(R (R Z6763 u64 64) u128 128),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3550,(R Z6785 u80 80),(R u1 Z11 1)⟩,⟨(R Z968 u91 91),Z4496,(R (R (R Z7478 u64 64) u80 80) u128 128),(R Z968 u91 91)⟩,⟨(R u117 Z1914 117),Z5234,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2724 53),(R Z6041 u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3784,(R Z6935 u80 80),(R u68 Z171 68)⟩,⟨Z1156,Z4701,Z7649,Z1156⟩,⟨(R u57 Z2097 57),(R Z5496 u91 91),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2884 u64 64),Z6208,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4062 u15 15) u91 91),Z7089,(R u65 Z415 65)⟩,⟨(R u26 Z1397 26),(R Z4976 u15 15),(R (R Z7831 u64 64) u128 128),(R u26 Z1397 26)⟩,⟨(R u112 Z2274 112),Z5686,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u121 Z3026 121),Z6394,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z641,Z4230,(R Z7244 u110 110),Z641⟩,⟨(R u1 Z1668 1),(R (R Z5100 u86 86) u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2581,Z5837,Z2581,Z2581⟩,⟨Z3337,Z6542,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3593,Z6821,(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),(R Z4536 u103 103),(R (R Z7511 u64 64) u128 128),(R u68 Z1006 68)⟩,⟨Z1947,Z5291,Z1947,Z1947⟩,⟨(R u117 Z2745 117),Z6082,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3823,Z6976,(R u65 Z218 65)⟩,⟨Z1180,Z4728,(R (R Z7696 u64 64) u128 128),Z1180⟩,⟨(R u106 Z2178 106),Z5527,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2916 57),Z6249,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z503,(R Z4106 u15 15),(R Z7124 u110 110),Z503⟩,⟨Z1473,(R (R Z5008 u15 15) u103 103),Z1473,Z1473⟩,⟨Z2310,(R Z5722 u103 103),Z2310,Z2310⟩,⟨Z3093,Z6424,Z3093,Z3093⟩⟩,⟨⟨Z746,(R (R Z4326 u91 91) u103 103),Z7313,Z746⟩,⟨(R u106 Z1752 106),(R Z5137 u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2635,Z5871,Z2635,Z2635⟩,⟨Z3384,(R Z6613 u110 110),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3682,Z6861,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),Z4608,(R Z7548 u110 110),(R u117 Z1067 117)⟩,⟨Z1984,(R Z5429 u91 91),Z1984,Z1984⟩,⟨(R u53 Z2762 53),Z6125,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3862,(R (R Z7021 u64 64) u128 128),(R Z306 u15 15)⟩,⟨(R u96 Z1228 96),(R (R Z4919 u15 15) u86 86),(R (R Z7732 u64 64) u128 128),(R u96 Z1228 96)⟩,⟨Z2210,Z5556,Z2210,Z2210⟩,⟨(R u121 Z2936 121),(R Z6301 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4148 u86 86) u103 103),(R (R Z7162 u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R u96 Z1530 96),(R Z5035 u15 15),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2413,(R Z5749 u103 103),Z2413,Z2413⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6466,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z4363 u91 91),(R Z7399 u80 80),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R Z1814 u103 103),(R Z5171 u86 86),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2671,Z5962,Z2671,Z2671⟩,⟨Z3441,Z6666,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3733,Z6895,(R u4 Z155 4)⟩,⟨Z1129,Z4644,(R (R Z7596 u64 64) u128 128),Z1129⟩,⟨(R Z2051 u48 48),(R (R Z5462 u91 91) u103 103),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u53 Z2819 53),Z6170,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3886,(R (R Z7067 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R u26 Z1308 26),(R (R (R Z4955 u15 15) u91 91) u103 103),(R (R Z7796 u64 64) u128 128),(R u26 Z1308 26)⟩,⟨Z2238,Z5581,Z2238,Z2238⟩,⟨(R u121 Z2974 121),Z6350,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z619,(R Z4182 u86 86),(R Z7200 u80 80),Z619⟩,⟨Z1594,(R (R Z5058 u86 86) u91 91),Z1594,Z1594⟩,⟨(R u112 (R (R Z2502 u80 80) u110 110) 112),Z5812,(R u112 (R (R Z2502 u80 80) u110 110) 112),(R u112 (R (R Z2502 u80 80) u110 110) 112)⟩,⟨Z3237,Z6498,Z3237,Z3237⟩⟩,⟨⟨(R Z913 u86 86),Z4406,(R Z7438 u80 80),(R Z913 u86 86)⟩,⟨(R u68 Z1851 68),(R Z5208 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2703,Z6001,Z2703,Z2703⟩,⟨Z3501,Z6725,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3568,(R Z6791 u80 80),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),Z4506,(R (R (R Z7487 u64 64) u80 80) u128 128),(R u4 Z976 4)⟩,⟨Z1928,(R Z5260 u103 103),Z1928,Z1928⟩,⟨(R u53 Z2729 53),Z6052,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z175,Z3792,(R (R (R Z6945 u64 64) u80 80) u128 128),Z175⟩,⟨Z1161,Z4708,(R Z7663 u110 110),Z1161⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5501 u91 91),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2895,Z6224,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z424 65),(R Z4074 u15 15),Z7095,(R u65 Z424 65)⟩,⟨(R u26 Z1410 26),(R Z4993 u15 15),(R (R Z7842 u64 64) u128 128),(R u26 Z1410 26)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z5696,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R u121 Z3037 121),(R (R Z6400 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4238,Z7259,(R u78 Z686 78)⟩,⟨(R u65 Z1700 65),(R Z5106 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2600,Z5858,Z2600,Z2600⟩,⟨Z3352,(R (R Z6567 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,(R (R Z6828 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),(R Z4542 u103 103),Z7516,(R u68 Z1013 68)⟩,⟨Z1954,Z5307,Z1954,Z1954⟩,⟨(R u117 Z2750 117),Z6094,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3829,Z6986,(R Z249 u14 14)⟩,⟨Z1185,Z4732,(R Z7708 u110 110),Z1185⟩,⟨(R (R u106 Z2185 106) u110 110),Z5531,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u57 Z2920 57),Z6261,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4114 u15 15),Z7139,(R Z518 u15 15)⟩,⟨Z1490,(R Z5021 u15 15),Z1490,Z1490⟩,⟨Z2321,(R Z5729 u103 103),Z2321,Z2321⟩,⟨(R Z3100 u128 128),Z6430,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z750,(R Z4338 u91 91),(R (R Z7342 u64 64) u128 128),Z750⟩,⟨Z1766,(R (R Z5145 u86 86) u103 103),Z1766,Z1766⟩,⟨Z2648,Z5886,Z2648,Z2648⟩,⟨Z3412,(R (R Z6625 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3689,(R (R Z6868 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1078,Z4616,(R (R Z7556 u64 64) u128 128),Z1078⟩,⟨Z1995,(R Z5446 u91 91),Z1995,Z1995⟩,⟨(R u117 Z2782 117),Z6141,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z329 u103 103),Z3874,(R (R Z7035 u64 64) u128 128),(R Z329 u103 103)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z4925 u15 15),(R (R Z7753 u64 64) u128 128),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2222,Z5561,Z2222,Z2222⟩,⟨(R u121 Z2940 121),(R Z6317 u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4160 u86 86),Z7174,(R u4 Z563 4)⟩,⟨Z1564,(R Z5045 u15 15),Z1564,Z1564⟩,⟨(R u112 Z2430 112),Z5790,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R Z3182 u64 64),Z6471,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4367 u91 91),(R Z7405 u80 80),(R u65 Z840 65)⟩,⟨Z1818,(R Z5181 u86 86),Z1818,Z1818⟩,⟨Z2681,Z5973,Z2681,Z2681⟩,⟨Z3470,Z6682,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3739,(R Z6902 u80 80),(R u68 Z159 68)⟩,⟨Z1135,Z4676,(R (R Z7617 u64 64) u128 128),Z1135⟩,⟨(R Z2055 u48 48),(R Z5476 u91 91),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u117 Z2833 117),Z6181,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3907,(R Z7074 u80 80),(R u68 Z366 68)⟩,⟨(R u26 Z1313 26),(R (R Z4961 u15 15) u91 91),(R (R Z7802 u64 64) u128 128),(R u26 Z1313 26)⟩,⟨Z2250,Z5585,Z2250,Z2250⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6357,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4194 u91 91),Z7205,(R u78 Z627 78)⟩,⟨(R u96 Z1633 96),(R Z5070 u86 86),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128),Z5816,(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128)⟩,⟨(R Z3259 u128 128),Z6508,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z917,Z4413,(R (R (R Z7443 u64 64) u80 80) u128 128),Z917⟩,⟨(R u68 Z1859 68),(R Z5219 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2707,Z6010,Z2707,Z2707⟩,⟨Z3530,Z6742,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,Z6798,(R u65 Z21 65)⟩,⟨(R u4 Z984 4),Z4512,Z7492,(R u4 Z984 4)⟩,⟨Z1935,(R Z5266 u103 103),Z1935,Z1935⟩,⟨(R u117 Z2737 117),Z6062,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z187 1),Z3797,Z6952,(R u1 Z187 1)⟩,⟨Z1169,Z4720,(R Z7674 u110 110),Z1169⟩,⟨(R u121 Z2121 121),(R Z5505 u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2904,(R (R Z6231 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z431 65),(R Z4085 u15 15),(R (R Z7106 u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z4998 u15 15),(R (R (R Z7850 u64 64) u110 110) u128 128),(R (R Z1444 u90 90) u91 91)⟩,⟨(R u106 Z2284 106),Z5700,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3066,Z6406,Z3066,Z3066⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z4246,Z7281,(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R Z1734 u42 42),(R Z5111 u86 86),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2607,Z5862,Z2607,Z2607⟩,⟨Z3359,Z6582,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3635,Z6837,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4549 u103 103),Z7523,(R u53 Z1027 53)⟩,⟨Z1966,Z5311,Z1966,Z1966⟩,⟨(R u53 Z2754 53),Z6105,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3837,(R (R Z7000 u64 64) u128 128),(R u78 Z269 78)⟩,⟨(R Z1203 u32 32),(R (R Z4909 u15 15) u86 86),(R (R Z7717 u64 64) u128 128),(R Z1203 u32 32)⟩,⟨Z2189,(R Z5537 u103 103),Z2189,Z2189⟩,⟨(R u57 Z2927 57),(R Z6277 u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z541,(R Z4119 u15 15),(R Z7148 u110 110),Z541⟩,⟨Z1498,(R Z5026 u15 15),Z1498,Z1498⟩,⟨(R Z2345 u110 110),(R Z5740 u103 103),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3104 u128 128),(R (R Z6446 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z754 u80 80),(R Z4349 u91 91),(R (R Z7361 u64 64) u128 128),(R Z754 u80 80)⟩,⟨Z1776,(R Z5161 u86 86),Z1776,Z1776⟩,⟨Z2660,Z5910,Z2660,Z2660⟩,⟨Z3418,Z6633,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3696,(R (R (R Z6880 u64 64) u110 110) u128 128),(R u4 Z144 4)⟩,⟨Z1088,Z4620,Z7569,Z1088⟩,⟨Z2003,(R Z5452 u91 91),Z2003,Z2003⟩,⟨(R Z2805 u86 86),Z6149,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z334,Z3878,Z7042,Z334⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z4931 u15 15),(R (R Z7767 u64 64) u128 128),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2228,Z5565,Z2228,Z2228⟩,⟨(R u121 Z2945 121),(R (R Z6333 u80 80) u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4170 u86 86),Z7182,(R u68 Z580 68)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5049 u15 15),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u112 Z2437 112),Z5795,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R (R Z3207 u110 110) u128 128),Z6485,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4380 u103 103),(R (R (R Z7422 u64 64) u80 80) u128 128),(R u65 Z851 65)⟩,⟨(R u4 Z1828 4),(R Z5185 u86 86),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2690,Z5981,Z2690,Z2690⟩,⟨Z3475,(R (R (R Z6698 u64 64) u110 110) u128 128),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3749,Z6910,(R u68 Z163 68)⟩,⟨Z1141,Z4684,(R (R Z7631 u64 64) u128 128),Z1141⟩,⟨(R u112 Z2070 112),(R Z5482 u91 91),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u117 Z2845 117),Z6186,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3963,(R (R Z7078 u80 80) u110 110),(R u68 Z379 68)⟩,⟨Z1358,(R (R Z4965 u15 15) u91 91),(R (R (R Z7814 u64 64) u110 110) u128 128),Z1358⟩,⟨(R (R Z2265 u42 42) u48 48),(R Z5661 u103 103),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u57 Z3002 57),Z6366,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4206,(R (R Z7214 u64 64) u128 128),(R u78 Z632 78)⟩,⟨(R u96 (R Z1653 u80 80) 96),(R (R Z5090 u86 86) u91 91),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5827,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3317,Z6524,Z3317,Z3317⟩⟩,⟨⟨Z940,Z4418,(R Z7461 u80 80),Z940⟩,⟨(R u68 Z1864 68),(R Z5224 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2714,(R (R Z6025 u64 64) u128 128),Z2714,Z2714⟩,⟨Z3538,Z6752,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3585,(R (R Z6805 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z990 4),(R Z4524 u103 103),Z7505,(R u4 Z990 4)⟩,⟨Z1942,Z5282,Z1942,Z1942⟩,⟨(R u117 Z2741 117),Z6076,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3805,Z6965,(R u65 Z208 65)⟩,⟨Z1176,Z4724,Z7685,Z1176⟩,⟨(R u106 Z2166 106),(R Z5521 u103 103),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z2909 u128 128),Z6238,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4098 u15 15),(R Z7114 u110 110),(R u106 Z470 106)⟩,⟨Z1469,(R (R Z5003 u15 15) u103 103),Z1469,Z1469⟩,⟨Z2299,Z5706,Z2299,Z2299⟩,⟨(R Z3075 u64 64),Z6417,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z742,(R Z4314 u91 91),(R (R Z7291 u64 64) u128 128),Z742⟩,⟨Z1744,(R Z5129 u86 86),Z1744,Z1744⟩,⟨Z2611,Z5867,Z2611,Z2611⟩,⟨Z3376,(R (R Z6600 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3651,(R (R Z6855 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1043 53),Z4590,Z7533,(R u53 Z1043 53)⟩,⟨(R Z1975 u110 110),(R Z5423 u91 91),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2758 53),Z6114,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z297,Z3858,Z7010,Z297⟩,⟨(R u96 Z1213 96),(R (R Z4915 u15 15) u86 86),Z7724,(R u96 Z1213 96)⟩,⟨Z2198,(R Z5541 u103 103),Z2198,Z2198⟩,⟨(R u121 Z2932 121),(R (R Z6290 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z546,(R (R Z4130 u86 86) u91 91),Z7156,Z546⟩,⟨(R u26 Z1507 26),(R Z5031 u15 15),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z5745 u103 103),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6454,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4356 u91 91),(R (R Z7387 u64 64) u128 128),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1789,(R Z5166 u86 86),Z1789,Z1789⟩,⟨Z2665,Z5953,Z2665,Z2665⟩,⟨Z3425,(R (R Z6649 u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3725,Z6887,(R u4 Z151 4)⟩,⟨Z1098,Z4636,Z7582,Z1098⟩,⟨Z2036,(R (R Z5458 u91 91) u103 103),Z2036,Z2036⟩,⟨(R u53 Z2809 53),(R (R Z6165 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3882,(R (R Z7052 u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R u26 Z1300 26),(R Z4935 u15 15),Z7785,(R u26 Z1300 26)⟩,⟨Z2234,Z5577,Z2234,Z2234⟩,⟨(R u57 (R u26 Z2950 26) 57),(R (R (R Z6345 u64 64) u80 80) u128 128),(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4178 u86 86),(R Z7194 u80 80),(R u68 Z592 68)⟩,⟨(R u96 Z1587 96),(R Z5053 u15 15),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2446,Z5808,Z2446,Z2446⟩,⟨(R Z3232 u64 64),(R (R Z6491 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u26 Z875 26),Z4398,(R Z7431 u80 80),(R u26 Z875 26)⟩,⟨(R u4 Z1836 4),(R Z5189 u86 86),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2697,Z5990,Z2697,Z2697⟩,⟨Z3491,(R (R Z6710 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3776,(R Z6928 u110 110),(R u68 Z167 68)⟩,⟨Z1151,Z4692,Z7637,Z1151⟩,⟨(R u112 Z2076 112),(R Z5486 u91 91),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2880 u64 64),Z6197,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4050 u15 15) u86 86),Z7083,(R u1 Z392 1)⟩,⟨Z1365,(R Z4971 u15 15),Z7821,Z1365⟩,⟨(R u112 (R u106 Z2269 106) 112),Z5678,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R u57 Z3012 57),Z6378,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z637,Z4218,Z7227,Z637⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R Z5096 u86 86) u91 91),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5833,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3325,(R (R Z6530 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨Z956,Z4478,(R Z7468 u80 80),Z956⟩,⟨(R u53 Z1885 53),Z5230,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2718,Z6033,Z2718,Z2718⟩,⟨Z3545,Z6773,Z3545,Z3545⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35643 ok35643)
