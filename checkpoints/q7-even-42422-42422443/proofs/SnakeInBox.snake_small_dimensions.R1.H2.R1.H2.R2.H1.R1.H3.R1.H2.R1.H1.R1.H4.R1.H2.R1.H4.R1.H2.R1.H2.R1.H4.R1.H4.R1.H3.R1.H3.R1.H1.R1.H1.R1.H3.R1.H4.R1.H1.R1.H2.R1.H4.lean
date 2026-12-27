import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s24377 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211625) (lf 90117) (lf 90117)) (node (lf 55528894341157) (lf 138546787041308) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 82472767504396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16980517101)) (node (node (lf 1138699) (lf 125353251864604) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 7822203208151649861676) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396576851988690042896) (lf 101164599672846) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2056403)) (node (node (lf 14161191059) (lf 954862082686615559) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 1144016568389681206) (lf 1482805) (lf 1482805)) (node (lf 14564384921) (lf 12617695254) (lf 14564384921) (lf 14564384921)) (lf 1148555360443678910)) (node (node (lf 837756402512576650) (lf 1135032459349426276) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 138551150149804) (lf 9371972926716181774420) (lf 138551150149804) (lf 138551150149804)) (node (lf 131407277777095) (lf 855787294433984550) (lf 131407277777095) (lf 131407277777095)) (lf 3211577))) (node (node (node (lf 1204363) (lf 3391859) (lf 1204363) (lf 1204363)) (node (lf 127005338443943) (lf 138546787221532) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973286981) (lf 6494001588452941152268) (lf 5973286981) (lf 5973286981)) (lf 16175194343)) (node (node (lf 80999653353768227677749252) (lf 86870344515614) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34637904994319) (lf 1144008871808434220) (lf 34637904994319) (lf 34637904994319)) (node (lf 963886882651390098) (lf 5903651739295679725588) (lf 963886882651390098) (lf 963886882651390098)) (lf 2007221)) (node (node (lf 7822230218758660702340) (lf 126452897726518) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424759972) (lf 1144052852273938486) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389304397) (lf 6789149501329412243482) (lf 8389304397) (lf 8389304397)) (lf 3162383)) (node (node (lf 1302559) (lf 837756396002066460) (lf 1302559) (lf 1302559)) (node (lf 69823216705567) (lf 1022405086275698708) (lf 69823216705567) (lf 69823216705567)) (node (lf 132506789404901) (lf 114361021104176) (lf 132506789404901) (lf 132506789404901)) (lf 3195205))) (node (node (node (lf 122887) (lf 3441023) (lf 122887) (lf 122887)) (node (lf 7046897705) (lf 1135033558256893980) (lf 7046897705) (lf 7046897705)) (node (lf 5302231115) (lf 118756651761676) (lf 5302231115) (lf 5302231115)) (lf 13577312604388730732592)) (node (node (lf 7600770206283894702214) (lf 927836086473162757) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781442908838841073806) (lf 7896044228741662457902) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 972894631594852500) (lf 6494001592850987663380) (lf 972894631594852500) (lf 972894631594852500)) (lf 2023639)) (node (node (lf 963857191877664902) (lf 116557158711372) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 31339772813353) (lf 9298185936127558189114) (lf 31339772813353) (lf 31339772813353)) (node (lf 1712289) (lf 7010501426313609642016) (lf 1712289) (lf 1712289)) (lf 3408159)) (node (node (lf 105014166282395) (lf 1026915279751708700) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228259873) (lf 16845668388) (lf 4228259873) (lf 4228259873)) (node (lf 909411) (lf 13960183888) (lf 909411) (lf 909411)) (lf 3260753))) (node (node (node (lf 1106053) (lf 3624108039) (lf 1106053) (lf 1106053)) (node (lf 3959808043) (lf 9297996769550045495326) (lf 3959808043) (lf 3959808043)) (node (lf 44535523106831) (lf 846761401870663694) (lf 44535523106831) (lf 44535523106831)) (lf 974931)) (node (node (lf 11879456911) (lf 837765197128482862) (lf 11879456911) (lf 11879456911)) (node (lf 132503030833297) (lf 9298239972726016966702) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134471) (lf 7231817313704694988822) (lf 14430134471) (lf 14430134471)) (lf 2072827)) (node (node (lf 14563877015) (lf 1080977169192976462) (lf 14563877015) (lf 14563877015)) (node (lf 103916399583387) (lf 1035945568885194828) (lf 103916399583387) (lf 103916399583387)) (node (lf 107598382910851810972958756) (lf 91270471270436) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3375405)) (node (node (lf 1318945) (lf 927840484519739420) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 16845930564) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859755) (lf 127556503011396) (lf 1859755) (lf 1859755)) (lf 3490139)))) (node (node (node (node (lf 155659) (lf 3391851) (lf 155659) (lf 155659)) (node (lf 88255274414894044227608580) (lf 954865381221548060) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127008023109831) (lf 7010456379322219577356) (lf 127008023109831) (lf 127008023109831)) (lf 16980484269)) (node (node (lf 9597722763) (lf 131948911755269) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511117) (lf 94563100704812) (lf 103915728511117) (lf 103915728511117)) (node (lf 16174948553) (lf 972880883135217678) (lf 16174948553) (lf 16174948553)) (lf 1728691)) (node (node (lf 12013756563) (lf 1080962875541815348) (lf 12013756563) (lf 12013756563)) (node (lf 11363716796102272647188) (lf 125351037075510) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14564368537) (lf 114359276273686) (lf 14564368537) (lf 14564368537)) (lf 3383707)) (node (node (lf 102264984453258) (lf 1135033558861054054) (lf 102264984453258) (lf 102264984453258)) (node (lf 4228341791) (lf 9298239994716249522262) (lf 4228341791) (lf 4228341791)) (node (lf 135805189808295) (lf 107763280150566) (lf 135805189808295) (lf 135805189808295)) (lf 3391803))) (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 1035923583082487942) (lf 1080977167783411740) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047159881) (lf 7231916387398939181068) (lf 7047159881) (lf 7047159881)) (lf 17114718439)) (node (node (lf 79174300680324) (lf 963857190602063902) (lf 79174300680324) (lf 79174300680324)) (node (lf 91277957943850287122137102) (lf 9371900847131911159852) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5704933397) (lf 7674539170375017906196) (lf 5704933397) (lf 5704933397)) (lf 16443547861)) (node (node (lf 30238650343447) (lf 139646903238710) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424645268) (lf 1026922976333365306) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761487) (lf 96767358402586) (lf 1761487) (lf 1761487)) (lf 3178773)) (node (node (lf 18144022421519) (lf 1026907583170199580) (lf 18144022421519) (lf 18144022421519)) (node (lf 69823216607263) (lf 16845537300) (lf 69823216607263) (lf 69823216607263)) (node (lf 15638257865) (lf 12617973816) (lf 15638257865) (lf 15638257865)) (lf 3162439))) (node (node (node (lf 1171591) (lf 9060139013) (lf 1171591) (lf 1171591)) (node (lf 15637749927) (lf 1144052852273938460) (lf 15637749927) (lf 15637749927)) (node (lf 5436448843) (lf 5903624714399380570126) (lf 5436448843) (lf 5436448843)) (lf 132506789224625)) (node (node (lf 1140973581) (lf 963864887183458348) (lf 1140973581) (lf 1140973581)) (node (lf 1450033) (lf 927837185985052718) (lf 1450033) (lf 1450033)) (node (lf 1098997070629994644) (lf 96766955749396) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 16577798329)) (node (node (lf 2214797335) (lf 125351037075461) (lf 2214797335) (lf 2214797335)) (node (lf 12416622761) (lf 9372080998813587701818) (lf 12416622761) (lf 12416622761)) (node (lf 843875) (lf 91270202834976) (lf 843875) (lf 843875)) (lf 3211553)) (node (node (lf 10805829783) (lf 1144008871808172060) (lf 10805829783) (lf 10805829783)) (node (lf 175926021652512) (lf 16845684774) (lf 175926021652512) (lf 175926021652512)) (node (lf 811051) (lf 7969876249829001691198) (lf 811051) (lf 811051)) (lf 3424599))) (node (node (node (lf 1646727) (lf 5100503045) (lf 1646727) (lf 1646727)) (node (lf 12550791339) (lf 963857187447865374) (lf 12550791339) (lf 12550791339)) (node (lf 114912858300615) (lf 6493974567954688507918) (lf 114912858300615) (lf 114912858300615)) (lf 679987)) (node (node (lf 14026940557) (lf 963865986829303854) (lf 14026940557) (lf 14026940557)) (node (lf 1080961229026328720) (lf 954862082686812212) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430036119) (lf 7010483406417541988374) (lf 14430036119) (lf 14430036119)) (lf 208915598835820)) (node (node (lf 12416458905) (lf 1026937272199315540) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029082) (lf 1080989262411497548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 128108474179749) (lf 7305739405685070168100) (lf 128108474179749) (lf 128108474179749)) (lf 3359023)) (node (node (lf 10625473221738958618640) (lf 1035926877187244060) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 97926681115941660810297348) (lf 15571116136) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941613) (lf 127557308317776) (lf 1941613) (lf 1941613)) (lf 3375461)))) (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (node (lf 6641602578041397330052) (lf 1135009369000722460) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466157489772093574) (lf 6125039685380314759180) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 7584211023)) (node (node (lf 10403045515) (lf 138547391594524) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488486564) (lf 8855274919476792344620) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839167571) (lf 108861181181966) (lf 5839167571) (lf 5839167571)) (lf 8389566549)) (node (node (lf 83417800140907063963435012) (lf 8926101558) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915996995733) (lf 139646433067062) (lf 103915996995733) (lf 103915996995733)) (node (lf 614427) (lf 6493974574551758274586) (lf 614427) (lf 614427)) (lf 3260681)) (node (node (lf 2214830107) (lf 1135039055815114757) (lf 2214830107) (lf 2214830107)) (node (lf 8523341879) (lf 9372081023002843512934) (lf 8523341879) (lf 8523341879)) (node (lf 9076870067985174806694) (lf 936852088397889584) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522875))) (node (node (node (lf 106501) (lf 3391869) (lf 106501) (lf 106501)) (node (lf 3288670247) (lf 1135023662652096540) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 855787292689154060) (lf 15638012103) (lf 15638012103)) (lf 16040714415)) (node (node (lf 43433863667727) (lf 783720902088310828) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015240155303) (lf 9372026947921477763116) (lf 105015240155303) (lf 105015240155303)) (node (lf 48933972254741) (lf 6493974571253223391252) (lf 48933972254741) (lf 48933972254741)) (lf 8523800679)) (node (node (lf 47832447049751) (lf 1026922978548154426) (lf 47832447049751) (lf 47832447049751)) (node (lf 30239992635415) (lf 7896134307331279798330) (lf 30239992635415) (lf 30239992635415)) (node (lf 1695903) (lf 936852086921494554) (lf 1695903) (lf 1695903)) (lf 3293461)) (node (node (lf 34636696870935) (lf 783720896249823260) (lf 34636696870935) (lf 34636696870935)) (node (lf 140200551768223) (lf 16845586458) (lf 140200551768223) (lf 140200551768223)) (node (lf 15638241449) (lf 891817192441036862) (lf 15638241449) (lf 15638241449)) (lf 3359055))) (node (node (node (lf 204807) (lf 86870478536732) (lf 204807) (lf 204807)) (node (lf 12416589993) (lf 9297942726354516951070) (lf 12416589993) (lf 12416589993)) (node (lf 5436448837) (lf 6493929531958414721038) (lf 5436448837) (lf 5436448837)) (lf 1085498367919390896)) (node (node (lf 2214731789) (lf 1080958476085460997) (lf 2214731789) (lf 2214731789)) (node (lf 3288703017) (lf 1135002771931103278) (lf 3288703017) (lf 3288703017)) (node (lf 12618104419557713788950) (lf 104463537258516) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 16443449529)) (node (node (lf 3825410069) (lf 131948912148485) (lf 3825410069) (lf 3825410069)) (node (lf 1414164371814629418) (lf 1144027563506122828) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1859747) (lf 104464342564896) (lf 1859747) (lf 1859747)) (lf 3178789)) (node (node (lf 105014032031895) (lf 95662612267036) (lf 105014032031895) (lf 105014032031895)) (node (lf 1597507) (lf 124807187726392) (lf 1597507) (lf 1597507)) (node (lf 1941731) (lf 118760007204926) (lf 1941731) (lf 1941731)) (lf 3211609))) (node (node (node (lf 1646725) (lf 113258757996572) (lf 1646725) (lf 1646725)) (node (lf 1417261) (lf 9298086841542593069086) (lf 1417261) (lf 1417261)) (node (lf 114912858267791) (lf 87970459942926) (lf 114912858267791) (lf 114912858267791)) (lf 2007267)) (node (node (lf 1204243) (lf 1135002772535476270) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 1144013269854945332) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 91269531746326) (lf 1777753) (lf 1777753)) (lf 139105000063164)) (node (node (lf 1269787) (lf 1135023663256404052) (lf 1269787) (lf 1269787)) (node (lf 103916399665325) (lf 1144052852273938508) (lf 103916399665325) (lf 103916399665325)) (node (lf 9003056068993060733092) (lf 12617809956) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3522863)) (node (node (lf 2617548835) (lf 102258474139676) (lf 2617548835) (lf 2617548835)) (node (lf 954873085387358340) (lf 7674485122781442850828) (lf 954873085387358340) (lf 954873085387358340)) (lf 7584194605) (lf 3506533)))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 117653516156956) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 7674566187574735667212) (lf 5436416071) (lf 5436416071)) (lf 7449927727)) (node (node (lf 13624369291) (lf 139647037456412) (lf 13624369291) (lf 13624369291)) (node (lf 8707709976289488437388) (lf 1026915279751970860) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916739) (lf 5682272796012252938260) (lf 14295916739) (lf 14295916739)) (lf 7852433461)) (node (node (lf 117110136283283) (lf 117656670355510) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702591025317) (lf 1135024762163740726) (lf 134702591025317) (lf 134702591025317)) (node (lf 696349) (lf 7231844337501482516506) (lf 696349) (lf 696349)) (lf 3195149)) (node (node (lf 18143888187405) (lf 1144052852877934716) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576148527) (lf 1022421578413490188) (lf 34638576148527) (lf 34638576148527)) (node (lf 62129454227529) (lf 104465416306736) (lf 62129454227529) (lf 62129454227529)) (lf 3440961))) (node (node (node (lf 1155205) (lf 3539325) (lf 1155205) (lf 1155205)) (node (lf 3825541157) (lf 1144031961552699420) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 104463000387596) (lf 14564335817) (lf 14564335817)) (lf 13577312605488510992432)) (node (node (lf 113811198713999) (lf 837764097616855084) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015105904783) (lf 1135002771930923054) (lf 105015105904783) (lf 105015105904783)) (node (lf 117112149942421) (lf 87970862596116) (lf 117112149942421) (lf 117112149942421)) (lf 7986798647)) (node (node (lf 84023517546408279848181766) (lf 1135009369605242938) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93696104730989123407757334) (lf 9371900854828492554298) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 17114456223) (lf 107762474844186) (lf 17114456223) (lf 17114456223)) (lf 3227927)) (node (node (lf 10551816850933027127310) (lf 94563100622876) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1144019321196232862) (lf 16845635616) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 909421) (lf 13154877508) (lf 909421) (lf 909421)) (lf 3490127))) (node (node (node (lf 335889) (lf 95666571690012) (lf 335889) (lf 335889)) (node (lf 3154485291) (lf 1144001175226859550) (lf 3154485291) (lf 3154485291)) (node (lf 7315496973) (lf 7305586271203111387150) (lf 7315496973) (lf 7315496973)) (lf 958563)) (node (node (lf 5436088337) (lf 1144008872278605868) (lf 5436088337) (lf 5436088337)) (node (lf 97318524526737) (lf 7896161322331974303790) (lf 97318524526737) (lf 97318524526737)) (node (lf 16577667287) (lf 5903651740395191353366) (lf 16577667287) (lf 16577667287)) (lf 135256306548920)) (node (node (lf 5973155865) (lf 139646903238732) (lf 5973155865) (lf 5973155865)) (node (lf 105016045559987) (lf 1080980466318344268) (lf 105016045559987) (lf 105016045559987)) (node (lf 64328745918533) (lf 118757993938976) (lf 64328745918533) (lf 64328745918533)) (lf 3309861)) (node (node (lf 10671546511) (lf 1135002771930857500) (lf 10671546511) (lf 10671546511)) (node (lf 14161584323) (lf 2056380) (lf 14161584323) (lf 14161584323)) (node (lf 1958115) (lf 108864805060676) (lf 1958115) (lf 1958115)) (lf 3359067))) (node (node (node (lf 1384601) (lf 117656670355484) (lf 1384601) (lf 1384601)) (node (lf 11068262641749675245580) (lf 9298194927933650157598) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8781587041621250719886) (lf 91268994875406) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2023651)) (node (node (lf 3422740499) (lf 837768495663366196) (lf 3422740499) (lf 3422740499)) (node (lf 12148170915) (lf 9372080995515052818484) (lf 12148170915) (lf 12148170915)) (node (lf 1549287205720621080) (lf 101165136543766) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 1720444884563640382)) (node (node (lf 3959676955) (lf 1135024762768031830) (lf 3959676955) (lf 3959676955)) (node (lf 103916332548268) (lf 9298239990318203011150) (lf 103916332548268) (lf 103916332548268)) (node (lf 61029808136231) (lf 7010591501604692099110) (lf 61029808136231) (lf 61029808136231)) (lf 3408183)) (node (node (lf 8338730055520019054755) (lf 117653515976732) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026937276696404100) (lf 81373255860236) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 8389501005) (lf 3424615))))) (node (node (node (node (node (lf 90119) (lf 3260777) (lf 90119) (lf 90119)) (node (lf 88253503491431971867082756) (lf 139646432886812) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 5903651734897633214476) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175177901)) (node (node (lf 1006739467) (lf 126450682527749) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511141) (lf 9297942734051098345516) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396716465226540187664) (lf 855787292823371790) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2056371)) (node (node (lf 10403111059) (lf 1026919680013271092) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 113254932774966) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564368585) (lf 7231979443291280621590) (lf 14564368585) (lf 14564368585)) (lf 3416479)) (node (node (lf 86871821664394) (lf 1144039658604183652) (lf 86871821664394) (lf 86871821664394)) (node (lf 1564735) (lf 9372081013107238862932) (lf 1564735) (lf 1564735)) (node (lf 131407277777063) (lf 12617826342) (lf 131407277777063) (lf 131407277777063)) (lf 3277113))) (node (node (node (lf 1335435) (lf 3424627) (lf 1335435) (lf 1335435)) (node (lf 783718705347707014) (lf 139646433067036) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028805) (lf 6789149493632830849036) (lf 7047028805) (lf 7047028805)) (lf 17114734831)) (node (node (lf 81000833945388945089052676) (lf 837756401035460638) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34637770711055) (lf 7822347323339725979692) (lf 34637770711055) (lf 34637770711055)) (node (lf 1744981) (lf 6493947549655459119124) (lf 1744981) (lf 1744981)) (lf 16980549861)) (node (node (lf 954862087049461892) (lf 131950321729590) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857885867424759956) (lf 927843783054819386) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704884253) (lf 91269800181786) (lf 5704884253) (lf 5704884253)) (lf 3211535)) (node (node (lf 18144022454295) (lf 86866519113756) (lf 18144022454295) (lf 18144022454295)) (node (lf 34638307647519) (lf 124807187431444) (lf 34638307647519) (lf 34638307647519)) (node (lf 15638257893) (lf 118759067680816) (lf 15638257893) (lf 15638257893)) (lf 3227973))) (node (node (node (lf 188423) (lf 3473791) (lf 188423) (lf 188423)) (node (lf 11342766245) (lf 1144040757645852700) (lf 11342766245) (lf 11342766245)) (node (lf 630859) (lf 127552744914956) (lf 630859) (lf 630859)) (lf 132507192074449)) (node (node (lf 7600842263877932630150) (lf 927836090164428844) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715651726) (lf 8855274920576303972398) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098997070630109332) (lf 6789149498030877360148) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 17114783975)) (node (node (lf 963857191810515078) (lf 116553870311431) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3825655833) (lf 9298194943326812946490) (lf 3825655833) (lf 3825655833)) (node (lf 14564335777) (lf 90170691190816) (lf 14564335777) (lf 14564335777)) (lf 3490079)) (node (node (lf 10805829787) (lf 1035922479140667420) (lf 10805829787) (lf 10805829787)) (node (lf 3825606689) (lf 124807187578918) (lf 3825606689) (lf 3825606689)) (node (lf 909387) (lf 14497054808) (lf 909387) (lf 909387)) (lf 3342673))) (node (node (node (lf 1187975) (lf 9060139036) (lf 1187975) (lf 1187975)) (node (lf 11745468587) (lf 9371783745845017919518) (lf 11745468587) (lf 11745468587)) (node (lf 12322920481182758551622) (lf 7010456380421731205134) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 974899)) (node (node (lf 14026940559) (lf 95666437718062) (lf 14026940559) (lf 14026940559)) (node (lf 797232803100295312) (lf 9372026949020989390894) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430134423) (lf 84672461881366) (lf 14430134423) (lf 14430134423)) (lf 2089211)) (node (node (lf 10805780629) (lf 1135020364721520718) (lf 10805780629) (lf 10805780629)) (node (lf 105015911276699) (lf 1080981565829988428) (lf 105015911276699) (lf 105015911276699)) (node (lf 107598678076771388835266596) (lf 7010555471708161441828) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391789)) (node (node (lf 2214846493) (lf 954862082686615580) (lf 2214846493) (lf 2214846493)) (node (lf 55531042086981) (lf 16845946950) (lf 55531042086981) (lf 55531042086981)) (node (lf 2056395) (lf 8560226107782356140102) (lf 2056395) (lf 2056395)) (lf 3539291)))) (node (node (node (node (lf 286731) (lf 3457387) (lf 286731) (lf 286731)) (node (lf 125906229436579) (lf 963872580610506780) (lf 125906229436579) (lf 125906229436579)) (node (lf 7896134315035445444742) (lf 7674539165976971395084) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1135039063399366828)) (node (node (lf 10403029131) (lf 131950321729564) (lf 10403029131) (lf 10403029131)) (node (lf 103915460010125) (lf 1135001672419295276) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948497) (lf 12617629710) (lf 16174948497) (lf 16174948497)) (lf 9224480056518695862450)) (node (node (lf 14161240211) (lf 1135006071070359604) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447603) (lf 126450682921014) (lf 103916265447603) (lf 103916265447603)) (node (lf 1777865) (lf 118757322850326) (lf 1777865) (lf 1777865)) (lf 3178761)) (node (node (lf 837756402512576650) (lf 1135033558995271782) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8523341883) (lf 9372081014206750490710) (lf 8523341883) (lf 8523341883)) (node (lf 9076870068535266394310) (lf 846777896827027504) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440955))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 1135020364117164060) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512069) (lf 7674638245168773726220) (lf 13490512069) (lf 13490512069)) (lf 16040911055)) (node (node (lf 94567463469188) (lf 1026907585385365534) (lf 94567463469188) (lf 94567463469188)) (node (lf 91277957943849737030778894) (lf 9298122878036193493036) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 46734814781461) (lf 84672327663636) (lf 46734814781461) (lf 46734814781461)) (lf 16443547829)) (node (node (lf 47830836387863) (lf 139647037456438) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638441930791) (lf 1035930175722324026) (lf 34638441930791) (lf 34638441930791)) (node (lf 2089175) (lf 101165404979226) (lf 2089175) (lf 2089175)) (lf 3195157)) (node (node (lf 34636831121431) (lf 1080950779503951900) (lf 34636831121431) (lf 34636831121431)) (node (lf 105015911243935) (lf 1022405086409916438) (lf 105015911243935) (lf 105015911243935)) (node (lf 15638257833) (lf 104465953177656) (lf 15638257833) (lf 15638257833)) (lf 3260743))) (node (node (node (lf 1237127) (lf 86863432089605) (lf 1237127) (lf 1237127)) (node (lf 11879653541) (lf 6862963501421172195358) (lf 11879653541) (lf 11879653541)) (node (lf 44535388921869) (lf 81373390077966) (lf 44535388921869) (lf 44535388921869)) (lf 1085498367919587536)) (node (node (lf 2214731791) (lf 1026915279751708677) (lf 2214731791) (lf 2214731791)) (node (lf 3288719405) (lf 954858784151928878) (lf 3288719405) (lf 3288719405)) (node (lf 1761367) (lf 101165002326036) (lf 1761367) (lf 1761367)) (lf 16577667257)) (node (node (lf 3825410071) (lf 125353251864652) (lf 3825410071) (lf 3825410071)) (node (lf 12416622745) (lf 954876376337989708) (lf 12416622745) (lf 12416622745)) (node (lf 1876195) (lf 96767761055776) (lf 1876195) (lf 1876195)) (lf 3244321)) (node (node (lf 10805829775) (lf 810743593928343580) (lf 10805829775) (lf 10805829775)) (node (lf 175926021586976) (lf 11811971120) (lf 175926021586976) (lf 175926021586976)) (node (lf 614443) (lf 107764890763326) (lf 614443) (lf 614443)) (lf 3473751))) (node (node (node (lf 1187973) (lf 8926101532) (lf 1187973) (lf 1187973)) (node (lf 11745452171) (lf 1080950779504328734) (lf 11745452171) (lf 11745452171)) (node (lf 114912858300559) (lf 6789122473134578204686) (lf 114912858300559) (lf 114912858300559)) (lf 13651122103079349665842)) (node (node (lf 11879587985) (lf 1026916381478387758) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026295952) (lf 963869282075770932) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16577650839) (lf 7231844335302459260950) (lf 16577650839) (lf 16577650839)) (lf 139105000128748)) (node (node (lf 14563942553) (lf 1026937269984591879) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150619963546) (lf 1144039658134208588) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9003074085041039229124) (lf 101166076067876) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3408175)) (node (node (lf 10805829785) (lf 1080962874132037660) (lf 10805829785) (lf 10805829785)) (node (lf 97926681115943860034904068) (lf 16846225512) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 7584194661) (lf 3391845)))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 1138821) (lf 1138821)) (node (lf 8412490009117514285188) (lf 1144016568389681180) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466157489704943750) (lf 6493974566855176880140) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7584210991)) (node (node (lf 11476787339) (lf 138546786828295) (lf 11476787339) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 927836086473424940) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 696403) (lf 114358739402766) (lf 696403) (lf 696403)) (lf 8389566517)) (node (node (lf 83418980732527781374738436) (lf 113258623778870) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916265447589) (lf 1135020364117164086) (lf 103916265447589) (lf 103916265447589)) (node (lf 190221015138330) (lf 6789122479731647971354) (lf 190221015138330) (lf 190221015138330)) (lf 3293449)) (node (node (lf 15944730714125) (lf 1135039056419192944) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228243487) (lf 9372081028500401651824) (lf 4228243487) (lf 4228243487)) (node (lf 1908841) (lf 972880885416919088) (lf 1908841) (lf 1908841)) (lf 3350935))) (node (node (node (lf 172037) (lf 3416479) (lf 172037) (lf 172037)) (node (lf 3825541159) (lf 1144030862041055260) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 891816089708183564) (lf 14027399365) (lf 14027399365)) (lf 1974385)) (node (node (lf 81604190059559036492267526) (lf 810742499852582956) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524477583) (lf 9372080991117006307372) (lf 97318524477583) (lf 97318524477583)) (node (lf 5704818709) (lf 846764700808249364) (lf 5704818709) (lf 5704818709)) (lf 8523800663)) (node (node (lf 84022336846697872777953286) (lf 1035930177802911802) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 9298086856935755857978) (lf 34638307581975) (lf 34638307581975)) (node (lf 2089119) (lf 972880883940524058) (lf 2089119) (lf 2089119)) (lf 3326229)) (node (node (lf 34636696870927) (lf 810742494416699420) (lf 34636696870927) (lf 34636696870927)) (node (lf 105015844126878) (lf 1022413883174158368) (lf 105015844126878) (lf 105015844126878)) (node (lf 16175145161) (lf 1044939579771912254) (lf 16175145161) (lf 16175145161)) (lf 3408207))) (node (node (node (lf 335879) (lf 94566925828124) (lf 335879) (lf 335879)) (node (lf 15637815465) (lf 9297969747952281223198) (lf 15637815465) (lf 15637815465)) (node (lf 44535388872717) (lf 846759202847375374) (lf 44535388872717) (lf 44535388872717)) (lf 1085498367650955440)) (node (node (lf 3288473613) (lf 1080958477495304236) (lf 3288473613) (lf 3288473613)) (node (lf 7583703085) (lf 1144009971320061998) (lf 7583703085) (lf 7583703085)) (node (lf 12618104419007622332438) (lf 107762072190996) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 15638143161)) (node (node (lf 5972893717) (lf 131950321729612) (lf 5972893717) (lf 5972893717)) (node (lf 1414164371814629402) (lf 963886874261880908) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1876069) (lf 7674728328156437577760) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 10671579287) (lf 954858784151683100) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 15235219512) (lf 4765294659) (lf 4765294659)) (node (lf 2056429) (lf 127556100358206) (lf 2056429) (lf 2056429)) (lf 3227993))) (node (node (node (lf 1253521) (lf 116557158711324) (lf 1253521) (lf 1253521)) (node (lf 24741897609229) (lf 9298113863140357341214) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448463) (lf 846766899428884494) (lf 14027448463) (lf 14027448463)) (lf 2007251)) (node (node (lf 1543675923) (lf 1135002772669693998) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 8412670159695316156468) (lf 3959857203) (lf 3959857203)) (node (lf 12691760790363645214744) (lf 846773497035620374) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 1139548161054703804)) (node (node (lf 32437673631771) (lf 1144030862511161428) (lf 32437673631771) (lf 32437673631771)) (node (lf 139100906021045) (lf 9371900865823608832078) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003074083391570215076) (lf 104464611000356) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424565)) (node (node (lf 11208532131) (lf 5100716060) (lf 11208532131) (lf 11208532131)) (node (lf 1026930679425286276) (lf 78074720927756) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8389501029) (lf 3539301)))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 56628540203047) (lf 125351037075484) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286983) (lf 87970325725196) (lf 5973286983) (lf 5973286983)) (lf 8523735119)) (node (node (lf 7453250302387237781643) (lf 774706006252159006) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 1035922479140929580) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 5903633724897170210836) (lf 14295916691) (lf 14295916691)) (lf 2072821)) (node (node (lf 117110136316053) (lf 117656804573238) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025301) (lf 1144031961552699446) (lf 134702591025301) (lf 134702591025301)) (node (lf 1024077) (lf 7674566195271317061658) (lf 1024077) (lf 1024077)) (lf 3244301)) (node (node (lf 2214830101) (lf 774706000279355420) (lf 2214830101) (lf 2214830101)) (node (lf 34638576148511) (lf 16845471756) (lf 34638576148511) (lf 34638576148511)) (node (lf 62129454227497) (lf 7674728336952530599984) (lf 62129454227497) (lf 62129454227497)) (lf 3473729))) (node (node (node (lf 1220741) (lf 3359103) (lf 1220741) (lf 1220741)) (node (lf 7046766629) (lf 1135032458745249820) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 107761535320076) (lf 15638077641) (lf 15638077641)) (lf 111225344864161882050265136)) (node (node (lf 96217938911371) (lf 94563100622853) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015105872015) (lf 1144009971319881774) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311307415701) (lf 6789140490831622602772) (lf 119311307415701) (lf 119311307415701)) (lf 7986667575)) (node (node (lf 711652314142883974) (lf 1135009369739460666) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 93696104730988573316399126) (lf 8855401027962940342330) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 139652339712158) (lf 108861986488346) (lf 139652339712158) (lf 139652339712158)) (lf 3277079)) (node (node (lf 10551816850382935736334) (lf 927836086473162780) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 139650795946142) (lf 124807187562532) (lf 139650795946142) (lf 139650795946142)) (node (lf 893027) (lf 936857586761334854) (lf 893027) (lf 893027)) (lf 3178833))) (node (node (node (lf 598033) (lf 98964972404764) (lf 598033) (lf 598033)) (node (lf 3020251171) (lf 7600896314765679738910) (lf 3020251171) (lf 3020251171)) (node (lf 100344827885064449117683724) (lf 82472901722126) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 958547)) (node (node (lf 5436219409) (lf 810743599364210734) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849709) (lf 9371900848231422787630) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564384919) (lf 6493947550754970746902) (lf 14564384919) (lf 14564384919)) (lf 1108019664322756792)) (node (node (lf 10268893333) (lf 954876379626373198) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559979) (lf 1135023662652096588) (lf 105016045559979) (lf 105016045559979)) (node (lf 64328208785445) (lf 6789149506826970382372) (lf 64328208785445) (lf 64328208785445)) (lf 3162407)) (node (node (lf 12819095703) (lf 1144009971319816220) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 15235268670) (lf 13624729795) (lf 13624729795)) (node (lf 2056431) (lf 8560226106682844512324) (lf 2056431) (lf 2056431)) (lf 3391835))) (node (node (node (lf 1646745) (lf 117653515763719) (lf 1646745) (lf 1646745)) (node (lf 11068532859376786292772) (lf 9298239963929923944478) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1712209) (lf 846773496498749454) (lf 1712209) (lf 1712209)) (lf 2023635)) (node (node (lf 10134659219) (lf 98964972601396) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 927843783054671926) (lf 12148170899) (lf 12148170899)) (node (lf 14564384981) (lf 855787293360242710) (lf 14564384981) (lf 14564384981)) (lf 210015244697662)) (node (node (lf 85231410240267290920763402) (lf 1135024762902249558) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1135011022429913260) (lf 9372081009808703979598) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 108203214782563847118798918) (lf 7231952430489609371686) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424567)) (node (node (lf 1351717) (lf 125351036895260) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 5903633720499123699724) (lf 1630279) (lf 1630279)) (lf 8389500973) (lf 3457383))))) (node (node (node (node (node (lf 155655) (lf 3309929) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 102259682131996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 6493947545257412608012) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16980484325)) (node (node (lf 1812045835) (lf 126452763508764) (lf 1812045835) (lf 1812045835)) (node (lf 97318390243469) (lf 9371729710346070769708) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716465226405969936) (lf 891816089842401294) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 1859795)) (node (node (lf 12013723795) (lf 1026919677798285319) (lf 12013723795) (lf 12013723795)) (node (lf 11363716797751741530148) (lf 116553870311478) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1777877) (lf 104463671476246) (lf 1777877) (lf 1777877)) (lf 3514795)) (node (node (lf 102265185853586) (lf 1144039658738401380) (lf 102265185853586) (lf 102265185853586)) (node (lf 4228341815) (lf 9298194958719975735382) (lf 4228341815) (lf 4228341815)) (node (lf 128108608413863) (lf 7231979452087373643814) (lf 128108608413863) (lf 128108608413863)) (lf 3309881))) (node (node (node (lf 1597579) (lf 3539315) (lf 1597579) (lf 1597579)) (node (lf 8486285992611741450374) (lf 954876376337989660) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 91268860657676) (lf 5973352521) (lf 5973352521)) (lf 16175194319)) (node (node (lf 81000834017446539126980612) (lf 86870478913566) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169894) (lf 8855364991469339918380) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933972369477) (lf 846761402273316884) (lf 48933972369477) (lf 48933972369477)) (lf 16980549845)) (node (node (lf 954862087250813060) (lf 138547391594550) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9002839869819446395028) (lf 954865381221695546) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389304349) (lf 846773497304055834) (lf 8389304349) (lf 8389304349)) (lf 3244303)) (node (node (lf 18144022454287) (lf 927828389891653660) (lf 18144022454287) (lf 18144022454287)) (node (lf 69823216672815) (lf 1022421578950361108) (lf 69823216672815) (lf 69823216672815)) (node (lf 128108608659625) (lf 127555160834096) (lf 128108608659625) (lf 128108608659625)) (lf 3260741))) (node (node (node (lf 319495) (lf 3506559) (lf 319495) (lf 319495)) (node (lf 11879653543) (lf 1135039055815114780) (lf 11879653543) (lf 11879653543)) (node (lf 647243) (lf 5534689832924518449166) (lf 647243) (lf 647243)) (lf 132507057856721)) (node (node (lf 7600842271574581174406) (lf 954857684640038917) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781505959783715618958) (lf 9297996778346138517550) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9002984002601856041108) (lf 91269397528596) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577781975)) (node (node (lf 1253401) (lf 117656670355532) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 9298239979323086733370) (lf 3825639465) (lf 3825639465)) (node (lf 14497218720) (lf 6494001599448057430048) (lf 14497218720) (lf 14497218720)) (lf 3522847)) (node (node (lf 88521357582479) (lf 1080958476085461020) (lf 88521357582479) (lf 88521357582479)) (node (lf 1441185969377509408) (lf 1130507971215212582) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 909355) (lf 15570796648) (lf 909355) (lf 909355)) (lf 3424597))) (node (node (node (lf 1253511) (lf 102263507337244) (lf 1253511) (lf 1253511)) (node (lf 12550774955) (lf 927828389892030494) (lf 12550774955) (lf 12550774955)) (node (lf 12322920481182758551566) (lf 7231817309306648477710) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 811091)) (node (node (lf 10805715085) (lf 927837189676056622) (lf 10805715085) (lf 10805715085)) (node (lf 1080961229026328744) (lf 9372080992216517935150) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 118211661586583) (lf 6493974572352735019030) (lf 118211661586583) (lf 118211661586583)) (lf 2056379)) (node (node (lf 12416393365) (lf 1135020364855738446) (lf 12416393365) (lf 12416393365)) (node (lf 105015911211163) (lf 1135024762163740748) (lf 105015911211163) (lf 105015911211163)) (node (lf 130307766132933) (lf 96768029491236) (lf 130307766132933) (lf 130307766132933)) (lf 3440941)) (node (node (lf 2214846489) (lf 963869282075574300) (lf 2214846489) (lf 2214846489)) (node (lf 97926090784102505085681668) (lf 16846028880) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2056363) (lf 118760544075846) (lf 2056363) (lf 2056363)) (lf 3318163)))) (node (node (node (node (lf 548875) (lf 3506539) (lf 548875) (lf 548875)) (node (lf 125905692598437) (lf 1035930175722176540) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 84671790792716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7584211047)) (node (node (lf 11476770955) (lf 131950455947292) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884109) (lf 837764093791649836) (lf 130304812884109) (lf 130304812884109)) (node (lf 1080978823360086160) (lf 104463134605326) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 2007157)) (node (node (lf 1220629) (lf 1144013270325116980) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 131948912148534) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777817) (lf 6051252716781923729434) (lf 1777817) (lf 1777817)) (lf 3211529)) (node (node (lf 18143888236565) (lf 1144040758115811430) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228309039) (lf 9372081021903331885156) (lf 4228309039) (lf 4228309039)) (node (lf 9076870068535266394278) (lf 101166881374256) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473723))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1144027563506122780) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 96766418878476) (lf 14027399367) (lf 14027399367)) (lf 16040911023)) (node (node (lf 94567664820356) (lf 1035914784640122910) (lf 94567664820356) (lf 94567664820356)) (node (lf 97318524510375) (lf 9298194935630231552044) (lf 97318524510375) (lf 97318524510375)) (node (lf 5973385285) (lf 6051252713483388846100) (lf 5973385285) (lf 5973385285)) (lf 16443416757)) (node (node (lf 47832447000599) (lf 102263507484730) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638441930775) (lf 1080966172667117626) (lf 34638441930775) (lf 34638441930775)) (node (lf 1761439) (lf 855787293628678170) (lf 1761439) (lf 1761439)) (lf 3227925)) (node (node (lf 34636831121423) (lf 1134993975837704220) (lf 34636831121423) (lf 34636831121423)) (node (lf 140200551866543) (lf 16845553686) (lf 140200551866543) (lf 140200551866543)) (node (lf 16175145189) (lf 107764488110136) (lf 16175145189) (lf 16175145189)) (lf 3342663))) (node (node (node (lf 1368199) (lf 86870344319004) (lf 1368199) (lf 1368199)) (node (lf 12416524453) (lf 774706002426953758) (lf 12416524453) (lf 12416524453)) (node (lf 42336231399437) (lf 5682272792713718054926) (lf 42336231399437) (lf 42336231399437)) (lf 1085498367919587504)) (node (node (lf 3288473615) (lf 1026915281966759980) (lf 3288473615) (lf 3288473615)) (node (lf 62125695688749) (lf 963865983540887598) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106488855) (lf 972880883537870868) (lf 48934106488855) (lf 48934106488855)) (lf 16443580633)) (node (node (lf 5972893719) (lf 126450682920965) (lf 5972893719) (lf 5972893719)) (node (lf 101716906541208) (lf 963883575726948428) (lf 101716906541208) (lf 101716906541208)) (node (lf 1892579) (lf 101165807632416) (lf 1892579) (lf 1892579)) (lf 3277089)) (node (node (lf 12819112095) (lf 95661135872028) (lf 12819112095) (lf 12819112095)) (node (lf 1441185969377509408) (lf 15235153968) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 13355938164704931299370) (lf 108864402407486) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3490135))) (node (node (node (lf 1253509) (lf 9060319260) (lf 1253509) (lf 1253509)) (node (lf 12550758563) (lf 1134993975838081054) (lf 12550758563) (lf 12550758563)) (node (lf 14027448519) (lf 7010483402019495477262) (lf 14027448519) (lf 14027448519)) (lf 2023669)) (node (node (lf 14027071633) (lf 1035923580733145134) (lf 14027071633) (lf 14027071633)) (node (lf 1080961228892078224) (lf 1080962874132234292) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 135804116066455) (lf 87970996813846) (lf 135804116066455) (lf 135804116066455)) (lf 1139548161054703804)) (node (node (lf 14564139161) (lf 1035944471454072916) (lf 14564139161) (lf 14564139161)) (node (lf 9224218816401005428890) (lf 1144040757645852748) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9003074085041039229092) (lf 855787294299766820) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3440943)) (node (node (lf 10805829777) (lf 1135006070465789980) (lf 10805829777) (lf 10805829777)) (node (lf 117111478853827) (lf 5903597691702104670220) (lf 117111478853827) (lf 117111478853827)) (lf 8389533805) (lf 3424613)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 113254932774940) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 846764700271378444) (lf 1646665) (lf 1646665)) (lf 8523735143)) (node (node (lf 13624270987) (lf 138547525812252) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 954857684640301100) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 712787) (lf 118756785979406) (lf 712787) (lf 712787)) (lf 7852564565)) (node (node (lf 83418980840614172431630340) (lf 113258757996598) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447573) (lf 1026937269984591926) (lf 103916265447573) (lf 103916265447573)) (node (lf 696397) (lf 846764701210902554) (lf 696397) (lf 696397)) (lf 3326217)) (node (node (lf 1946378261) (lf 1144046255673950320) (lf 1946378261) (lf 1946378261)) (node (lf 8523341871) (lf 1022405085738827788) (lf 8523341871) (lf 8523341871)) (node (lf 62129454243941) (lf 12617908272) (lf 62129454243941) (lf 62129454243941)) (lf 3375425))) (node (node (node (lf 303109) (lf 3441021) (lf 303109) (lf 303109)) (node (lf 7046766631) (lf 1080981565829988380) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 972880883000999948) (lf 14564270277) (lf 14564270277)) (lf 62129454063665)) (node (node (lf 81605370651179753903570950) (lf 94561624227845) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 131403519221927) (lf 837765192095285294) (lf 131403519221927) (lf 131403519221927)) (node (lf 102762974708232082422267924) (lf 7010483405318030360596) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8523800631)) (node (node (lf 84023517438318590189256710) (lf 1035930177937129530) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104730989123407855654) (lf 9371873833230728282170) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430101663) (lf 12617728026) (lf 14430101663) (lf 14430101663)) (lf 3162391)) (node (node (lf 34636696838159) (lf 94561624227868) (lf 34636696838159) (lf 34636696838159)) (node (lf 139650796044462) (lf 1022421579755667488) (lf 139650796044462) (lf 139650796044462)) (node (lf 16175145129) (lf 12752224318) (lf 16175145129) (lf 16175145129)) (lf 3440975))) (node (node (node (lf 598023) (lf 94567060045852) (lf 598023) (lf 598023)) (node (lf 15637881001) (lf 837756396002263070) (lf 15637881001) (lf 15637881001)) (node (lf 5436448781) (lf 7010438366023221690382) (lf 5436448781) (lf 5436448781)) (lf 1085497268139327664)) (node (node (lf 5435957261) (lf 1135001673023848492) (lf 5435957261) (lf 5435957261)) (node (lf 7583703081) (lf 7822347324439237607470) (lf 7583703081) (lf 7583703081)) (node (lf 119311441748119) (lf 114359142055956) (lf 119311441748119) (lf 119311441748119)) (lf 135256306680024)) (node (node (lf 3825475609) (lf 138546787221509) (lf 3825475609) (lf 3825475609)) (node (lf 1414164371814563866) (lf 1026937269984591948) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 64328477483045) (lf 107762877497376) (lf 64328477483045) (lf 64328477483045)) (lf 3227941)) (node (node (lf 10671579279) (lf 1026916379263352860) (lf 10671579279) (lf 10671579279)) (node (lf 13356277955) (lf 16845832248) (lf 13356277955) (lf 13356277955)) (node (lf 1941707) (lf 7674737355146901635140) (lf 1941707) (lf 1941707)) (lf 3277145))) (node (node (node (lf 1384593) (lf 116557292929052) (lf 1384593) (lf 1384593)) (node (lf 26941055082509) (lf 9298122870339612098590) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 90169483231246) (lf 16040714439) (lf 16040714439)) (lf 2007219)) (node (node (lf 1812111379) (lf 1144009971790233646) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 9298122882434240004148) (lf 3959873587) (lf 3959873587)) (node (lf 12691760790363645214744) (lf 7231916392896497319958) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 2089087)) (node (node (lf 2080612379) (lf 1026938371710943318) (lf 2080612379) (lf 2080612379)) (node (lf 139100906021037) (lf 8855401038958056620110) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892455) (lf 8560081975002093977638) (lf 1892455) (lf 1892455)) (lf 3473717)) (node (node (lf 11476983971) (lf 113254932594716) (lf 11476983971) (lf 11476983971)) (node (lf 8412670170696942895236) (lf 6493920523659648335884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7315693645) (lf 3359079)))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 126450682920988) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028807) (lf 7010501415318493364236) (lf 7047028807) (lf 7047028807)) (lf 8523735087)) (node (node (lf 1155085) (lf 783713205506916382) (lf 1155085) (lf 1155085)) (node (lf 34637904994343) (lf 1080958476085723180) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134467) (lf 6493929535256949604372) (lf 14430134467) (lf 14430134467)) (lf 2007269)) (node (node (lf 810731505810817156) (lf 125353251864630) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996881045) (lf 1135032458745249846) (lf 103915996881045) (lf 103915996881045)) (node (lf 630813) (lf 87971265249306) (lf 630813) (lf 630813)) (lf 3260685)) (node (node (lf 2214830093) (lf 810734797835190300) (lf 2214830093) (lf 2214830093)) (node (lf 69823216705591) (lf 15234875406) (lf 69823216705591) (lf 69823216705591)) (node (lf 13282128667113555558440) (lf 107763951239216) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3522881))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 3825606697) (lf 1144039658134208540) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 108861046964236) (lf 15638143177) (lf 15638143177)) (lf 13577312605488510795824)) (node (node (lf 113811198828687) (lf 94566926090284) (lf 113811198828687) (lf 113811198828687)) (node (lf 7010555477762724118670) (lf 837765193303277614) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 134704470204565) (lf 7010501419716539875348) (lf 134704470204565) (lf 134704470204565)) (lf 2089207)) (node (node (lf 7895918115861830975622) (lf 1144016568860000314) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 9298122885732774887482) (lf 1515577) (lf 1515577)) (node (lf 1777873) (lf 114359544709146) (lf 1777873) (lf 1777873)) (lf 3293463)) (node (node (lf 88521357615255) (lf 954857684640038940) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228325425) (lf 138001327095844) (lf 4228325425) (lf 4228325425)) (node (lf 893003) (lf 13289095238) (lf 893003) (lf 893003)) (lf 3211601))) (node (node (node (lf 598057) (lf 98965106622492) (lf 598057) (lf 598057)) (node (lf 3959791659) (lf 7822257243650597011486) (lf 3959791659) (lf 3959791659)) (node (lf 1695823) (lf 5903651735997144842254) (lf 1695823) (lf 1695823)) (lf 958515)) (node (node (lf 9731956877) (lf 95666437537838) (lf 9731956877) (lf 9731956877)) (node (lf 132503030849705) (lf 9298122879135705120814) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311441649815) (lf 846761402407534614) (lf 119311441649815) (lf 119311441649815)) (lf 135255501242552)) (node (node (lf 10805780631) (lf 963883579015348302) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559963) (lf 1144030862041055308) (lf 105016045559963) (lf 105016045559963)) (node (lf 107598678076773038304280644) (lf 7010510435711887654948) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227943)) (node (node (lf 12819095695) (lf 98959670804508) (lf 12819095695) (lf 12819095695)) (node (lf 14161600707) (lf 16845881406) (lf 14161600707) (lf 14161600707)) (node (lf 1958091) (lf 114362363281476) (lf 1958091) (lf 1958091)) (lf 3440987))) (node (node (node (lf 1646761) (lf 117656804573212) (lf 1646761) (lf 1646761)) (node (lf 11068532859376786292748) (lf 9372080983420424912926) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 62127843434573) (lf 7010555459613533536270) (lf 62127843434573) (lf 62127843434573)) (lf 2023603)) (node (node (lf 10403094675) (lf 927840488210939956) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 954865381221548086) (lf 12550824099) (lf 12550824099)) (node (lf 14564384981) (lf 891816090379272214) (lf 14564384981) (lf 14564384981)) (lf 210015244632126)) (node (node (lf 102815008776339) (lf 1035953267547095140) (lf 102815008776339) (lf 102815008776339)) (node (lf 138551150198964) (lf 9371909876321398472788) (lf 138551150198964) (lf 138551150198964)) (node (lf 108203214782563847118798886) (lf 8560118003799113007142) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473719)) (node (node (lf 55528357437477) (lf 126450682740764) (lf 55528357437477) (lf 55528357437477)) (node (lf 47834058006599) (lf 6493929530858903093260) (lf 47834058006599) (lf 47834058006599)) (lf 7315497005) (lf 3506535))))) (node (node (node (node (node (lf 548871) (lf 3359083) (lf 548871) (lf 548871)) (node (lf 88255274414891845003001860) (lf 927843783054671900) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023060679) (lf 846761401736445964) (lf 127008023060679) (lf 127008023060679)) (lf 15906676909)) (node (node (lf 1812062219) (lf 126452897726492) (lf 1812062219) (lf 1812062219)) (node (lf 130304007577765) (lf 810742496027377708) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174948559) (lf 936852086116188174) (lf 16174948559) (lf 16174948559)) (lf 1859763)) (node (node (lf 14161207443) (lf 1035926879268028468) (lf 14161207443) (lf 14161207443)) (node (lf 11363716797751741530132) (lf 117653516156982) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14564368585) (lf 108861718052886) (lf 14564368585) (lf 14564368585)) (lf 3547567)) (node (node (lf 102265185853578) (lf 1080990363332509798) (lf 102265185853578) (lf 102265185853578)) (node (lf 4228341807) (lf 9371981935014948159574) (lf 4228341807) (lf 4228341807)) (node (lf 131407143297191) (lf 104464745218086) (lf 131407143297191) (lf 131407143297191)) (lf 3359035))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 1035920284480454790) (lf 963883575726948380) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047094345) (lf 7010555458514021908492) (lf 7047094345) (lf 7047094345)) (lf 16175194287)) (node (node (lf 774698310208405636) (lf 954849991347306526) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91277957943850287122169870) (lf 9298086849239174463532) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5704933445) (lf 7010456383720266088468) (lf 5704933445) (lf 5704933445)) (lf 16980549813)) (node (node (lf 1237015) (lf 138547525812278) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 963872580610654266) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389238813) (lf 7231916395095520575514) (lf 8389238813) (lf 8389238813)) (lf 3260687)) (node (node (lf 34636831121435) (lf 954849988058529820) (lf 34636831121435) (lf 34636831121435)) (node (lf 69823216672799) (lf 1022435872601735188) (lf 69823216672799) (lf 69823216672799)) (node (lf 16175145191) (lf 855787295641944120) (lf 16175145191) (lf 16175145191)) (lf 3342661))) (node (node (node (lf 581639) (lf 3539327) (lf 581639) (lf 581639)) (node (lf 12416524455) (lf 1144046255204073500) (lf 12416524455) (lf 12416524455)) (node (lf 113263322349706) (lf 5682263785514463297550) (lf 113263322349706) (lf 113263322349706)) (lf 132507057856689)) (node (node (lf 1187857) (lf 954857687928700972) (lf 1187857) (lf 1187857)) (node (lf 8781505959233624260750) (lf 9371783754641110941742) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098995421161226388) (lf 7010555462912068419604) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16577798361)) (node (node (lf 1677910037) (lf 117656804573260) (lf 1677910037) (lf 1677910037)) (node (lf 11511025036863824265240) (lf 9372026955618059157562) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 827491) (lf 6789149504627947126816) (lf 827491) (lf 827491)) (lf 3178785)) (node (node (lf 105014166282391) (lf 1135001672419213340) (lf 105014166282391) (lf 105014166282391)) (node (lf 175926021652528) (lf 15235072038) (lf 175926021652528) (lf 175926021652528)) (node (lf 811083) (lf 7305793463174249873470) (lf 811083) (lf 811083)) (lf 3408215))) (node (node (node (lf 1384583) (lf 102263641554972) (lf 1384583) (lf 1384583)) (node (lf 11745452195) (lf 954849988058906654) (lf 11745452195) (lf 11745452195)) (node (lf 12322920480632667160590) (lf 84671925010446) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 811059)) (node (node (lf 11879456909) (lf 954858787440328750) (lf 11879456909) (lf 11879456909)) (node (lf 8855234388183685070992) (lf 9297996781644673400884) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16577650887) (lf 6789122477532624715798) (lf 16577650887) (lf 16577650887)) (lf 2072701)) (node (node (lf 14563877013) (lf 963886877416013908) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029098) (lf 1144031961552699468) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 134705812644005) (lf 7231952429390097743908) (lf 134705812644005) (lf 134705812644005)) (lf 3457325)) (node (node (lf 2214846481) (lf 1026919677798285340) (lf 2214846481) (lf 2214846481)) (node (lf 97926681079912863791333380) (lf 16846094424) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9224444023323630321834) (lf 118761215164496) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3514795)))) (node (node (node (node (lf 286739) (lf 3539307) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 1080966172666970140) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 6051252709085342334988) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8523751535)) (node (node (lf 13624254603) (lf 138546786828293) (lf 13624254603) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 7600896322462261133356) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 107761669537806) (lf 1728595) (lf 1728595)) (lf 8389566565)) (node (node (lf 46732801187861) (lf 102263507337270) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740181) (lf 138546787221558) (lf 101716973740181) (lf 101716973740181)) (node (lf 679963) (lf 6125039693076896153626) (lf 679963) (lf 679963)) (lf 3227913)) (node (node (lf 18143888236557) (lf 1144040758250029158) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228309023) (lf 9298240003512342544486) (lf 4228309023) (lf 4228309023)) (node (lf 9076843046387410583718) (lf 891816092124102704) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506491))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 2751782949) (lf 1080980466318344220) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 101164465455116) (lf 14564270279) (lf 14564270279)) (lf 17114718383)) (node (node (lf 1171471) (lf 1134993976442454046) (lf 1171471) (lf 1171471)) (node (lf 105015240155307) (lf 9298239971626505338924) (lf 105015240155307) (lf 105015240155307)) (node (lf 5973385237) (lf 6125039689778361270292) (lf 5973385237) (lf 5973385237)) (lf 2023543)) (node (node (lf 30238650327059) (lf 954865384510095418) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772698647) (lf 1135009369000869946) (lf 31339772698647) (lf 31339772698647)) (node (lf 2089167) (lf 891816090647707674) (lf 2089167) (lf 2089167)) (lf 3277077)) (node (node (lf 17044242358287) (lf 1144001175226662940) (lf 17044242358287) (lf 17044242358287)) (node (lf 140200551866527) (lf 1022405086678351898) (lf 140200551866527) (lf 140200551866527)) (node (lf 15638241481) (lf 127555697705016) (lf 15638241481) (lf 15638241481)) (lf 3490125))) (node (node (node (lf 1630343) (lf 86863432089607) (lf 1630343) (lf 1630343)) (node (lf 15637749925) (lf 783713201681711134) (lf 15637749925) (lf 15637749925)) (node (lf 5167996941) (lf 5903633721598635327502) (lf 5167996941) (lf 5167996941)) (lf 8892402629997261095088)) (node (node (lf 5435957263) (lf 1035922481221517356) (lf 5435957263) (lf 5435957263)) (node (lf 7583703087) (lf 1035923578652557358) (lf 7583703087) (lf 7583703087)) (node (lf 12618104419557713788998) (lf 12617678868) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 16443580601)) (node (node (lf 2214797333) (lf 126452763508812) (lf 2214797333) (lf 2214797333)) (node (lf 1531963) (lf 1135020364117164108) (lf 1531963) (lf 1531963)) (node (lf 1859779) (lf 12617777184) (lf 1859779) (lf 1859779)) (lf 3326241)) (node (node (lf 87421577519247) (lf 837765192095219740) (lf 87421577519247) (lf 87421577519247)) (node (lf 175925618933792) (lf 16845766704) (lf 175925618933792) (lf 175925618933792)) (node (lf 1958125) (lf 114361960628286) (lf 1958125) (lf 1958125)) (lf 3178841))) (node (node (node (lf 1384581) (lf 113258623778844) (lf 1384581) (lf 1384581)) (node (lf 12550758539) (lf 7822347315643144585246) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967751) (lf 7231844330904412749838) (lf 131405666967751) (lf 131405666967751)) (lf 2056437)) (node (node (lf 14027202705) (lf 1080959577006932014) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 1135006070465986612) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 90170020102166) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 139105000128700)) (node (node (lf 7969822190145161576596) (lf 1080980467727859796) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227823600260169882) (lf 1144046255204073548) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8707908163813707907236) (lf 972880884611612708) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3457327)) (node (node (lf 88521290481808) (lf 1144013269854748700) (lf 88521290481808) (lf 88521290481808)) (node (lf 125908377182403) (lf 846754804666581004) (lf 125908377182403) (lf 125908377182403)) (lf 7584194637) (lf 3457381)))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855876) (lf 116553870311452) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4899528773) (lf 7010483400919983849484) (lf 4899528773) (lf 4899528773)) (lf 7449927759)) (node (node (lf 11476885643) (lf 139646903238684) (lf 11476885643) (lf 11476885643)) (node (lf 8707709974640019669132) (lf 963864884029259820) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430150867) (lf 127552879132686) (lf 14430150867) (lf 14430150867)) (lf 7852564533)) (node (node (lf 83418980840616371656237060) (lf 116557158711350) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101716973625493) (lf 1144030862041055286) (lf 101716973625493) (lf 101716973625493)) (node (lf 1024085) (lf 7010483408616565243930) (lf 1024085) (lf 1024085)) (lf 3178765)) (node (node (lf 1946378253) (lf 1144052852743716988) (lf 1946378253) (lf 1946378253)) (node (lf 8523341855) (lf 792710506875322380) (lf 8523341855) (lf 8523341855)) (node (lf 62129454243913) (lf 7231979457584931782704) (lf 62129454243913) (lf 62129454243913)) (lf 3408193))) (node (node (node (lf 565253) (lf 3473789) (lf 565253) (lf 565253)) (node (lf 3288670245) (lf 1135024762163740700) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 12617613324) (lf 15638012101) (lf 15638012101)) (lf 13577312605488510992464)) (node (node (lf 96216999387275) (lf 94566925910060) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015240155279) (lf 954858784151748654) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311307530437) (lf 7674566191972782178324) (lf 119311307530437) (lf 119311307530437)) (lf 7986798679)) (node (node (lf 84023517546404981246148614) (lf 1080966174076698682) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855638) (lf 7896161328929044070458) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17114521759) (lf 104463939911706) (lf 17114521759) (lf 17114521759)) (lf 3211543)) (node (node (lf 10551816850933027127318) (lf 837764092583575580) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 139650796044446) (lf 15235022880) (lf 139650796044446) (lf 139650796044446)) (node (lf 8855486620552901755048) (lf 972885284268736580) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457359))) (node (node (node (lf 335877) (lf 95666437472284) (lf 335877) (lf 335877)) (node (lf 1400875) (lf 1134993975837900830) (lf 1400875) (lf 1400875)) (node (lf 5167947789) (lf 7231799294908138962958) (lf 5167947789) (lf 5167947789)) (lf 974965)) (node (node (lf 3288604689) (lf 1144008871808172037) (lf 3288604689) (lf 3288604689)) (node (lf 7583703057) (lf 9298086850338686091310) (lf 7583703057) (lf 7583703057)) (node (lf 14564384967) (lf 118757188632596) (lf 14564384967) (lf 14564384967)) (lf 135256306679992)) (node (node (lf 5972959257) (lf 138547391594572) (lf 5972959257) (lf 5972959257)) (node (lf 11584834533905444192282) (lf 1035944469373550668) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 57731139018789) (lf 108862389141536) (lf 57731139018789) (lf 57731139018789)) (lf 3260709)) (node (node (lf 12819095707) (lf 1080959575597105180) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 1540195) (lf 13624713411) (lf 13624713411)) (node (lf 1941675) (lf 8560181070686570725444) (lf 1941675) (lf 1941675)) (lf 3342681))) (node (node (node (lf 1646737) (lf 117653515763717) (lf 1646737) (lf 1646737)) (node (lf 59926403915789) (lf 9298185920734395400222) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893165199) (lf 6789149494732342476814) (lf 13893165199) (lf 13893165199)) (lf 2056439)) (node (node (lf 1812127763) (lf 98964972421172) (lf 1812127763) (lf 1812127763)) (node (lf 12550840499) (lf 9298194940028278063156) (lf 12550840499) (lf 12550840499)) (node (lf 1549287205854838808) (lf 96767089967126) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 210015244697710)) (node (node (lf 3959660571) (lf 1080981567239487574) (lf 3959660571) (lf 3959660571)) (node (lf 139100905971885) (lf 9298122896727891165262) (lf 139100905971885) (lf 139100905971885)) (node (lf 57731273252903) (lf 96768163708966) (lf 57731273252903) (lf 57731273252903)) (lf 3522869)) (node (node (lf 12013854883) (lf 116553870131228) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276495052932) (lf 7010429357724455305228) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7315693613) (lf 3408231)))) (node (node (node (node (lf 1335431) (lf 3359091) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 131948912148508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416069) (lf 90169349013516) (lf 5436416069) (lf 5436416069)) (lf 7449731119)) (node (node (lf 42334217805837) (lf 810734803271188510) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189316623) (lf 1135001672419475500) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 82473304375316) (lf 14430134419) (lf 14430134419)) (lf 2007253)) (node (node (lf 954846693886673028) (lf 126452763508790) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 6936804533563976614036) (lf 1135039055815114806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1024029) (lf 90170288537626) (lf 1024029) (lf 1024029)) (lf 3326221)) (node (node (lf 1946329101) (lf 86865042718748) (lf 1946329101) (lf 1946329101)) (node (lf 69823216705583) (lf 16845488142) (lf 69823216705583) (lf 69823216705583)) (node (lf 13282160193960214593576) (lf 108863462883376) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3547567))) (node (node (node (lf 1613957) (lf 3408255) (lf 1613957) (lf 1613957)) (node (lf 7046832169) (lf 1080990361923141660) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 114358605185036) (lf 1663051) (lf 1663051)) (lf 13577312605488242360368)) (node (node (lf 6420178585566483398790) (lf 94563100622855) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715651750) (lf 7600896323561772761134) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098997070630109380) (lf 90169885884436) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 2023655)) (node (node (lf 963853893275631750) (lf 113258623778892) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825655861) (lf 9371909862027747311674) (lf 3825655861) (lf 3825655861)) (node (lf 1777825) (lf 118757591285786) (lf 1777825) (lf 1777825)) (lf 3162395)) (node (node (lf 88521357615247) (lf 963864884028997660) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228325409) (lf 15235055652) (lf 4228325409) (lf 4228325409)) (node (lf 892971) (lf 972891881338503248) (lf 892971) (lf 892971)) (lf 3244369))) (node (node (node (lf 79791760605869320014184452) (lf 8925921308) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3020251147) (lf 8855274911780210950174) (lf 3020251147) (lf 3020251147)) (node (lf 44535523139599) (lf 6493947546356924235790) (lf 44535523139599) (lf 44535523139599)) (lf 974947)) (node (node (lf 10805715087) (lf 95666571755566) (lf 10805715087) (lf 10805715087)) (node (lf 132503030849681) (lf 9371909855430677545006) (lf 132503030849681) (lf 132503030849681)) (node (lf 135804250415255) (lf 7010456384819777716246) (lf 135804250415255) (lf 135804250415255)) (lf 134155989614776)) (node (node (lf 12416393367) (lf 1026933973664432206) (lf 12416393367) (lf 12416393367)) (node (lf 103916399648923) (lf 1026938369496236108) (lf 103916399648923) (lf 103916399648923)) (node (lf 107598678076773038304280612) (lf 7674593222366639472676) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260711)) (node (node (lf 7010483411371519295630) (lf 98961147199516) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1613893) (lf 15235317828) (lf 1613893) (lf 1613893)) (node (lf 1958059) (lf 118760409858116) (lf 1958059) (lf 1958059)) (lf 3473755))) (node (node (node (lf 7379454317793767374980) (lf 125351036682245) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11068532859376786243596) (lf 783720898263105580) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 62127843418129) (lf 96766553096206) (lf 62127843418129) (lf 62127843418129)) (lf 2056419)) (node (node (lf 12013707411) (lf 954862085975212084) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 1135009369000722486) (lf 12550824083) (lf 12550824083)) (node (lf 1777879) (lf 936852086653059094) (lf 1777879) (lf 1777879)) (lf 1720444884563640382)) (node (node (lf 102815008776331) (lf 1080989263820882020) (lf 102815008776331) (lf 102815008776331)) (node (lf 138551150198956) (lf 9298185950421209350228) (lf 138551150198956) (lf 138551150198956)) (node (lf 108203214782563297027211302) (lf 101166210285606) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3522871)) (node (node (lf 55528894308389) (lf 131948911968284) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687948871) (lf 846759202713157644) (lf 56630687948871) (lf 56630687948871)) (lf 16175177957) (lf 3539303))))))
set_option maxRecDepth 524288 in
private def p24377 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x61c2a985471e1618cc28684ff0a0a2c641fc86b30bc6176c3728049009e24ec4c5838b08f218544b2c6ff168225921fcc98f00fe031c07380e107f22f945dc8b9b173e2f8401884550106067420f848501463a4e3de8b85905a1c6258cc97b170a01fc30a86b105c20b7c5558add1d26086c58c4beb87162f724c7c16b126b03ac03f4209830e3c2c33f86770bb619bc326864b0dae082412880ef126a263c03f8e5f009e163478c898a926b24d44c7c03d007e2fac5e0855717c124d6077866f0cee1b5c12882c9041201fc72f85db0cfe19dc2c6804f0d1e17cc33786d7067a1b8c3728f19126a263c1c583c71e373b343744f1997d62f242bb8be2978b086c5e24f0b8cee176c33785b30c9610e436a480181da01fa0c3c18717b1082633b866f0daa05b436b41878cde19dc10486d91e16061c28b850510013c4610d86e30dca0ed47884f1380be0814720870c9e2308a45e2420984121b4c5f385b31e16061c78984a30dca3c445d484b117c23c5e01f83f89e271a04372866f1002130c788c31506f9200628d8b548ea71f4c41387be8b3f017c38888110faa13e2104c6770bb619bc319864d0c961b5412880ef087205b45f58f1104e20a241418b9b178200c411d8f130b3e2004416875304123c56180834c9e2710742118be317c2013c01f807e9e231b941bf4f0f8bca176c72f807f00920b1a3aac8270ea926164c1898500fd3c2e33f85db0dca19bc2d68f0b0c9a15b4141837a9e1b038c03f4b7f8a2a2dfa5c6cdf1078d2d064218ef71dc92c760b6807e830f1b945a08a3b02ee2ec4372818503ae2c720c2c1870042061258ecbdd0dca2d043718b8d073a2c72785c67f0cee1a842d686d7062615b2784c14b02b21342264c3551e0a144a260c4c10ce61322783c3dd07aa12fa75cc6e30c5e3ae2782c7910f3e1f8a781c6e30d8618a43804ee78d763b9a745c6e11d153c0641487c89dff1f9c3dc4efd82da0944077807e9df71e7c3c84ef98efa3bde40d87fa9d231734748878c9d1f0e747474ef585960a9a779c2f507360d42778c83b0f0e3bbe37c8eed8cc60d42775ce29105d3ba61c28e8e9d4317c475047b1907a1ec274bc5491d2d3b9e098833a9dcb0ffc2bd4ee38b2a18e2770c83d0f293b7e16583ca9dbb10dc03f473f90561cfa73ece7d00bd1e163f287849db712542684ed98c1e1bda76bc80b0b993b5635986fa8e071c0c4184ed388fa18f2768c68f0e131c2441786e89d873b0c3e447d9907a1f62767c61b0df91bce37286f29d9b20c441987969d971ad437d4ec98206050a763c6a509853b1624c849b00590ba612982e285cb0ba403a82e4874b187435a83a50df13b0e41488409d831dc475fc6b11d7b185437c4ebb8a9215fa75cc3ad0e013ade12482430ad920262a685510449201e38488070b991dae2e682a5101220cc3b54dfb8b9a20bc41e88068fc3152c33a8dfb1c7e09242b647058e0a1f8275ac8330fb5388e71187da9d6700a40c14eb186ea18241484eaf85a618e2756ce9910813aae2a7855100593aa635986f69d4f20c441988149d4b37bc4094ea38c1e1be2750c2d30c793a7e2a586a30c0a15b274ec0bd04d20eac16147719d0a20ea383c7070ee13a4e12c8e929d3715f43b68e9990521fe26fecdfd0b993a5e1ff857e9d2b1fec40d87ca9d270e5416586ff1d060a92748c81b10153a3e17a83509d1b12442674e8b8d4a1baa744c4951d0f11142894e85907a20ba3b7c81b0edd3a0e3b7881b10853a06111862d044d39fe02f87831cfb2044388458387aa103215ac04d0b060ad41124329807a090c0f98214863f0c7c33a83289cf7013412282b10445029e01c8289014d39e63958e77905a1d2273ac10101fe1a2a02bc05900ae02140504e7385ee0d9a738c03b0d3e1a840924e6f8a821942736c03b02ca01fa735c58508623962734c54d0b0e179a733c1f30425399635083229cc71b9413285e69ca7098c7294001801a000425883e49cc3003400084b307c939660268e589cbf0134123807e9cbb03f408e4e5b81fa059408e4e59844e00ac2074e5789ce13843454e5582d207ba729c62d05813946027843100fd393e37283b69c9b0a2c7214e4b86260d32724c0fd062e0472723c35d0301391607281ee9c8700e40534e41905a1d4a71ec04d1c7938fe121804d03e6089a71ec227002e01fa71dc04d048a08a23d4c82b0f5138e63c488330e8138de07380a89c6b1b8430286a30dd938ce35a83a70dfd38c621d807e903f20bc3848787103e0d442e4866a9c5f16ec2df866b06a238b641188290f1538ae07d81229c5320f43c34e2785ea1ad41ab8e259c1a1be2711c703107d38162a386970bee3812710c33f0791387e17b83269c3b152c2b546f386d20dac33a85d70de5386e1d081731c3309741aa4e17908e0f2c3cec7070f39385621a86d49c2705e41ab41b7826206da708c6931c1f17ec3744e099c121c244178e030f121c0c41f86fb0dfa195c2dc86e89c070d4c32e8e029c1b20fc705c8330f1138263c3883b06a6198c37d4e0785e60d42702c2010ac5380e1aa85bf0dd13806390882b0f7537fe30e82590df2173441f8dfd906620226fdc2fd044d37e61ea842b0d3a1a7c1fa4df782f20d526fac2cb0c3a0e546f9c3c70df237c63ca8def907a20ea6f6c6a50de537ae039807905d9) (q (ReplayFast.packedGroup 6 0x1fdc3fc87fb106620a440d87890eda1df448a890b12421d3c46a84d78596135a490c8f100d600e401e806f05920b8c152825704c20a5c1b88938922b0bc419f833491d3177c32847d38ede1e323e4c1e311211eee716866a8f73186435c821b1d360aa2387c3950e1e1af44cb47b5907a1da23a7c039007a0a4c12b826512723ba449241fb83f600f45df81fb007e08244c08bdf0aae2fa2390cb4300bd1c3e1c18395132e178e311870083f724940fd803f0412178c4c04683807a00fc6ad8d7d0aae35ea33bc6210b19178e350890b00da00f401f806f067e0d346d78d6b0aae36b20fdc1fb132e1af431186d50a7a192a2edce290f2907ee0fd89630aff1894243864a8a03151c01e803f1ac215f42ab8d8889af096415244838d8213fc36a41fb8c3600fc10489810a8e07ec3108627131223c435883950dfe210c420881b10521fec3e484d70daa13fc24185da89af1404492821b0afd07ee30d864b08f6255c22084d708c61ed43dc88290fce1f2442285db0daa1abc0fd86fe8bb713c427f850512f225c43598e8c89af0fec28086d50b1613fc26b45018d7e1b0426bc98909070ffc4bc42098a9608221bdc7f910521ed2104c69d0b5a15aa0fdc3911249035e06b803b007e1a04337837b041207ec28a8970841300ec01f86810cde14840fd820887f3206c3f7437b807600fc4ab81fb0a2e082628d894083f7141426241dd904e1c3c02f41878f8607a43c9874e81af135c33786771e1608242da85db01ae19440c383f903ba24ac2d385930d0618cc5dc84830da6140403f816703f6176c328837b05b6178a0fdc68f0be6151c19281fb0abe1ba43f688291069178e5ea86e30dca0ed41df8bdc8a030b84372837f17b1120e5f2866f0cee24ac5dc80d90db22f9c212815709061efc3dd882710561f4c39084f909ee128c2658501081e00a41ea8be109622ea40b2811e8a03132c37185e30bb62f8c02384cd175a057c03f80e701c22e6c5cf8479010614ec0d080b489af19bc33b8f0b041216d42ed80d70ca2061c0ee892b0b4e18cc22e8be51772036426b86d917ce10940ab8501082223a45f180e1008e01fc736815f17522eb448a89208a032f945f3842508ba1a0433b84cb09ee1f4c41387bf090a140447484ef01c225760af807e8a0310342c1802517c2114c71b8b9a89af2574280807f01c2135c474495d88ba104447480e111bd24d64bd84f69257263c38886d8924303cc26684f7026a246e3e7873590561cd248ac6e3034214ea46fc50d00fd1c460b4893483bb176c2d385930a8e178c024804f08f20774369871111d2237a410c833104219aa474cbe517c611845cf48df8d02012c027867709de25745f384cd17c51c460258bac83bb178c02485db009e11e402586e30cee19bc36c81dd175a1c441978bd48e2301345e441dd89e224ac49089150c2a13fc48d849507fe24ea06bc187041216d4785864911be122c06b88e90cee19bc36c86811cda130a06bc6770cde237c36c86490b4e16d42a98bcf17ce23a403f8e6d028a0d2c0b4815f17522ee45d6803301ae010c5e281dd044e0ca40158bc107ea08dc5f084210962017c38888110faa2e424b2c1e912ca1ce25e2c6e30dca0ed41e08bdc91d32f9c5e786810cee17942ed804b009201340278bad173e2f241608be309de0a7c26688e8977b2e4408987d10e5720b43954b91884213e25a1cb850e19237e32486d311be03b45ea8b43179d237e36986490b6a2f545e788df00fe05ac5a1c3c31771237e2ed80490bca0134160804b17aa2f3c5d68b9f17920cbc14f88de91e703cc09a43f98cee176c33783f90ca223cc5a0c53d0db12cce3718e4e9557058409d47199cee1c624ccc48b00fd23ce47986e30dca2aac5a483851641249e19b88410ef720a43bd48f384120fe42d385b51e16249c4cc88f306960dee372837b17b126662ed83f909161942493c2090bb60fe432885a70b6a3c2c2f2892711e603a414a8e4b052523ce37185e50bb601fc72f804913320b044794b198d2e2be64148af7904619aa493c5e50dca01941a5892703ba089c0f9837d05212bd641387d2958b010404381e901662ace3a38aad90561c824bdc7d312cb209c3a541dd8dc617942ed86e505820afc0ee83b6924f1b8c372897a87f308242d385b50b26061c78586e30cee1b94337864907f21b64559892700e60d2c0af8aab12ca0b6c4bdc3b517b925963728aab0aa60b8c10b896512f52aae1c5839115fd25965ee82b712c925ee372837b155a2c6457b49658a8e1a0433b85e30bb61b944c58aab12ca25ea4c5c6b10c2a262c2774aab8d62185423c898b87f61bfc756857a92f71b941bd8af516322aaa4b2c6b10c2a1bfc421883f103620cc3fd87891dca2ccc5538b1304ba3a3a493c5b50b4e19dc33786d9156619242c985470d02178c2ed892705be3c3c03f8e5107060adc025898b09de11e430a86b112ca25ea493c5b50b4e19dc33786d915661b9471d88f3124e2d0c5628aff072a3c42493c6e30dca0ed45f548f38dc61b941da898b11e6249c1ca8bc495cb3bdc3c64ab395661b8c3728b4915ca0e1c5c889991e222c82559c6e313321b942a982df05b601fc559834b06f6085c57c8b1984022ef249dc6b7099e3a542bd43f98dc60fe42828b830dc614545b843f9841219242d385b50b26) (ReplayFast.packedGroup 6 0xf224bcc06d060201bc1a6806100de005c111869312f22ef647588dd11da17cc5d6c391066125e6349803b00720e543ff833f1a9a332c6178d7f03322eb23ffc91d123e17cc198443f80c201bc00b82230cee00fc104806b0026006406b843f0efe1af431185e3039a39bc29782e3088e398c1d9477f80da0c04037834d00c2005c111892911ea260c341c98d071a0bc419f85470c321ae410d8683066a164c3bf857d0f3e1ffa21fc06100de005c111867700da0c041a680d712f22ee449483b511ea26341c6843e97731af42f18bb58a660eca5d6c21b11092eae1308ee897530984703497980c201bc00b82230cee01b4180834d007e082403580150026035c5d282e312f21af431185e30c9a0ebc2c980bf030612945d3c8eb11ba202c458497992f2260a5d2c06100de005c111806d00d600e400a8013007a099414b8ba70d7a178c1d7835d027602fc25288dd10ae227419f8ba8894b0054036806102762e9419f84a5110a22b45d4c1e319ce31ac0d78d12974b217c4508b9983c600ec01c8b98894b00ec19f821b1a8e2e9469084a518ed2e9e030806f002e088c49488f5112e263419f821b174d19de2d386bf0ced2e9e01d80391986351c0cc8c22974b3484661818d1a8d2e6665c8c1b032634724bac52b0a5e25d44af81791d112d0631284870ca1262e2d386210c9925e6035806f05c600f447a88d9059608046b249638dd23a1477849219ba6155c6e547b790361eda457c39507162382411c823182a064c68a4823831a066460347f98a3621aa3e4c7090f0d1c3e41c879d078d12960d2884c86633b04374427389622ef20fdc2730cf2176434286870ce207ec2d389890b2600fc10489810a8e01b4035803b007a01bc03880d70e1e1db446a89251c7a1ae4198880b12160c9436984c512e2129449c88af11221fe43e444a58d2a17dc2a3878905ea1e1c3c5883d10521fa4411855d0cd612ac2528ba6915f249433c868500da005403087991d720eac4cb8891115e04ec0f18bab131604c44bc480b8402258a3a7c2010e9d1f2601d8039174a2e640cc8bb484e700fc10489810e1e1db4313827303f6169c036806b007a01bc03880d71016248448586a10f92249471e87f912720e141bf8d6c924323542c989631249202e387876d11aa189c13981fb0b4e262401f8209130201b4035803b007a01bc03880d70402242c35089251c7a1f243fc8939070a1e243c8879f108e2484192867d1015248646a892512721e243c3883d0f2a0e140f08039067a0f1413a837f18611fe6035803b007a09a417b82c7064a0dbc0df8e548f931c3c3b68273007600f43cc87f90e1e1db446a86a1124a09cc3cc89390f121e2c41488230f0e20f43f482f503f6169c4c486b9007e08244c085f70b2600ec06b86d30d921f2426089708f3301b403583ab03dd10fe10d833f1af10abe77c891484e700fc10489810e1e1db446a862703f6164c01e80d704e62494490896312160abc21f8939070a35ca21fc03b007200f417b83250d9222441988cbd1a82066460e42af807e08244c081fb0b261c3c3b688d504e624944b1890b124201ac037806d0b4e01c471e85f70c4e151c01d803d01ae0abc328843f12721e243c3883d0fd2157c34a89710f321fe61bf831e8f331b4c3cc42af807e08244c081fb0b261c3c3b688d504e624944b1890b124217dc31385a71312151c06b87f9115e2d041574b438d7a0eda5a0c03b007200f417b832706ba22440f18c0f195a064c68649638bee151c34b82f1067e157c18287ef8fde206c3ba49218bee151c34686a10abe242c3f782f1067e206c3ba8304857f0e041b342738e1e1db446a862703f6169c4c4803f04122604036806b007600f4037807101ae080448586a11c7a09cc32882bf064a19f45a0480b8e023afc4cb42bf91aa080448586a1124a1ae42c986d30d920cc440582bf0e0209a44cb89390c2a2d0a405c6b911aa080448585f7007610fc49c82f50f121e1c3c5883d10521fa441187c90f3225c23e4c5470d2a1574335848f09561294345830b19991e6601d803d007e1314344837f064d10fe035801300c209a41d582c10bce11ac060427383f6169c4c4803f04122604387876d11aa080448586a1124a1ae42fb86270a8e00ec01e80d704e60c9433e82f7066224e43c487910f3e211c15787011d7a265a157c76d11aa249449c87890f1a206c405825d0c4e0abc3fc85e7076e10fc2e686170ab714bc4b1427380d601bc03680710402242c3508e3d124a17dc4c485930a8e00ec00a8061003200fc19e86d30d920cc413986950ab625c4262849712f2103c09f87990ff222bc09887c919d51e666e48dc7099a340a198c38307221c044cb4273924a080448585f70a8e24846a882c9124a01b400a8061055e1fe42f388af027610fc139893904ba3bcc2ed83c484e71ae401c82f71d721a2c4cb848f0c2a0f143cd8799103620a43fd880b104615f42e6866b04e60cc45fd49218d7217dc2a387c9115e1fe438089970c2a248449c8b439c4a1e22490c2f704d20dbc0ea82c68ff30abc1d583b10bce24e44cb843f04ba1e2430a8e908f130974774476d807200f416d826305251d3e34b85470bee0b2c12c855f04f61fb441487648e1f07ec2d3898911e218642c9803f041226042a380d70e1e249435c821b0afa))) (q (ReplayFast.packedGroup 6 0x1b941b343698dca0da21b5c6e506d50db6372836c8adf152c2b745738a9615ca378c6e10de11bb637086ec8dd71b843754469809211a2104c5ff04111db6301876c812b00fc6fc4093817e024c04a85e691530cbc67b4885910a0b3c1698a82910b2b841658aae8bc3103c2a783dd0d15127e5fd8c9b0326336224ec5e104de09b4345849d093e00b2139c153006e09ca41dcd4f1b520f0c6ca446b867e202c1008d690aee356a234c0e308d620ea1edc46907b6103241ec6710cf21b5241dc095018120c634e85ad0da9208e2fb820104f5142634f85090db12026646829f1b0d15ae34e8e150ad51b7e360869f09fa1b6236ec6dd0cda1b7a3ffc50b11bd1c263848a210a322d6a3fcc67d0cea1fd636a86d702da0d323e4c1c30a891e4662e8bed032631223c3cc6f19d606bc68c4769803600740c147098a3a145451846778d3e141c36a457d8a92186435c821b0af910fe01d803f09490f1634785f30dd10afe2a68676855b1af42f141fb878a1db4313803f0412035c15f843f03f624c4466825d0716247435a8e8f0f221e7c4238ebf0df225f430d854d0b4e1afc2c6898b12be192c2c582ad08d239a20fdc1fb087e0f143b682bf007e08242f9868f0ed21c241c8838b121d1c262f9868f0dd220bc41e8787007a00fc1988d730e12169c49047698eda1ba4417883d0f0e00fc104838306621c242a686bf0ed11c263fa88cf0f1224ca21fc1fb078a1db415f803f0412035c38486bd0bc60ec421f8931123a233445587890f221e7c3f18974887f07ec3478547078a1db415f80d70e121af42f183b1070610fc3e4806d00d600ec01c80150026062c1bf81ef0ff2208c0f18cb28f93228c44d82f50f1214ac3c588a910521aec24a8af6887f243c45b88a104ba14ac2978919087e244a384c03f041224f44c188d9125217cc34787c90f1110fe2228179092a132215fc3c503f600fc104803b007a1fec3ff82bf0d420bdc192833d0e1210fc01d8039123a22041c8879999a2067c61c443f8eda10fc1c8851f10bd10fe34785f30dd220c44198797007200f401f8d7318720cc41e3892104ea10fa384c03d05ee1a8401d8325067a2b9401f820907060eac3cc835d0e1222ac5cc88808e1317cc34786e9066220c4419879707920f1c164898b115a078c44242bf83f60f1438487fb0ffe00fc10489030be61a3c15f86bf120e2eb447b42bf83f6035c1e287090ff61ffc134803f0412240c34785f30dd220bc41e883b0eda202415f806d00de19d447b834d07221b5c75f85a7120d20261c18ebf120e15343b447ff8a3e225a3fdc6bd1d711dfe1cb83308eeb1dd43b3c81b0ecd1c261e2806d060201bc1a6876d07021c223b4c6270b4e1634158898a8e1300ec01e85019ae2333c1818da8894b1414260443f8b4e233a1e2c03f0412035c21f83c50cf2153425285e30ed222bc5ed44a5976a0ed21e2c43f0cf215340fd803f041200ec01c80d7094a14041e285e3075e1dfc38488db113a2b941ae885703c62e845ca8193175d1c262a68501078a0ebc384477f80da01ac0f7470980c201bc404854d00d62f143848bc70436241c456837105c6233c44282cb03c62eca384c54d17862b9410d8906878b2ef40f083c4894b10fc2a681fb007e082406b89790cf219c4036830100de0d3436b85930db2153401f82090a7e2e945d386710cf201b4180806f069a1b6401f82090a9a1dfc2f183af0a7e1c241ae80611012004c0358061017e01b4180806f069a1292384c03b007a2e8c5dd830317a110fe0fd803f0412035c21f87090ffe1bd4030801700de22bc11183b50cee361c3fd861d0fea1ad410d86f912fa20ec2f98ed08fff1c2401f820900c2005c03782230cee14062808391072a2372280c06100de005c11185010ff723ac47685f30d1e0cc2280c03b007a1404483891f0d420bdc57286b5064a0dc419e8df5119d140630e803b007a1ac475f883b108620f440d87950ff6140435082f7064a0cf43ff81e10791140648188f704361402572c03b007a26363508e1e8fff3afc421881b0ff61ac430e803b00721fd410d8cc5184a14046a4819911011fd648e868f0ffd1c26384806100de005c1118677007e08245dc876980c201bc00b8223007a00fc49488f5130626341da893d071a151c30c86b9043636146ae82610aae3ba4572857c8e1301840378017044619dc035801300321c240f083c50c4639bc29782e3088e398a1e2c03b007a24a447a890d131a0e3435082f70c32086c193832506e20cf446c825905960a941e28ee10ed11c26030806f002e088c33b8bbd0d7a178c01d803d075e1c2446d889d0d420bdc193835d1732215a384c061075e188c0378017044619dc01f820900d600ec01e8bc517921a8417b832706e20b8c32685930fea086c38488811156078c6a447f5915a233c44282cb03c6352a384c68f0be6151c30c86b9043615f438487f49793241c10d8d49075e227c0f1885a978b01ac01d8039007a01bc47b88a10d420bdc193837106ba0b8c45b885f0596078c5e0cd111962064c6094bbd80c201bc00b822300d600ec01c803d125223d4486898d0d420bdc10d832706e20b8c46c88970596308466081991a8910fe0fd803f0412018400b806f044619dc21f897992f207843498bbd0d260e5430e87ff0d6a0cfc37c8bbf9be2) (q (ReplayFast.packedGroup 6 0x1e4c3994597806a165c2ca8f129de710740ee4ef180fa0baa777ce211d9a3b962f68ee18d261ba276ec6091aad3b6e11c80350086052c73e45658aca0fca084c1090d153b5e07981129da312ec08f4ec989ba04fa762c69d0ad93b0e363868a9d8303f408f4dc99b92044a75ec0f50326044a75bc46d09d2102a758c08b01511d6604b81828e631d643984e9d87aa206c2d183f49d372e143914e95822238ac09a4e9187aa0fc2746c08901ba0302742cdef1c523bba740c7970f2a382c6f78eee9cef197c402878d10863bba32fc65f0cce39ce37c8e6f9c1a0d42735c24d04250c16178833f060939a601f8edc9ccf15a478b4e63810e02d272ec4af0225396e2fd86910dd1393e13082a6903710ac40d420383e2080a607c36d181e0da2724c2651c9235ea725c1671155392633a836c9c7b03940564e3782ba0502062c0df018938b60888e2b8e561cda713c08b030537e6048818298db06bc6364df18d4e0dcc17b86ed0bae0db26f6c10f060d36161c78d849ba708ec73e4dcb875a09a475c867d06dd372638e872e9b8f0bcc1a94daf80e60baa1eec3dd094113d673e84f49b5b1a2c0858d89894200940c14d8582621aec6b644f58faa13d26bec69b0da935ee30483750dd935e6081813c9adb0cfc17883369ad70e4c12c8ce69ad318243764d618d5a1a2a204c62b0d8a10242c5455f84021a5c2af4d5d874e3b2a6adc5cb06ad356630e86fc9aaf1a9c3764d498d361b626a3c2630529351613182c29a8308041824d218d7a1c1e28286d4893b0bdc24e89128b9b1c1c2e64aaf8d3a2aba3dcc0b10f7134660ad813a9a27083c2b64d0d84360a92681c2f706d133ae2c9858c99cf02c430f82a6999b04c435d8eda998b0bd41a94cc382c20502660c7770cd532f61238228995b172c2894c77892e130a637c2f7064531ae1ae81849863057409d4c25841e308e303857298430d741db4c1d84ca0d9a609c2f70d15303e13483ba97f709944894bed84da2fae1378ec4955f1afc5574be9872e3b3a5f3c69915f12f9676184d097c3164c1fd858a955f168c2c7c58b0b1e173c3168aaf17c2088a3b8c7710dd12f8e316858a97c307cc2b64bdf87aa102a5eec6e91dd60d4a5edc6c30b521b5431486c3085e10f42c54bd5961a14744ff4bd1892e12fa135c1a31a0902de13580b705852f261f984be978f09241114bc582ca0d325e1ce75061e04725dec3e50f26017a5ddc6050d461baa5dccd591aae1334676456b8b5e15aa5dac1031767057c09d4baf84aa16da5d6cdeb0ffb09441a647cd888a12543fb87fd1d6a3bfc3e6851308ce06bc269426785860b141338226974f059408e4ba584d20d9a413ce75023917d62fa8826974704dc39a870a974302440604b998a0a1b7249dc4f10db923ce3028e8a9067038c062482d98e206ac62d482b8d361b5a414c2530b6d15762c9855c904f0f8c2ae482584c20d5a40dc3d5081d024e02480929033152449d456b8a9615aa3dcc5490f71204635b8ee4901f0e74713480d808623ca388c2510e211f8602687e09007057c1a6412580720492000c42100011fae0b28e488abb151c2ae4111806604422bdc5490af5081601a8204840f00d41034203806a080a1f3c03707cd0f9601b83e487d300dc1f440a580620292050c0310141028e01880a2826f010c09b4135808604d209cc043027104ce0218132822b00cc08a40b3808202ca05ac0410169087e022821e843b011410e41178066045a1f5c03707d5044e01981128807011c2014405808e1012200c04708011d8e41987628fcf20cc3f547a590221e923afc8110ebd1d5e40887568e3b204438e47c19022200a393c8110e4d1eae40887c08f4720443d5479f904e1e8a3aec8270eb91ce641387388e5b209c39647778f3e1dda3a2c79f0e891f363f387cc8f5f1f9c3d747438fce1d0a402c81b1dad1fb640d88188ee720a43b947c590521f123d3c8290fd91e4e3c987a68faf1e4c3eb47c38f261f0a3d6c7930f591f963f288048eb31f943ac47a1905a1e823adc82b0eb519ae412866a8b9b203c2e64715901a173202fc71500bd1c4e389805e8e1b1c3402f470b8e16017a331c3a102f20d4c33483550b96198c2e286ff0fb720fc41987db0a25157e2a3855e8ac3151c2b045638a8e158a1edc04f07b52aae0258aaa855b1b8c15645e38dc6178a06bc6e101ad0ad612282b4972b013474040a781ce029a57bc6e11bd92abe2a58eb68b07013c2c14a8384ca3ac24bcc6311d3925d60258ec89243186c75449138dca39ca47bc2431ccd237e01d8e5a915f0924735470180763972111c04d044508960268224844f0134113422b809a08aa207c04f081d104e0278412881b013c206440b809e102a208c04f08211bbe3718700845301341144213807a084a1b7c6e506dd154637086ee815700e405540a9807202a20fcc55103f1048e01d8122823f00ec08f411d80760472061c049018516462a68590915b00ec715413d809604f209fc04b027d050e02581428283012c0a040c58092031205fc049017d030602480c0815b00e405641218076048209dc04b027522ae01d81248adb152c2b645718a9615c22c7c54d0b1d16362a6858c8b1715342c54211807a084210bc03d042d085601e821487e700fc1f943f1807e0fc21fbc03f07ed0fd601f83f486cf) (ReplayFast.packedGroup 6 0x118405a4fb3835e0a7c0594fb1835e398a7bfc0331efd3ebe0198153084a3dfa768c0fd1da13eb6041845301490b8630182e09f571a942a84fa982c235e27d3c03901ca01fa5d4c38717513e961c5825d1d0937ce35a8391067e37ca76ec3771db90f661ec83f69f4717fc2bf47098e123e8628f85170a36285a792c4b31e493e7e0e98d789f3b133409a4f9b81ea0c0c088427f84ea029213cc2790b7e09fa7ccc19b095e25ee0f4897b09e5159e2b383289f2f00ac10a4f95806a053402184291ba53e4e0a480f7034625940994f9181ea06540a984af12d725ac0894f8f88ee102a7c6c22f03e2081a7c5c255049a15b2262c49709fa1a7c2624e7983d239e40894f89885611dc5ef4e3181de38c27c3c037084239f27c2c08701653e0e35386a304290a46148829701ce02a27c0c14701e604ca7bfce7d0e5e044a7bec03d00720a5a7bdc08501413de60ad80fb023d3dde0e582c69eeb1cac08b4f6f8036018c0544f6d8ce21baa7b2c16311553cbe09a891b923613ca764c0fd024539660648e7c80a3056c0284d138e3207a25e9c02101512f3606183b503bd2ede054802102392e7e2398e8c85c30b8432842af8d720e342be821b055d217642d885d00fd216642b885900fd2e7621983f292770594455479380be1e4c1f54905907e382c1a94901976e2f4c1e18bcc915b09541a6458980f601e42db40558d56344a002c04318b62e7c5ce8047008a324463c80550b0a162400286d50dae137479744ed8606047462541f78c0e387202ac04518f2011c6488b9f173a0154113802703ee00142728e59027d001634f800487bb05847644055808e324403e807900aa325426e840f005204fa02ac04518f2091c124893a80a303ec08e400587ba011c6488005012a323a002c8ad1896011c64884ed09ba325426583dd008a31e42588005120224142a9832918ea155c1818c970d9e3202002c4b1099600140288055060204544b5c7330fae13ca456c3dd0d4222b2482c00700a2015427983e90b0f1e943ea44ed87ba011463c8047192222bc64b84ed192a241403d807d027e009c07d8587044d24162768c95008e32440228c79115e325c4828f6f027d24161ee8047192200a401380fb081e161e62580471922011463c85870cda1a8404a869d1eca323c63a84b10aae25aa276c0471922011463c88af192e0f740b0813f01f61a8404a86d10d3a312c6478c81065231d4181855712090f760228c79008e32445cf8b9d07ba058426e842f027e00a406e8589081d0f761ee8c71008a31e40238c911ed2011463c804719222e7c5ce84ed0052009c082822709ca01f420744ed82ba011463c804719222e7c5ce813f027613940e381f7191a089c122824718fe0ef464043dd808a31e40238c91173e2e747ba84e51eda162406e83dd0d15139627284ed0d153dd60228c791eea011c64881f71ed2089a7bac245048e3dce63f83c319013dc63a4872b02213db60228c79008e3db46484e5980f601e472c4f6d915e3db47b7c15f0db93db609f88af004e1b7412382269ed703ec0ad813e9ed316142c486d49ecf07cc1084f65842a0ca4127858c978f16445e3858a9ec715cc1278e1c9ec312542894f5d8d6a1be27a6c0270429262e15f898b1eba09147a64f5f8d3635ea7aec6210b4e192a362c54d0d8a35827adc6011eb30dcc6ab4d61892e358232ac5130e0a211449046538caa173c32948118a9220427abc15d027927663f68cc093a3383c7538cc08abb15744ec851b13a13d560138222843f08ec10f4f5382be05027a8c7710ded3d3e2ca860d1981157634d855c9e9b03bc1714f458df217141a84eaf85a609ea70ac6c50b1533062f88eae889f113c13e49db900e1d824eac3910dfd274e3078e3293970c141788cc093633c5c21b8e148abb15744e9851513a1158e21b8f168abb141474585e90c1218144d889d50aba272c1008563139f12fc260867b09362e9c36c456393aa276c1ef8f4b0ac6130c3f9810d0eee0c2417889cc8abb27542a889db06e63d1c4e689cf07be3d2c3c484c30f1a0c541fc855d0db9276e34686571e8a275434786950d2e27644e989cb0dc214147458551139a1744304860106e626c44eb89cf0f120e1477d88471e8e3d2c26183110d161af475189da9e9719ec24c86d51e9310dc1f94f47897e130433d83150db13d164e8851b13b2181434686ea9e87183c1c58e769e830ffc49088430f6e118a79fc1790262338a79ec65d0cae196c346877b1e020cdc268833d09e21b622edc5db078d3cee16983c697d71a247938beb06d93ce61d381b69e6f078c1cb8e170df13cd617b8e1f0642059408f47e78fce2052799cdef0df13cc675286f69a27181c6894ab7873a2ada24ec6e509393b0e2da81fb00fd1b363668ec29e5f057c36886cb1e5b04fc06ec107020a1a2a044c08901ba02a2795c4b11e5303cc08a418781b2061c2404f2785fa09b41b64f25882e0f4c0898ef907c93c8e0b1811e8c8b181c2b646438c8a190c2f34f21970a1e8405283eb04e2154c10b4f1f862e04823a8c6ab0ae5165e1ca8387071a2c0210fc045006a07c42cb821f0eb61d44385859904093c761f287930e3d3c6621d843900fa01ec1a686a10da936be03c8dae9e2704cc007821c9e230bac12882530db93c3e21884109e1719b433d84c29df3)))) (q (q (ReplayFast.packedGroup 6 0x1724333835086d70dbc1b582f70701427e1c6855ca13b155c1f3509b884e3f7a84cc1e3036d425e087890ca12b09a41d5836aa1270bdc822509182aa3f7a154c04500820aa2847c6750cfa1b6a775ceeb1c1d39fe73f83468b2301340278590a11b4234475475f843a1d7c39d5029871e40a2749ce9309013cee7078ecd1e754236303856e95672acc0f44d13810a03440c78d12a11703d40884e2d9c5a04ca7b8c0f5029e3dc2843c177210d3a1e0bc8e86a11339d40915087a1062c82842c177070e09841aa5083870a3312840c965079141fe2e58354a0ef184483b507d8042047a83dc1c103dd41e63b3827ca0ef11f431b4ceb8ede1fb41528639043233aa2edc261059e176c1a850758c521b0c2c643578fba1f8c57c8efb0b920d5a839c17909911f361ff87cd102141c616983ca894312840c5506f807a00e4147444b889618f22b6c75120de15b2836c02520d941be21b83f0a0db00a40c5506b8212062a834c1e30795419e04f85fd04f941961c981e31a2e32d40c98c16a0c729ec1678a50a0c30594760505f84ca0bdc1b8836c97f70dc45fd4e8789263a1a769c6111da541766d79054852f023405442918522022c14b505b81ce02b282cc6130c7140ee2d18f4f8d7e1632105c20b00593ace0128eb295c70eac81d405f80be1f0c2404ab180ee01ec0f74a8595c62a1455847e78bd616547a787e70abd415e6f5905581d607ba571c2d305962b8a829c0ef05d92a161678a84a0a30bf480c836ea09f17c413e44a1804a1282826c4931041412e07082ec9ec715cc7b18210a0933bdc75d4ed5872e3b52823c3911eb9411613483ab06dd410e1cb86fc9cd7022c055432385ee410c07e8e1f1cd60c8a821c2f71e6a084c03c824d023e0c8a820c335054a40fe3b7877c9673057c09e4b1796720e2c1c28b1696732ce41c88afca07b164c31c503b84d2244a7f6c0fb02793ba635a8def1c521be42e28ee899cf184c7f645cd888a17346735039a0323c9a81bc60f05a637ca81ac2cb04b2208a819c261078a3bac77450318d7a1bba817c6e9105e38a41c586b51dd217143b8502d82f21bf437d85c50b86198426444318862102a771c2cf1dc506e630e80b103721bfa80cc023004e060a70bc61d059e385c37e49db859a09644ed827c8ee31dc437c499989122662761c5b31d853f2e2f6902c9cf3053c73c4f9982ae3e627a5c14b1f950c6e0b2831a896f12dc7a54f478d423d1a2f0c04f0bc1404635a902e9d4f17b47534fed8bda40424b2c0f712c93f0e0678fec9f6703447e14f41810e3eca68cc0fb1a31197e30d8f408b83170432f4f5d8c1e3d72804c4292031200602588009f3705447cd4fb5819e3ed213fc0d304fd3e760a68f9c9f5b033c7d64f2b829a3caa74ec4371d39085612782148acb10ec2b2446f886211ba7edc37320113b460b38ed09f6f10dc7db422f84923f6a101c22f04053c7e0b28f1e9023185c4084eb7885a3ada724c3751c9120360a3880c824b058c09247eb80761faa612c1631d810016020800497bf1aac61245d388562f7a1edc42d07b5035e2e980d68b0710ac2c148f7807a23da817c39d1c4a3a3a815c2cf20554056167870f1dc90bee17d9014a05b1dc47ae496b82a625aa815c3870bb62ea26a3c2db1a8d40a60f183c8a04f16b432545bf8b7216fc7394b1d84a22c72812c3f3004a390a811c0e9015912f625c84bd0d15408603e807b0446009c09f501f808605340ee501d81c611cc5d0c1d51741399e21b8e66842b15a410a4e5d81ea054c0ca8e5ca03705640ee501982b213e280bc0370f3e077400383e49ff3039c7fc4e019c021202718c0e91d6116060d28f848133094c71840978132025c2f344478132111a237c58108de103280ac2f9005920060ae88008b0f107c25684510b0e0f92609c6e51825404e31783b10ddd3a9e1698e0f1d4e18f2808c2cf0c71403e339867b0db140360b181ee8d5b130425f86ad0e010b163008e8a857b0b142ef82bc854f184c153500b8d361542804c9130d4e175c3765007907e382c66250059e721d144238e329d573aac04a83d50d160bf40164ffd8a9e152c1fa41b99ffa06e2801c6b51401400606f8ba09fff357479c8ffd8e8621127fdc0e51ff3022c721481987fe165440c4ed7828e3b5a7fbc4e902793f2e1a38fcb0265042608581089feb11540cf8ff3810603240514ff180f201d40f74fef806e107c73e4d139a26028a7dac0871f693fb60d98fb4973f07645cf4feb885a11c42054fe988ee072c7464fe79cfa1f5427b4fe58d7e162a7f1c16906993f860d081ee9fbf39f43a681e8853311cc07180c0851f0a3c2eb82989fbb1b2434545878b0e13ca7edc585044d3dc67b881e89fb3064c7e74fd781ca02a22b3c6a10acd3f561ea842b07e13f4e06a845301453f4622a80a29f9f021405149658292068c4b281349f9b095403f4fcb8f0a1cf27e4c1bd1af13f1e04180c9016919362d685ff0c993f16217840a9f872e143d08457033a0f9400680a29de7011c7794fbb9f76047a18cce75023d0c3618c830d0d153ea60e98fa89f83115c0514fbf80e601d4185834c87af0f5c1f94fbd823a3eee7388e749f731b0435f840e86370484187831b0d15023e18a88de811b023404785e69f53136c7d44fb78ad20fca7b3c2a30165090e1218f669f6b) (q (ReplayFast.packedGroup 6 0x152c2a78f48a0fb41f4721515180423c8a8a7c083014141ee0b4907aa29b05a482a514b81b207a210ec233065e087255ac39115693b0e1c7838514c520a62ec85d10ca203b4761454d8cf2152c2a6867110521b5a8a4c0df2019451e0bc8177135d3db62e88f6ca28b14b468c514380f601f41a6514182ca43a289fc25120a544f60eb836ca277092411242e380de01ac17151398e1e0f1289bc07700ea16da7fec4351ff944d606f81eea26715dc52148298db210f44145097a12e225a898c4ff1af942868508d1d032e306a850c191033a3032786cf0d197206745fc4f0d8336428221cc4391e1942860cf8c1a9a870e541678d9886d342841b44cbf807600e401e8cbf183e06646a1512f8402043c65f512d8c0e168c762512b85960b4c477512989fa1b52874c315069941262d985b500fd40fe220865e8b2318a436185909deb169c7f244dd8bf641221eec42f07ba1374014840a9d9b096477a47718d6a0e4448a43a98bf60e543b882cb04b23b34421876704fb067413e41b9875206e2046c0a9015a180c04643c1878236d274bc21b1d2e43a43fb42ab9dce40fc155512782be3e7a892caf509f10e6630c839892c718744b150d18d664342891c2cb1b31431e32b86f88dff1acc37f4e978d6e3a5a83fc6b9218d2f9e2498be6a05f0e2c359849502ee144c868907e9bf7151c2f98dfb07893d76347902e9cdf0e2c4b1c9631eba19747374f5d8df2195c4b1439d873a3d72776c5ed0dd12eae38288450fc63bec1c58eec87330e645d5821b0fa60a9217ec24f042509b617e826d06dd3cce04f8c029d9b187476f8ecd0f2a195c79950159a0206a4645476b84b20b2c3b54e978c2e3a5a712c38d202920963348661073e389441251218d4200f401d8324a23f12540bc8512837706ec289511d8cd2144a766ce0f1d9a3b7a0ddc7e30e8a06ea6a3c6031a8d446e6ce85571ac941ae07082b320d540060df90009d97036c06a827c93b327644214eb187223b2a6acc3951ab10a560c28eb104ca0a52824c2591bf93bb637e86fb0b8a3bb2709c6bb1c253a3e82484d28f770bd43dd8e8ea233183c37e47cd8d6e1f3288bcef1222b03bc2464f458d6a3d1275dc047008a3aea889c61b0ded203e12e880ea22320dc3f68ce6a21f141434f86d8a21b01ec03c85b70db915ae34e86230d7a15aa885c42f081d3b4e1678ed29dfb1b0436d456b8bfe16b432688310ad6192c77e86d6a21303ac17651078c1e0b4c79b4fcd899a34ea595c43b1f992836595851d141944163048e8a9c2f0e5470b510385e21a644105101859e0f2a4eac6b513a92ebe21d8bae88cf1edc2334f13872e284a3aec7390eba3c4a87fc083016543f61448ff8a1f7050409d86c101b943e634d86ea8963368c66484b11b3943de0b18700a1eb0f046d550af8e5e0452735c269215d09be0558e6b04de0db2879c02100e60472878c4c109320fca877c0f31efd3bae77587888cc73a7c121858c87430e84331505184da41427e1c0871f853d060668f408c9f17fc32750ed8d66433275dc6b11d7517d634a85f48abf17dc2af4d218d3e3482755c04f1d5543ae3048af6a18f0bd48638baaa1d3382c5d5458b8d86162a873c519146d438603d90e085630ac483550e58c0a15b2871c4ad19a54386039848c9d2b03cc74a50df9c16437613083509da717bc76946f18c021bc286dc3d507e5356e7058eb51ab507de35481f69eef07347bb50d98c4a11e286bc60f0c6d193e310864e9e5f0534797433b808a010c19d4d5b9ab6144a86ac61d04c22012353c6a70aa1434e12e85f1100940b621a84c69c1b164c2bf40bd8c6202f2331c6631c1a40b2868cefb108e1e3c38284950dfe170c28950cf82ee331205ec0bd05812d063008b40a19b186c37f46ab8c3a1aaa7a2c2f5073a3d12253c4a9094e334a143c26305810a0614082870bcd1aae30d8ad6841717fc355820a9c2b18b470a4121803a0482865c10502853f2e3078fca9bf307546fc412180ca048279ac2511cd90c9e17b832701fa3cd20efc04b0092077a2c7ce1d1faa163a864c25d2021431e10d878b0ef60cd25f0c4410c6e2f842315049a0921f2a133c2bd0492099a862c15f027d384e1cd82f5092605e41ab85130b8f172c2e387bb1c250d5e1cd82f502f20d5a861ce231d5112763538373093943063078ea89faf022c7eb4e73873e18741308e72a17f05cc1d089050df142f630f8441100d42ee30182949d77185475d418b8116062a85cc0df018138261c58e08a047408c82d8650a16f3e943b050b58c021baa7f6c5fd1fd9082e2b6820a9a1b09641658d0ca16737bc3b04fed8c36110473b415b82b63fb2858c3950ee135ae1658d6a8ed7152430c821b0ed53d162df902e8ee3187437c466b8c1e17b43b845c98b8219ac57c8efb10823d122e0c5c90b8142be05d809aa15b370c6dc84b1199d42ae04180c9014941ae12282e2812f025c8354ef180ee3bc2850d0a106dd207e1b085e68c9f168432744918922207a854c44502f20e2426450a788663c5a716c0f3028e38b22c5c6290b1541661679058a14b0b3c309863c8adb00fc01e85728417082c2b64f71831a3dc283cc5fb1c1e0b2c12c9079106d428e31383baa0cf1cb43df4e2f84b20b2c833481f870a0bd435d8e2f103e1ba2850c2650701420e0b990828ccf) (ReplayFast.packedGroup 6 0x23c401d810f12c6239c4358cce92c7180457b410f8662095c47788db0a4e23c4036806b00de01c408788b110b2258c16288e692c70cc435189cb11d5043e198825711de149c4788375021e258c473410f866201ac038806f00da216447088db00760054009810f22f1258e2938331058a23c212bc6330662236c29388f10d4623ac035803d00de0bac12b88b104020b4c6b24257866201ac037863305d6149c478860f007200f43048a830526238412b901111b912d62c985570db613c425a486b821e215a105c331041622c2293c86b087e148429348bd8a42239a3b6c39f0ed921ae28f886a84170e9445b406180c2005400980191e7a082a43cc6211de91db613089628df7180c45e4695807e082415f897c8ae71a742b844ab9d761672198c6fb10f200fc19884ab0eda2f7c41185731ace24944c9898112721ad482385470d2a0bd470947bb8d223bb22b9c4ab06620ddc7be44ab89560cc437d88790f761a54348916d0ae645bc8b882f710e644844afc33d171915ce43c916d07224324774860f0c36185440988730ae637a44af897f12fa169c2bf47bb90f212ac6b3833122e61ad437d897111221a8c8b8888110ca151c12e87ba92e312ac6b3901b12e12e361c882d3171a411a80dc8790df60cc46b3917322fe1a8c8b88931203624b28bfc3910d6a09742e087bb89261eea8b9c6fb22da217c488901b807200fc8b94d678a2e1bea2e4c0431fcd12ae37d901b066245c445c88b705ea1bec35188cd0d2a21e41c886b5092617221f1cb8d0df90cc61f186fb066212ac2908d6689570cc425583310a421bea897c909021e222a255c87911f6254c772882f1bde12aa6b3c76d117912ae8238910894f183c31c433187c6359c1f184ab0662129c4c989250df61a542a388790d6a0e441788ea31c27413441f44a799760f8c25588d307c61bec19886950a8e21e401d803f116e1ad41c882f11d4621042538af89acf22cc4858cbb8c1243e2255c76d22fa23521f1c33107c632ec10086fb0d2a151c036806f069a12ac42f4cbb8df6272e01d803d225d12ae37d8879007600f401f86b5067e272c65d84ab1acd0f8e138833100d601bc70982ed12120b4c47d86fb007e0f8c6ce4e139c26242c8bec60121f1384e37d852111f50cc637d8879007a00fc19889030d46082434e857115ca242c484859311661a4430789d0866321e401c803d066245fc4668e1304c6183c8be89810c120a4c1648df3123945f643c917d1dc945fe37d86a315ca406e45e852111a90cc643c833120361a8c43990371249406e37d894b110200ec01c810f013e2fe26f4c5e90c02252c138887900d600e401f806f05da25fc30782d30c7a308e6ce8453185915ce43c803d007e1a8c34e857110e6164c60f4331807a00fc70888370fda0cc46f4869d184615ca6f4c33110f225fc81b891c98471b9c13886fb10f200f401f860b0d3a15c42908593183e254a198c03f04120cc448e4c1f8c1e3302572c03d007e308a4b8c6fb12ae148c44846fb887e1bea198c879072217ec7088693106a0cc43bd897d0ee2246610c82be91ff0b244bc4873807e26041048992901f010c80d46fb8df621e401e803f122e25a4104869d12de15c42b985930c0e231c3078cc11d4a411a37dc6fb123210fc40783c512e1149e2938872901f2504439887921f218044b7860f0c12231c01d8039007a027c60f8bf90402065440788fe925f1afc2d386d4923310fc48b46fb905e37bc43c86fb1d62245a37dc6fb007e00ec262882f1bde21e448c90c112463aa430a891f0e0f1afc2d3869f0e0d233e46982bf119d1bee43c86b5105e37bc1c886fa91ff23fc4978de915c915be2ff856ea2fb20bc6f790471239384e70988cca2ef37cc49250998d6a1eea6f4c8ff06e624ba6f0c2c3172a0af25d1c0431745310e01c803f188637842298de89e7b00f401f86a90bfe15ca58cc547163121e621f88789ddf0e3c84c4e138eda25fa674c5e90be617b42b6897e898f00ec01f86a122421a242634c6d871e3bba453cd1718da33a243cc87922ed1246348849090f31af4809806d00d621e443988a703c607bc01d8039002a004c295818312ce04f448b8131093d21e635e862f206214ac299852f07060eb428c884d10f221bc432885f1d0e384c09887dd9e7a1f728bdc93d112e00ec00a801322f305dc0c48caaa2ef25cc44b852312b1308e34e8c22a2eb0f8c04f8c28a2e7027c1f18c3aa2e30dcc572516f92621a8c49c516d923a1a8c492482386e22b92403c547100e1d8441150e587c63812351c6a321c93df613186091ef90b1e2ee82c69d273fcc2308e92a1b710ac86d42ff82fa0bfc8224e598062010472c516b83663e126a2cb951a8a088a8b4c39707122b1a7f7c0cf1fdd459e37086e506f9282634d8a110d3e145c5045165803a0472144c28920b51d7e22b84ad16a504ce3af8132a2c703d40d28e78a2c3106473e515f883a39f28adc1a117651c363868b8522b545760d08f52974303845d0515b831e3f3a734c2551cd11d4e21284810ea613ca8acc1a51f69455e0d18ffca2ab11547f94ac5834a2b12877ca190a3e2d92873c51721cd3ff607b8f2e8a9f3ff42a74e95828e3a5280dc14721dd20f620d901a8a9f153c41e515381ca40325a7c51d0a3e2d3a7fec5051ff93f260ae8fc88a9f))) (q (ReplayFast.packedGroup 6 0x3772293c5f91dc1135e198803d007e164c2ab908c896b082408b84b50a36264a25ac06b00e20824235848d08fa0824198806b00de0bac1678da088d714bc226c02f0412265408b8997066223d41578ee5106e1fb4673859300d601bc175803d007e11342b98982889b00bc19888f5022e265c77288370fda339c167843f807a00fc88d42af855e00bc299890c855f0824484833111b60b3c035806f05d6004c05f889f055e23f40588c7e855f00bc297890c84170cc400b801900e2082a104c43f022e0abc485833111b600fc10485a7120607ec483868f0c06191c30c88fb1166096416590791bf611346ce443f822e0abc21f833111b607ec30182e311660b2c6d2443f855e0cc446d8117007a00fc2c9843f120607ec30182e311660b2c88d443f807a00fc2b742af822e0cc401f8209055e23c44c0869703f6180c46a903504021d943b9830512490abe157803f041210fc235852112d111ae21f8331117a045c0fd860308d61484463446b8d2640d410085210eca1dcc1828916887f045c0fd8693007e082419886fb11c6252c81a82010eca1dcc1828910855f00fc01d84c50d3e0824017833100da01ac00b801900de01c4111834d057e103c21f82af12521a0c4c242af80de045c35e81fb0fea180c2c9806f0662005c111803f041218cc235874f0d2a0abc48e446b80de0cc400b8223116e0abc467443f80de0cc400b8223057e00fc1048117007a23ac46e88ed08d607ec30188b0874b0e1483f4399866244ac16788b086f306640c68c04869f1bac3048378861309841cc42e7807600e45e042578d2e350208bd17d069e10fc351802f00d60064037807104ae25cc4a0896f0d7a14bc08b895b091a25b420685b708fa16548988de307fe259a12bc34f005e0cc4035806f074a23d44ac8995112e095c46c82e7059a0c2212bc02f074a095c7af909722f50e96198852f096a0e9428a88e2896b145449f43a58d7a045c30f83a4822f14bc1988017003201c43148116874b124c35e834f0d361a8c03780710b6e1b5489884f10a2a254c4a28819129d0d3e351843f12d214544a54309807200fc8ba420b8c521b0c08bc52b08162f1a087c5f7100d00be198806b00de00bc17584d70d46043c30e8395022e0b3c18482610416095c74083cb078e0d3c4738902869f043c1848261072a1874198806b00de00bc1758e85102600f408b82cf007e17ac88d905884170c241a7810f022e0b3c1ca833100d601bc01782eb09ae1a8c30e85270dea00f401f83b51ac6365c1058813074a2334864916c874b17ac2ab905884170c24087861d1bde3e941054309821e045c1678395066201ac037802f05d6135c30e85270dea00f401f830922e2095c8b788b9076a243c6b18d97074a155c4ec4309821e045c167833100d601bc01782eb09ae187401e830920de2a0c435856c86130c240878117059e18744598df3116d0c2608b810f059e0cc4035806f005e0bac6ca810f022e0b3c198806b00de00bc17584d70d46149c01d80390ada0c248b784b5110115b60878117059e0cc4035806f005e0bac01d803911f2216c25accc9185a350c0c9835d1a510c2608b810f059e0cc4035806f005e0bac01e803f22361d3a08bc33100d601bc01782eb09ae1a8c087803d007e25fc08b893722e22a0c48488d30e9e44ac88d411789ae1a8c017897f0d36043c01d803f0ada242434b8ba905e61e343c5811707f21f143b986610d5e1acc4bb888b098a25bc8978ded06120cf425a85f512a515b626b802f021e187412b88d32192248a26bc4d7005e0cc4035803d00de15b41758d648adb149c0178993059e043a26bc527005e264c08782cf0a4e00bc4c9810f066201ac01d803d007e01bc1758395199215b448584d7060623541e38ae50f3626043f685eb2236129a2b6c039066201ac037802f05d630b401d8cc9021e149c4c98d430dea00f435083b51c3e0d7444881931a51135e293802f1326043c30e833100d600e401f806f04e209642f8820105ce26046ce8c2d17961a741f0881512ae11346fe43e1807a00fc2b685710bd240f2154c93503d109de22a8d9a822f0bcc739402f821e135c1ca882304b2187416587b52162210c3b782a505523b34423879d04e20cc4171803b007200bc01e803f1aca33246ce8c2d179637d41e5823904ee03240418151033237fc22680a30e361cb43aa81dd022e0f847c647b58a4e1ad449286b10d6a208c13883310c02262c48f44d79046043c16583950c3a149c4b886b109ae1804351827106620b8c01e898b1aca08044be44d78c66262443982bf206a08643b087b509ad25c6087882304e20cc417182cb072a18cc2938df52162210c42387670f3a40d41e588730d46239e473888092c7235430181fa9047043c30e852722fa2354301882304c240444924823821e18742938039007a24e413288230526242c164917691cf00ec0f083c3197e0c0c664486b9be6243a087c527066223c4087886b12c60ddc47388b092c718046ab48e78a4e0cc4478810f10d609c4171837311c2258c293833111e2186c5a088e490d7043c198852711e223bc30782571162239c1b9886a92c7432446e48e78662149c478810f04ae22c4477860f0d4200ec01e8e1f10d7237486488e084af0cc4035806f06ee0bac837410f8662095c47788db0a4e) (q (ReplayFast.packedGroup 6 0x1f321ecc4b707b1005e0a38016857f038c15f407185ee01c22c0c0cb0b0115f606490fe8af71a8463745738d42304a2b8c16502ce1b72191c6a1064515be2f889da8adb183477143278d420c9a2adc5f11d5d14e61c88ee8896f19cc25b4537870a433a293c013087a094c4c74111837a346200bc0f30221000e22990170e36028c001800d002d13761428ff889af03648b044c79a9e0efc6d444b58d823582235c49708d5127e24b84fd041111c6141821088d7013c02584fd0d8213ba192c6a10649113e26d8cc2887f057c87d44019dfe20721f4c01316550f8620e803c873300c4386437b8196458a1bcc0cb15890cc639387a3016a0034200432181e63e72175c3d3082e0fa2173c03101aa1c4a171c24d062e3d3478f42bf88e20302157c9910c122342112c6e505ee1b12105c57b06f6118a104c69f098507ee20f84271bad074630887ed0f6e11f45f0413b8d821a7c8944135999e066461b4117804a00a40c440718d420dc4190406f80da35441de8d4c80db0f0c87a406b88420f92030c8030d4243ea01fc1d1176900f601a8dd28077053409a4039802601fc58e82530dad00be009804b12b900660c98f9a802f00dc229841f17790056297840a8027045c10486a1066200f401f801311c2237400a88eb0ea215c45ef85ff041622c447787890b461e3447687ed0c1a0f8200ac1170662004c47088dd05ea005400c85f30d1e2f740bb8856802b045c198801311c20e1446e4013802a045c03088b903f6004a00ac01303f6004c3198061005e045c198801700de0ab411188b7076614dc29c88cf11923a5c4614013866201ac08b806d007600e400a801300e20ecc09d88a310ca07bc0c0906482770894167813a844b018400c8209007e234c4918bdf206625fa09dc3870032098410486a119d204ec1e286e90cba1a4486e878d1c521fb43ca83c7067a131c4b789690c260f82038c533005d018608b8061070e0e34487406180c20cc413882e3059600640178117002e01bc03889310d1e44e4111890f055e24dc30989d10b2641d411242af80de0cc400b8223005e045c15683b303b622a46bb407180c2096416580190662005c037807102760f144bf8223123a0c2434a413b841220bc41c8e290f3a0d441e382ef067a4482038c259003217ec10480711e761ba419e882f224238a4177835080e3018400c82090cba1a4434785db12d20cf4263406180e20e1c0304071807a00fc10486a10ae2164c3a885ff04b20b2c00c85fb022e24dc496861307c2274440a86590ec6113c26e4061807a00fc10487510bfe006403080711dd6248a038c03d007e082435085710b261d442ff865d21ba1e342d18ef7124615f44c34061807a00fc10486a10ae2164c16582af003100be08b801904121a840178331007a00fc47a893d070e01c446c82cb0276260c0308571132a164c157c61307c2274440a865d21bd01c6017820900da01ac01f806f00e22f7c4c2813b8032045c017893d066223d48198928822f00bc08b88970a3e006208bc2090d4200ec01e8e1f06e2045c09d83af055a082e198912b0732234a09dc11704121a8401d803d1c3e0dc4198806d00d601bc038813b10b20b2c429413b84121a8401d803d1c3e0dc408b820b00da005409d806b03de004c19880bf0072078c15788b122560ab41ae849f0f22238c0d78f32855f045c10486a1007600f470f83710416078c035806d03de01bc1988017044600e416782cb119e234c45b821b055a3044657835d0326343a105c331113a0b2c44d41178a6614bc104806b00da1a8401d803d1c3e07bc198837105c60054009820b022e082419886a1007600f470f837105c600e40f1889d11420e341578bf5184e0d741bc42af8332063c663835d1945082e03680150276082403586a1007600f470f81ef00260cc405f837105c601bc038885910be2134437838d016231f46348c5106ba068c62f411783060b9a00cc2090d42045c0178331007600e401e899711e2255c10580191c3e0dc446a88910bfa0964165809f1c5e2e5c3b090bd0ab500661578117127224940378331002e088c478802f132e0c244c490750b460afc00c8992855f045c19888f1059e0b2c4b18992841708241058117007e2f7c00c899303f7180c0fd420b86620b8a0fdc11703f5006608b833111e20b3c319833100d601bc1758117005e265c35e89810c660cc400b806f00e2082c2db8629178e045c01789970a5e045c0178997003201c4295840a8417045c492806f0662005c11188f1005e265c83a89890b2a086c6ba4209855e164c105803d007e08242b9894a8413082c10489530662238c16782af00d601bc175843e855f0824105895308d6082c157811712ae4444772446b8662082c471444d8b9e1bba112c9330b2a24c2105c209066201ac01c803f00de12d410582eb1845082e23582250412258425a833111ca01ac038848d089a01bc16686351186310c105856e896b11ac112820912c20cc447282cf00d60824198806f05d611ac104806b00e212346d04225896a0cc410488ef0c220abc08b88f10d2611f41128ea7116108961988209096a23bc23e8611022e23c42fc844100d601c4235848d089a0abc00b803d00de15b429388370f6e1fb4231863707f6164c26b858b044a23b42bb8d5e8adf2b942db456d807e) (ReplayFast.packedGroup 6 0x228619783468f47347463881af19d911e62f084788c8305243d1432584960944192463f8c8216e431f440d886e0f5486d85a30819227e6238ca10352326244ec04f085601fa44dc04118b1225e07981369123011c8af47a383521e8a445c6070d3a3872444c80d1c563b5a441c037177922061968f4a90ff107c1e98354838f071c5998060903335fc1188d8c85d73be4175475f8566091411147118d661c422b4c44320e50ece66f8d170352318a14fc29f0366069c0d88c4e853f229c0d281a318a9002614f8008862733d45fe8c9d058312cc22b819f142d0ad629986bd0d361b8485a86eb177615442e785d10bae1824818852b0a8214fc41e86d90daa05a412a81ef20aa38f406380df1f7e44dc345857507b20d341b983151e8e0c4c0c283b305823da443982b51bba379c61f875f1a110ad643f82b51bbe37646478d3919a610940c98e92856b15a467b8cef18b6341c13a82b48ad31d7c69f8cd7103237940c985688ebf12b43af8a6702622c1243fcc0117e62fe46208c3b187a12cc306487390e611542288c3a90e7377422b8c3e90df31fc2308d9e90d708e411e8d6490d3107c00146598cb23652432ca2f0a2a287a155c21b07fe0aaa42fc62f2061216e17b885f13e2427c17b885f13e2216c33e83912026284a42fc85b0cfa217c8098385070e273242fc3850716280a42dc85b07120e144cf485b85ee26841c789f090b30c3c46f4857832a32e23ecc1790fb238a46568df690a70b4c54040ed82d203b41f4477d8a3e146c50d446781fa389a155c0b10c3e3b9c155877d0b96119a009c04900251eb6228841f01aa12043df87bd0f3e2e147308fc082a3090401981511de515a60a38f248807055c4bd42b5882e0f4c2308fad08061eb438f428183e60ad421b856911ee0f5c140484d82062ce241ec0dd1ead197e5d5902e8c6b197c31a8750907318b481d457b8af626fa41bcc5f1a2206a466d48079c96201a0cccca71a2e0664604482d8d36168c2348aaf1c3a18ac2e94829a28e298a412c69b0a0a273a0c7c193031e32d2411c42509f12076070807e9033342c0798cd684930134124807e900f422449d88ab0d7e44323f7c2570fde3812401ca4b02ea26da400c27518691ffe639827517dd0cd635a833488d31afc2d1866285730ae423485e68feb1a4c7a242f985f2084a3f8c9751a091fa64e0851d1531153e345854f097d1f36803839c8f8b01cc1a6444b871e0bc424a813110421de46b642d98c1e0974169838b1f4a1d9473b881308950a1e12e8e6e817302e416c82868f7340b4261440786260842017c245005e38ec20390208f6b00c40698e7c89ef053420d84cd09ed1d7606a8fd88a970e445df8eb086ab3f4c2298f1c82670974869878d06a902ce2a5869d0d15002e3038ec4801308c43ae87250166002400581328f5f07240ad47a381922acc2be47918b463a7a3c5c1771c3119de35f85a90ced0d4e33483528ecb097430782d3216e413a0f6c1ed0a36147c43447618d3e141437dc6bd0db115861a48e6c88b703a424642af886612320f6c6fb0ac21d840f690f90c12145445d41ed8ec207b465d88c483db0b147458bbb0c120abc46588bb08b61fa43f88def0f5e07b4460852f11ae411c45a4761a2fa1e2c5dd8761006200d416982790eca1e9c22d851d10fd1e2e018803512a20b4c13c8bbb0eca25243d3845a8c9b189c326476192a21474444475585a600c401a82788ac3255428e888e88b717ac2b041ed806200dc22085ef08fa116a0f5c1eb03da01fa3a8c8111d5a2482388c13117ca38ca386c5ad1f45158601a80370b2a158237dc8830a3a25322c0c60704ca0dc482f820f052110e6150858080c3057c0e380608027004c21c46ed8026412224ec01309391b1600989988d47004c40042fb80260bea34ac0131d55026600980988d1f004c5f6468380262faa327c0130ffd191e009892a8bd3004c388456b8026397a17ec0131ca100b6009802c80ff004c03f42e18dca06120e0c1c107060bf48068c2522a6058c82a807700ea018c06f80ed058a035c3298d190c8e164c2d3882905c219442eb85e92032089c16083b307760d8c35e852f0a5612f4208835d0ad6193c13bc68308ae09da341cc2b08a230a2327c64f0d061a543478acc8d071a0c532469584b21a8c058869518a22c2c0988b608d472d34581813119e51a5630c85490b99193e5498a8914fe29343dc8a9a8ad715ac327868f05962a4c52684b715351a3e5278acf096e2b22327c51d0aba0b2c2bdc9bb138612dc4cd456b86ca15ac28e89be8ad70b2c28e855c86cb2b341658a9685fb0704635857b01ca03ac07680df0382191c17e83bb076e351c1b2898d058223dc3278e3e85fb004c0e086470af603ac07680630ad6194c170818520320bf44c6457b8d421a54347857b0d7a14fc36a457b83821a541db907b0af51a5635081c11caa0d740f7850d16861b62347c0130d421a3c824834b02d6399433e86d88d1f070403281ee8d0736446c7846118f5196661b82751ae1191e31190a2845308a465e82490db918de7c186ec8c5320b40da81ad19d918360a684cd08c21d4a2b7c6130add135e02384d68c07011c41e456d8bd615b21f0c04707c10dee0c6837a8bf301047f745f38be63d722fbc3911d85176e30e88248b6f05fc73544b78c2e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4c74b8b6c819b0e2c066493b8d4224ea110c2210b563d3a22fc53108bd24ee1a486d89273057c7964933872a2ad222fc5330a3e117c4998b8a88bf117c0bb865f16ee186c37ec4451756447437e493782ee3822496c92d0a6d24d634e86d49117168c4458aae92672dec5a489170fc63bec843445f8a3a2cba153c38b0fda1dbc13082cf214a435422f82a69263083c896492d9e0a245a2b7c5470add24ae19f8e24925318ac7a74925867e37d2491c0cf1c02398a0e8c5ef03a1247e1ff820a923b0644289419982ee066248bc1771d1124161a7900a9117174c445490385fe04723c5c38709911bf61c589050df91a3e85890b31c5d0666868878a831f240c61b418d8332063c60b818d17ed131e2638db48d1334d40c88d4e8bbb1a2434740cd9872366406989168013033400440b7972a02da2eac5d50bba192a36bc67d0dad19ce339867b0dad245e6cc8d05191a36ac0048d86876708cc11e8d7681930ecc0648c708d1f1a3c1b74911a1e23b1a250c10b0941083686d820d1139243e126821084a7414c89f82530db5243633d8673201e1b54324913e88f318942d38478921710dc12442bf857e00947f546cf8d9e3f72484cd1d18e206cc6a843c187823652483c0f31e5d158e36e86d90d3a158a481c19d1a9d12ce78b83f700fa3e5a142c4b319ad085e1428216900335bc4008d928cab111432a44bf8cf612fa480c6b311fb1ad44fc48fb8c1e430c28948f99ffe2a2247ac9bd13ee278c81b8a2e91e340dc4cf42878bda183c14345fb8bf60a1a1a4c34b069123be339867b0da923b637686d48ac315845d347db8fb64332404c7050a2519462ea85dd0ca115f61c390dc86930d2403f454b867e152a1d1c3a114d50a867f98e9b0af90a76404829d054231e20d8c3a311da06c40d98c5a91db319c0da8ce28747323468281af1a6d01b603683a31b1923ae40683310e75239e68c8f0c91cb040c713486981aa21a2470c41911c10b662f782d891c7051c79448d581ca235244bc147112d101e12684068b631b04898400b8b62002a30bc61319d5173630f85cc8417185c105439981a20e62470c0d51d251dae1c6876a8d2b1b9434a48dd981a09d468f48db872645a2467c3891e2501be03788cf1b3122a606a88a8919b3a8c75284a68b4b436c2d2881a8847053c089420d841a108a464c8cd119232ca10bc24b042d002e106800a918f3cc431e42f9918e1fa210bc2f9042d23565e98f229197232c6a548d3999e066c6a742b9819e036c63f40938572024a3e9c0d301aa3682368c34f0d4a0df21f9c02907e50d3e1a7837c8d9b17b42f78a208bb31f4c727454d8ae6061220ed0151a9d0d8e2998184835733dc0d58d98807314cc01c818506c61e1c29980390da2141435e86e306ba0d7c81885d91b590d8e1b185cf21f223521b1c50506c61a6c3844363a062141429f85330d7a00e437186330dae06141b1854d12010d8e08483628767032c0688bf287470efc6cc436386c6362436642ab87460aaa0eec1dd1fbe10741d948cd9192065468a4857919a215c0c88caa919f352c1df8d8c919b066c42bc8571a39064e0c98c36918333540ca8d3c917b0ccc1978daa86573414678832b19f122e634d8d68913f31ec69281af19e51e8e0d78d348f0f402c46a450d992634f40d78d088a1733fc64381af1a610dee28e88c0863f09ac68e8ced03623542135c26b1a6e06ac671426b834e09aa160c1a5191900e601c85050d7a1b8c13bc1671f7607ee2e890f90e1100e635e86330a0a14cc297853f0a7a142c28688d517761a6c87c89b10b9e18243778cc304ee0b9415b8039063e233c44f81fb058212cc3d18c0b18320dec5f841fb8f0e07ec0d281a318ad1e8e2598451142d0c7e18f88d3119a236201cc69b01ce3dbc01c42778d7a43e4304869b177626c413b4313999212cc6ce4277917a1e8c0d48e8d11b609dc43982d3137109de13b83131172285c0d184b31a4d236e60d8cb9058235523d1cf0d1d1a1e8c0cd889e917b0c7c45e88d9934e235e28a89a2917b233445e8cb6863f0c7c28c88d683531e8c4688c670352338a46bca6f08fa299a46ac5050e11234e65b8c190582354a468c1a50346316a41bc83711a206940d18c5091a331a40d78ce4919f227c0cf819b032a300a459c8b31a5123360cd81911951232e664818d1a5123260cd81911949231e2ca89c2918b11545ff400982960022461c2f704dd230628f8a6c863f269423e89a285f3399417c831e917b065468d4009865e0022453c1671d810ca60218328883b077420e8fde8e031c041b4837c8d53022c07e8188826b04d460a819f1965104621784108c8b17dc52a838b14b1108e3548644883b108c20e8dd4913718147b143b39bc6105c6ed4329808e226a14fc3b3053d07de12181f7065107ee63281a919c1077606c81e90e961d340ee84d703f50a7e453829f18ba06d466c4793806e077438d84571f8200345de4035806a155c2118792917332c465181a3193922de63f8d29035e33da45acf9f1a5122ce6a581a319ed18a63148c8d1aa206a468248a383a613ba001c4531fa6000c38d859b0f3e0faa44fc8a3113d22c606a80c919250d5620f835491531cbc38e8fd8903b012440e48a3914606940d18c449147326c0d78c4887670a7c1d981ad03563132440c0f71101) (q (ReplayFast.packedGroup 6 0x252686089f889c70edc69b41fb83f6138a321c1fb0c851a560fd869488bf07ec22f454b83f6152a49cc1fb1271209e0fd88268d9f07ec367429783f60a5a049c1fb012515360fd854c838f07ec0e3483d83f620f2403c1fb100d0a060fd828080c307ec030443f83f610fa25ac1fb096902360fd808c812f07ec04b44bd83f612f22b9c1fb0ae525160fd8fbc821307ec084431983f60c62186c1fb06190c6e0fd831a89cb07ec272494183f6358206ec1fb01b924fe0fd8e74927b07ec72b45e783f6179a345c1fb0d15236e2f690d68c972a748238a888bbf0bdc6079039064513be2eb85df0c950c96192904a881b07ec29486c10dbe04ec21f840d09dd1ade33486b6898b25d4314418d922e13120b7c3b911b60a7c0ad818c8237046c0b7493381fa37e2414c1751051249e29680a6923b1a7c37186bd1a421d8448bc1fb02ca2f0c367490b9d7215720dbc38f036d23f6610862891f702240d44023815a416c03a8022816f0e2c4f840ab9d461bfc47e4023811202ac05682bd004602da461d05f118522861c589a08d231a44335420d870623ea064c20d1fa9027604e80c88f5b052c3d642218c5a0882001c41f00050aa60ab82a888971aec22546b78d6e3a3a306c0cf0c191eb611988a08a9f067c3d641fb83f6153a484c06522c907ee28281fa8d0f076c7a94685a28a3daa33fc4ad172119e612a91408ce314b4061454f8ce21a14343867f0cf2153c0fd4905803a019408f4903830a1d64489481983a6061213acc391ae609d46cc47f78ca24362271c4eb09c615ca196c1d718d50cae195832d0fed0ece1d9881891f724240d681a718cd22f66c388bd1a0923a66418cfb035e34b2451c0230421207e3528bbb179105fe11a889082fb05f40bf84c48fef0ccc6bf47f3a27a0d9a3edcccb033e30ba3e2cc37033e333a3c5cd35032a333a3bbce310269066e664819b1a950a7614e8d991aee0a8c63f46fd8bae23a235cc585227500d611d80348d57125c27746958dca207a347d1430992123232ac51f157118fe212859e801300246d345db87221ad449389d48ba3109420f8db68013320c67d80091b01027e296809e8b7b0e2c499417f89fa125c36088a302fe1a522b7c42509e9027e299809e8a97058c41344c980ea1f1222fc1631f79082e35c861904150e36164863e869f17fc813409f8186029c298809f069d080624a88fa813f0b145dd8f5f104a14141ef85d307b23b1c028838d08be0804264854b013e1474575409f8ade0b4c81b8c2d013e2c1a2a5c54b0ade1474576456f8ade1474586456f85e20cfc28e87ef16d1152e1698cf71b3e13346d144c989921474543851d03322a22264c51d15250806264854b0402147457842018d2e080470287f30eee14741828b108a9714745b544c98a3a2a821a7c0a701863d7c8be834f0a3214745ac8a9515d240dc582434f8a320d3a22fc0ab21e602b21c6c2e51bd6240a174c4870c0218945a082e90c9509f61ca9122814f14c4053420b84360e34178833f2081029e299851f0992147c053851d16c9029e10580c30a3e117c17b904502e2125432a82f7208a05fc1d58ae3014e0e44589420b8a3e030c2a584c90a3a2d9428e8ad10a3a15bc10584450d661254858883f108e3ad43ce891d04fa2a7a2b7c6b3092a2d3c2228bfb20be0e0c0b887da8a97147c22f84c98a3a2dc222fc51f0a3a2d3c5778199161d082e1058aa6855f0e3430c8d0c814f070c6a8819d033630e466880a7011e01ba13ec3951dbd082e24a86ab15ae3aa41ca82590596210c41f88470ece3ad43ce83cb123a16f413e4199888a0cfc1788eb10a96210441f87731d6a247432d819b060d045e31682c2818714c4012c533004a030c28e851916490096061845f058a00945a38b3b0d660b1435286e11d1603345dd900b0b9e17442eb8609165a0abc548868f1585009622f80c309920b1435286e11d1614140668bbb2016173c2e885d70c123d1c15783d904120c4418a8f6b097a1b7435786bf0b263d245069137004a045c5e681e103322cfc70b8ac0833311141ff881104161fdc23e8eb503322af2264c2c50d4a1b8459a8b310d663a2c0668bbb2016173c2e885d70c122c8c1578a8f0d1e2afa0ccc445092a14742898197151a15bc59440c38a66117c061819906123b742ed851916fa2aa40bb8445092a097458b84c88bb72dcc28a8b50869f14745ae419986120d3c21b8edd22fa06621a7c3091dba1464307834f15460b645a544378c360d3a184c69b120906665ba8aa507160662061c45f01860c22157c5051e8e0f64261831102360c5425e86dd0d7e44dc157890b1eee1512061c0c31f563a2c2eb85cf1eda23cc76e82c50d4a1b842828f4707b2130c188811b062a12f436e86bf1e9244dc08b80ad12163ddc850434f82ee1bf2184c45f019b1a941a78faa8187030c06683090a322b6a184c51915aa2b6448b8705108a2adc87640cd81860c2421b8515019910de5b98b7d122e1f8c77d90848613030c21b839f04c205dc2228308886f146428e8b4a8613176c26440cd84c22d445b38177092a11143c540c3858a1a9437081a11d1614145dd8905201617443048f4705ca0ed41ec84c31ed60c4408d8315097a1b7435f8437226e09247a49025004a030c0668a85127a2c6c56f8309170d24f628e8b511622) (ReplayFast.packedGroup 6 0x1cc05f82bb07663ebc25183f1096103066d1842501f633240788029179e132c275896b01ba128c258869d07ed02ce0818d29034a31fc0f080fb11963324083810501e20084014848f1b4606845e780c100ee01cc0718da1084a050426584eb12d6128c25880b307e9123e0d0844e890f031c06c80c108e63682211c149029e33dc68c8cc8881b146c5bf416b82d615046d0416b80f601e40ae8cf702d6368c0b18cc902d205140728c7f057210942068d9f10de13344758fd7116d10366d18cc9081a128c74884b0881b109415c8d8d19ee0ff46b2840d11c60c046ca8e4d0516228a206c7330fae208a1fec0f31db60c0c85743c9838639121dcc14701e6203c089822d0e6622743eb8b911b390ea612a82fc874f022461643a18052207a1a7c6230d7a20c429e834e831b06342d8813b0e1106368be87090d8213fc06b869f221e125c1d084970d3e1b040c643a18a5a10321cfd17d0e110e6627f8efc870f18bc377436588aa344a1a9c4af09e50c1e4628cfe860b31e41978c5a85d313fc01c42dfa0da0056295801485bb06140d442db81ba050a152c3870bb215f212bd0350eea095a125c2d902dd08166f9833f073a0b5c2ed88470f9a1e7484041779c5205e41c483530fb1009616782d314fe0094550862f02ee0ec4818417785a605dc012852b154105de1698a4d15120e3c1678a7f004a2a84087813102ee2a341d687f11b9505de24a86bb02620e3c17a81791ab61d043bc81b707860cda012c2d313720b4c0128a8d07162a240bb87cc804b0b4c4dc8a890c66192c423879d04960094102810e8497027c5438a4d067e40a2102c6e505ee12d428c8a94804b0b4c4dc82d3004a12541028a93124220fc75a84450a2605c4265824b04fb19bc053402585a608142658a8d137209f40128a4c84fb0b4c1028a93124220fc4dc838b1c1605cc6628a8884970b4c5268397040a2a4c49088470f3a21143a1883f0e062104780877b0d66183c37a88bb117e0b5c16a81e3151204c46c28f39150e05c417b8c0f06e60f2454f83430a4a3bb432d871109a60ff42cf420585a626e41678a7f0592197c5468979149a05d40f188f883e33b74172416f8c1e17c412e876505a638642ad83c70c7a0f2c11c842702aa0e62087c20516ca07c45758edd152e2864350810f16ce05bc5a6861b0d4e42d41b98b6312aa2c9c01282d304ba29a4740906883e32c1c0878b67040a2d940f88b271ebe2a5c81b917d16c505be583820516ca043c0b7824b059a2bac1528b5f1ebe2a5c5b39037101609f45b142cd9ebe3d641b986051f562b8c2ef42a5943208145b288f30a322d4a13ec6011c19092e593810f16ce08145b2838b04962bac76e8a19152e030c53481e31c3638a43ca895684972c9c0f8c301021e2d9c50c809f03e105be0878b67159a18740b78b6304962bac1678df3160d092e5b18acd040a2d9476e8a97059a28640878b6705ca365413e837301860ee20b7cacd021e08145b2860116821894164824b164e0a941748a19204603ac07080c314d206140b742a5821e2d9c1cf8261040a2d9476e8aeb054a381a125c20516ca3d6c16d8a970496027c50c42db840a2d947ad8aeb0c0215fc2c9874f0e1a2d7a087c2db021e14bc5a642db85b61fec593410f840a2d94222853305b62c9c1258a97160e2b341b282dd0c3e09647ad8aeb0416043c5b08b5f0d86168216ecb63159a0b3c2998a69160e0e3c54b82e504b217c45e585cc85b708145b28b0705b62bac50c85370f1e1c1476e8a9704ba14cc534852f169a3a1c8548b53091e141448e820885b714cc5348389040a2d940bc8dc70f1e1c1435e852f169a1114743851316a6123c7d58505221e348433c8208840b1b9c877412f825e2c9c4ac81f1874229a2097c66316c625645348b07074e0b6c097882f1bde2fa475f8b4d16c2121c2d38652825f28644ac8a69160e04bc57582db0cc62d8c35a83c516be160454b83a90c9a2b32097c3a70d6a1a4c178833f05ba0b7c70783c50dd216e42dd86f90bb62104423812f0ee61dec57c879d060a0c1c3b890291c4208dc0f8820509521cc421142df905e37bc6ae42dd867e1a4c6f983c70b723c6a16dc66316c625645348b07074e0b2448c8acd05b62a5c16e8aeb1c220cfc38742dd8592198c5b18919159a256c30a8b6105be0b744a386a10c9e24ba4adc95914d22c1c35a8f37143124661648b070dea256414d861d0776246454b8bfb1be62baa48ccb070d6a0ea450c466392b229a458389d3107e1c0c3318ee515d5198e4ac8a69160e274c41f87030d6a198c5938a19220e0f1448c8a968cc725645348b0713a620fc705866292b31b9c0538a1892af45f48388b6292ab0e4458349198b022d7a152c61d0f1a3bec3b788471d7e0a9448c8b608cc7420c50c46218d821a7c24b868a8b4318842d086628b2f0af41c2c59707091a0652389ab0742283a337c09f1be2030a2dec66f0d02130a1c2c5bd07090cc60678461066120a68a388291425254e7e28dbc872b18741ca83e292a30344201438595760e14563494f8d3a168c303858e929b43944fd48538bde17f44e24637859e214a191c9b913be40dc4f942959b0a280a125c37504950a461b990390645092e81c860904ca3924148863700ea092c14a43239c6a0c8c6f847778eee23224a5c0211765))) (q (ReplayFast.packedGroup 6 0x1f40bd8f2f034222dc23b8fe9217230b4040816c80fb150402d853f1b4605ac6648003001a36746d08425029a34a438d871715ea2ab4279803b020900366d08425029a34a407b8127095a161c79784f3001a0f4c45b87d11b3e3fa45c28c2d0fa6065c7e040039b4210940a68d29099613346cf807d185a1f4c0cb808508aa028c38b871f155a1f0c0828481090a367422e84ad06aa000c1e884311b4901f62668d9f0996058c694812701ca3fa463f82b9116e01f422880ad0192367203ec4cd1b3e132c212814d02c6010c491845d0ba63674256807d05fa369401a8d65033a090411a8d8d1aee0c5c0fb8f64833b010c0a680370c7d01f603e822d08160f44441416b833a05aa0bdc4a31fa905ae02d8d29032a051c07b85411b42044c394872f155a1c7429f8da3084a25ac26584cd1b3e04146ce84510eba30b40728fe9057205ac1dc41059f12174c63f82b908ba3ec2064c89d0b4a032202dc5411b4206ac63f81a7020a36740bd8cc9184a3b4425c8da30f92016c2338eb3185a11543068d9f08563ee20bdc5411b4206ac63f81a7028e03cc0bd806c8357069c2a08da101be06fc0449001185a117480687d31992051c07981ab1b3e106422a819f0902419c08941ab88ee40020d3c4a3184a33240cec4af028714fc6d1410587be050c1898143199203cc0a385411b42069c08280890a9e30b2082c5411b42050c664814701e6069c082841f006e010c15c848100be1efc3de822d0e5a1e7c47183eb07ca0c040ff800d1aca3c840ce41a788ba400463f817b033b30b40b583c882f7067c6e48ff4828715046d0810507be010c0b18c2501fa43dc25186a10a7e070c3568da317a2119c80c8499029a37e46168c7f057218346cf814308ba102c03b900c8287107c01b848100be1efc3de822d0f3e2e141f590ab0aa607f413882131ac90416229806d9fae30b2009cd4b028614f40368da31b3a004c082414382861512036cd4b029202cc039853d1b4612b40368c7f019607a43a58af5172101b629e8da31a964074694806d074d050e6a580dd1a9601cc0a480b31b420d9461685110a1e041c06c89651f261aec26580f700e605248a587490f421d1c39f8aad09e22f2c8ac808706f23ec46cf84cf02f6187c130845d085e174c20587cb0f8e0bd46ce83d1100a2084228841f0ab20f9a083c08918fd00ee2518f7919ee050c6d184cb0a5214b40098da10a8a10940838c251b3e34a407b803b0e6e1cec5c2833118fe42e47468081185a1f4c0b6c1971fa1050e0d081431a3233da0a1c0731a9630940d08127116e14a48a890b8820f15046d0842509d233dc2658143020e33220a1c4af120d041e2a08da1084a13a467b84e109ce14b42658bcf02c6016c6948ffd09463d9427386a10631016e2a690f6802714b429484cb0a82352c059801300b601ec67b896501b9004e2a08d4b00e6041c6168e8d002631fc66480cb1f31041e2a08d4b02ae02cc03980d100da25440f48d290e9240745c28c7f0a2a3fca009c0b300263a346948c7f019625943428cf6820b004c69480c11b3e106c26691570a2a043a06ec0131a5101b60ab8073016603440f4874900da367439587470e6a3974664868519ee03dc4b28f9d0996367c060c46d0ba501b621084ad1f65004e03680dd020e01b405980c101ba050c009803f19ee01cc21180170e561d248a5853d1b41004e2118073133a05b46cc83c1011e3324082912719ee38b400b83330e5635dc3a48247002607a20a1c0dd018201b405980731f52075c29e81d519ee368463f814922961d245c2872b22aa005c6168cc90d52023c42c8c1d04dd041e664850520c104163508bcf09963a5467b803f09aa137c6cc885b0d15037608280dd19ee368c0ab80c100da02cc03981d703aa31fc06581e90e921cac00b8cc9011e0f02082c0dd19ee368c0ab80c100da02cc03981e110a2151480e8c7f019607a43a4874d170a1cac00b8cc902ca023c3f58d651f2a36941f480e9185a19648a740dd9b46030403680b300e62f3c01f91271b32132c06e86a110b613946cf841b087e368c0598073039e31fc06582a881bb074c4ce401381b2032c6d0801318fd0306180806d0182037467b8103020a13fc862410580da037467b88df199202cc0398da3095e449c24f81d3134d03766cc806d11be3324059807301e603744068f8109960ccc26491431aee15ac0b68da3064209cc6cf8d9d012a3da440d40dd9992053c059807301b90306036830111be33240a780b300e600fc67b80c101bb1cdc39a872b0e8e3b5c8a584af1b4214f46d140c180e60c04036803f19ee0e0c46f8cc9067a2f2c4068f810d76030425491030f2e0f1a060c06d00e6237c664803f19ee053c0598ed70e561d248a58da1203a31fc06581e880db01b40f0883b18d6075c03640b383c2066c0c88d291b2a023c0ce8c2d00da0d74354407383c201cc45981ab065a3652039c1a1091e368c05984cb09d2367c68c8cc9006602fc20d8047084601cc7f340bf81b203440658da1185a2e7c63f4073891e02cc27580731b1a0ecc120886b1b4a159c36c407380e6456a059c0730342050a03dc421083636746cf83d51d6d01ce24781a103c200a401080f101f6040c4658d29034a069c63f8d99090e02cc23984771b42367c02380c11ea605046648da300f6) (q (ReplayFast.packedGroup 6 0x225402488b9009205dc44a80630036007c03388551c8638d410986f105da1962024c17302da219c007838302ee22540328063009a0124033806910c60bd40bd885506ee217419f818911320ed402786b504c6210441f8e0b0cce0d442e285cb22fa22341f182c9017a21c40ce8e530c6a221a0cec87d08d62f9c43a4189801e16441d88887074a15720bdc86302e605b4433800f0f121e3477d876f108e013c2c883b1110e0abc2ae404f90c6003c1c1804f1132411c44688791d7e221a0b6c00f02ee22540328063009e019c03483af07560dd41b988990aba218c42a885d0596096481b820b02d905ce007801d0036391c428804b809601240d4400f82e6007400d800f03120672007c17310ce0194031804f009207bc0bd85410a622264438838b1b9a373c230800e833b0124025829f03be21420bdc177056a22520b9c17310a205ec446819d0a6622620cec06300d201940338177112a3f6c42e869b1af6215481b886282f705dc8be889482e7012402581a102f605cc14f419b85ca04f4001417b80ca018c0f741778a3621b20b9c1a10ed105b64438879111905ae0ed843e82bf0ba40a2c6bd1a91050e35e8d7c826702c4099413f947e15744e288530ed504f6167855c82731a8417d868a82673b4c20081278c22110423e84648243104478786d4821b11140bc8177071220bc7018eed0f1e196c4044107981e0eda082c25d088605e41c485690cca04ca07cc397160103766a882c11a6d032622686ea817f078c0b990831c7206da059c2e5000502b627e8038813b183c1c5824b19810206221820080f71a7c28387b9098223bc734900e80e706444b240178cda12fa008c2eb0225003e7b78bf3001e320403280671e2a003c640801d0022312c5d38315191500460078c81009a31e40258c5b00c6051c0cf80170e5e1ccc3eb88630666323400881cd1ca90046018800f1902013c648804d18f2012c62d809d02fe325c36984f71929003e0268c790096316c182807b00e6003c62588970e7a1e143d6400f9ede01ec026804b060a31e41198c5b009e32440328063000a2fcc0188905094602040078011116201ec026804b060a316c0a5806500c607bc2a181a1192a246c09c4011829639f439d8fe10271003e018807b009a012c1828c790466316c0a5804f19220014638809d00da39f4385800f002203dc07c873b0f521d6c1e183bf080a319c09c821d191632342bc835d03c60a944334081882e106c64784bb192901ce00f8067060201cc63a821101020a2c645408180ce0c0400f807318ea084403d804d00960c1463c823318b6052c0278c91000a2fcc01880b31896225c39d8c8b0506000c06987b51122105c64b8215191d01ce180807280f701ec05683010096316c0278c91099a325419e801f00ce0204090853f189631c41818f7318ea11c4645408181021cbc056804b18b6018c00d84a3017e312c1818ed718ea322c726819f17e502fe05680b386022422056c04b18b6013463c807b01021e0c3d64081809e3244649804d00960c144248c5b099a325463c82330296135c29f8c7080f7012c62d804f1922133429e8c9480e7019400e84ec80db08cc1978ba280b711d42e9403b8946047a009c0fb1765000e0018cf70026016c6d181571a96054c01d8cc880b7004c0018cf7179e14fc6a58155029e363466480fb00b6004c29f8d4b000633dc0a78cc901f6051409f405b89f6137c26a831a8027016c6a580dd0026368c29e805b1a9602cc03980131b46000c67b8da101b20d948a584db185a1d1c3a4874d155a1e843d5806d08ba01ec0ed81d91b3231fc437916b1f8a174c14d82a300560f446ce8d7708a217e420f83e70d7212142cd8da480f711740b0813d1d1a00a47e2886e80db016c6a580b300e636848a58747155a0d9461680d91cc6041a02dc013028500ee0e48d188027000c67b80130d0a3322009c4f1000633dc08684af0076057c02d8d4b0a8a066c03980bf00f639e47cc80f50025016e0018cf70076057c2a081c91b42109402d8d29015a3e4202dc5411b42000c67b81c9007612bc426806d0a52032201dc03b1cba34a4040805a8193400415c40818006003467b406d800633dc7e484cb037a057408185411fee14a46d0900110de1d4c22a806c80b712bc08684f1000633dc6a58545033602fc03d805b224a1d2a01dc10d000633dc39587490076352c0cd80bf00b500ee6c6803b185a12bc39987d7201236943978757000633dc0ae80e50102032421d86a3049208b41278d771aca01141818f8d1f0e080c2a98d9d04e24092064c00319ee057439987d71b4210940e48353015b132c0a04081807630b42a08da101120ae201dc72b0e9200ec05680d1010102b60cf805b010315046a5405b80e607a201dc7330fae1cbc38e84f1000633dc6d08545084a11540ae83530eba004e26588b4801b040c0de8c308007004c2a08da100060ae43e983a68007150402d853f1b4605ac66480031b4234a40068d9f0102128c01d80ad019230b40cb808501461c6c57a84f68193128c0b180e5024a41f476e90e6815b115446a8c2c810310940a68d2901ee049c79781a1116e020422a83a68103109427987d1170a1d4c22e8e8d217230b4040807d832e028a006c54100b614fc6d1816b1992000c0068d9d1b42109469480f7024e) (ReplayFast.packedGroup 6 0xdd41b9809f0046291c1d7852f145211144ff87fb1e0604fc50f402386e6027c1ba8023075e0eac1ac8a8513de2724501855d05e20cfc12b8259147a082c52186050dc21884416402384da04f40d590450ff60dcc04f89ef05de0bfc13483750d4a087452187e7147a181444d83ef0fc2008c00e80bb058e16da10ec373013e280c4f7833f06ea18b42348a3d0fde0f7c41241ab86e6027c1ba819a827b0dcc04f837504262722093c1f11be2027c10e8375044204f41d581ab136626d412483910d6a411c1648843108225e43db877b1376245410c82bd015e049c19141ab9be2088409e82ff075606ac1ba82d3000637ac08e81f6827b08841ba8df1013e04f410882498c1e26cc6f989b4844337c41ba809f138a27ac4ff8391067e08844eb83ab04da36ac0118407175a09d2110c6b5124908767d581f183e245f4517851d02dd07c67af821d0ff607c210ec21d04422eec3f48b8115e640dc58a4221844209240b7851d14650926124821283e318cc0f842138c6614bc17481450286450c10942499fb60ebc148424795c623d2110c5530c661b8434d816f043a201c11082d30a3a26f2110c633000637ac82d88f5013e4154786421d86e61a9a109c4c9115a12340b485448243130c1ec84c0812f14bc0908a0d04421af480986e30a56025c34f85051a4219dc16d892f0b46077c2a28213222a297c001851b05a629848828a4a83bf1414887869f0a8205a4036887307b2077a109c545091a038c16e40978c5e1af480986ef02422834110852b0dc6091c12480970d3a20e42d18aaf17b60b6c15d86d505be14fc0d44097848e092404b868d0d42087410985470819025e35e89b1012e14fc2a086fb10e604260728e54812f1af44d886e305b62f6c08488730a7a24bc37d848d222a1324071809703510426746810903510926530852114b9025e25080970d160c343058fbf051d091e35e86ef0dc61a6c15a917d17b60b6c5dd85511362091c22d848d0a7a038c37d91411e1a0b740e742478a8a21cc01c808918d606a452f41218a36091c090852b1679091e12381210aea14ac15a86bd216a2eec59d803902be1b545d78544848f1a7c34d81210a56087659e8517166d04862a486bd2026048434686a10d36084e28d8aff14c2112c57341218426132c35e857502421b8c16d83ff1a0e087428e81ce843b04c425b85931a42145457e42138d7a1b8c26582db0426296c0c28a0702ea338a10ac7e30e8a3bba109ca5b02622bea108c63305a602ca0fec51f0ab9062e2828e4a821304240c540b98c6202e20fbc5051d8d07c631b80b283ab0e4c30b416f83ee075456582cf0c6602cc0b78213164905be0f88b5d03ee07f45ad816f003e08420eac1fd16b607dc0f88b5d160a1ad40ea8213152a40dc574837315c6299c8838a16842707f47af8b5a83ab2c140ea883f1c162c9429b8a1683ab07dc0f881d516b9080e0f28f09079907fe870854483e307dc295803903fe2d6c0a2833d0d7a2d4c1018b2503e2404c1c38a6707062c1435d813105ea0cdc3bc8e0b0f12084665d8a9483e307dc3198acb059e40ac00181f115d1080e31987fb1ebe009405941ff8d7a07dc29580390c6614bc0ff8b251d722b2c1678003222e3c44075854483ff07fc533852f169604340fb41ff8dce14ac0538a168127038c04941fd8a3e285a0fbcb591f4245f45ad41d5a08e2c1200fc60f003d05be1c589430b2607f45ab86b10c2a07dc5ac85951d462d54421883f108e1d9c3f68e0b0f3a05bc54a805503aa285a0fec1fd16aa07fc5ac917d040507fe0fe8b5503fe080e5ad85f3160907fe0fe8b550bd6151c35f8593071607fc565862d0b1a2c1410c82f5073a21043bd8335067a20aa0ffc6bf071609841678b05073a210c30b82a70c562d2a0fec6bf0b261a740fe8b5b0c0a163a0fec1f716b21afc143894f152907de8be8b5b126e285a0eacae905e6027c85f8a66839f073c0ea89ac839f32ec4cd81cf133a04e44d7917d11e226aa0e7c1cf1dba266a0e7c139135e073c0fb8f5b058a268445089a704ba17042499099133d07de4d18139135e26ac16c89a1059a0eec7ed41cf839e17f44d141cf839e07dc09c89af13460b647ac89a083ef0b4c09c89af0c1e195c425884f0bae18144d189a905b226841b9891307061be44668843108e15542cd85990ece1e7413c83cb078e034484841d58a36268a09dc6c103aa04ea0f5c2cf0005077e48b8208827304e44d141d5892e1a7c36f8917093d04e609c851b135904e609c81cf93560b1446c41398272181446b89a71f561414319852f1a421d8415a82550a8a10ec87090e9122104e674588d8801f003c09c407b801e01ea0dec00f127503b600780ec836f003c0f541ab801e17720d3c00f1e69067600785608313003c476417b801e0d220bbc00f1cd105ce007852682db003c1f440bd801e1bb204cc00f093901fe00786c480db003c7d34069801e0262032c00f0d05018e00786468097003c2f4402d801e39b200ec00f0059006e03f800f801e007400d809f124e19c40eb8fda803b003c00d809f124e37c4338401b8036003c28e88a48037018c00d801d0342060c025406380ca018c7f040678c1e231a027ceb51ec101360a5806c8093373c2308dcc803f3e944098c1e801f003c00f806300ca07340f7401f82ee)))) (q (q (ReplayFast.packedGroup 6 0x3f9417c41278c66173c2eb8609013202ec6d0905705ca44241228f768177151428280bb003e045e28a89bc8147146c515869b014628b435e80c90dd61544304815f13760b4c370869b02d60ad435e8633013a0ba42998c6b21c2094c0a181cf02da02de07188368147146c515801f197626ea02cc0591dc9026628d847d08f628ac04e8a2d003e02644dd8edd13c1027615a82e90a89026623e8a2b003e019c4dd883f0c123d7c7458a07144a0e2c17986990b82413435a89f480b320bc3818def00b1019e307904700ce27c41c586f91202026404e89f48133411c03389f107163b3a033c01f208e26d402c87031d6a35642ae80a313ea2fa40e783ab17f6444c22289dd0cc2144c77281711c92280202cd047003e205402c8099136a019c2ae90a50bda3d7c5004067a08e02644a4801f136a099402c88150f66183c76c86b113fa019c30783ab0a6a27d4222846308ca0fec0578e15022e164c1c640a3825e183c04ed0430a6a073a04cd047016e446202cc0590c1e019e82181ce80b3411c3078ea913f2411c29a89f508fa27ca00fc01f107e075200fc01f0156019c04e86b3024e02644a480670e06383c32d87630eaa0f14772801f0156027435981270be20b4c30788431082211c3f68f010f3a3a84430805901463c241e740a385a617c400f80ab00ce027435981270ec61c0c77283c50eaa211c3ce860f10861fb4750886100b221047808e0f0cb6055c0a484d080b304fc02c823b048209ec13c83cf04be11540518719229504fe213813d079e0d1c3c087830f0a390473e82e71d9609e412d8206824f0b4c307839113aa3f2c5c682211086210432e824106860f2c3b387ed0ef60cec3aa813d1d41027603380ab0132007c169860f10f621dc04e8ea113f20e445c6822104820d0c09e83ca813b02644098def024d019e04c8067146e04fc37a81ab059a279481b89f880cf09c4108809d0d6617c4169817d00ce027413480ab039e0eac138836b02e208042248a2082fb02ac0e782ff003e164c16982710c661bd41668003064637ac3fe811d0ce607dc28a88f4813b05f405581cf0c1e0754421883f0ece1fb47058ea1013a1e24502847d0a62281a0eac099025d05f604c87951bde04be8238948815702643078397025e1e546f780aa825f02640be81d5146e146c09741d583ca40dc0ea41e582fa007c50083970c1e1bfc41f870310863bdc3b385f105a61acc03384271dca0f141e583c70eaa07940f38241068e1e0c3e084ab1cf907561cb86b302fa07543488515144107561cb860f0dfe2104780877b003e17c416986b300ce109c0be81d51126223c5008131144211fc66684950406167c1208235067107561cb860f0dfe210c3b3801f0be20b4c3598067084e19ac1e583c70eaa196c32e81e503ce09040ea88611cfd075637f88410ef61acc388833b0b3d05f65dd83970342026400f859305a609c430786330dea0f2c1e381e1067a20ac10880030dba19f4357850519861be442183f903aa05f419188f5206e25320eac50503420b341db8629063e229c192417d872e026400f85930c1e27944f386b30dfe165442089e90ef63c0435f817d0aba18b45f189dd1e9e0fec098821909a619a4773417d872e183c04c89e50dfe210c2f882d304b205f40ea862b13c1026600f8593013208142d885291455081629681cf072e081475f88470f3a007c2c985f105a61dfc1e3868d067a0e62102c5290409088630787970f2a1c0c6f790c71c1d081610280990442281a102c01f0b26026430785fb0409088604c801f0b261b944fa903713c20bdc25a8a250a2e08162d88a2b0812290204cc0990aba05f429681ce82fb2fa47418d6a813302640e78be910861d9c3f6883f1c16211c3ce817d0be21c0c00f85930c1e081435a90370b62257c1cc868d0d423d444f642058dca16c45008e111cb627744fb82f7096905f60be809d90c202744f840998be202640be89f104ba11147a1417d8d82007c2c9860f13aa20fc7058789141213fc4af86da81330eac138801f0b2602642d88381174a05f427f908e82fb0eac04c8271003e164c31985b1070209a41b582ff067a2e9c5c6817d1402145c12340998d821b9400f85930d420bdc25a809907320cf45c689f70a2e280200fc5f105a609c4253801f102e205440987a71d6a1c0c6f79047040a08844f89113088a198432b86b10a26383c4fe8171140218b46f8846913ba157c4fd42218be20b4c25388131bde411c1108397039e252429a89f4844317c416984a7102637bc88c42058be20b4c25388131bde35642ae413d81b2426a082c13d040a28e4505810522fa28d2082c10f0a5e289c30890f90a6618240e78105137d081609f8a3522fa04f209fc60f1416081409f89bf219227e2102c60f14162794179838b040a27e210ec38b04ba3fb2105c533027103be077854483573d7c10889be827f3b7409eca370a36043a093d04713f102ee28a8a3280cb019416d40238946008c5588df10d4a141437080bb0a96058c08e867b074102ee2518023156214145dd891080cb330c68c8f0a804707c416281f1024e008c6f8809e8047008c84a806501760ebc5238a230bde110c8758a470aba0b3c5018f2705ca27243b58a43027a1afc2b9413d9392280c4f782f1067e095c6c58a3d121e1e4205dc6f30047) (q (ReplayFast.packedGroup 6 0x15c69a8ccf01ea00fc6d4815900d600bc6de804708363dfc11e8239007636546b88db9042e154c008402f80ae34d407a805301ca00fc6d4815900d605747f48045000a3dfc116824105fa371200cc03f1b52370c0ac805700d634d4029815d039200646de84e9008a3fdc3d7802901e2333c75b8dc100c204cc2298db9005e00ec7bf406189463f54856401980ae34d4018803f1b52370c0ac806b00a60724023841b00c2180c73e87130e361cbc3f28f7b04e2021c2518d19199e42b400c908b1ae20c0473384b3048637142a98d830aee1672043c03f1b52370c0ac841b0062011c0308e7d0e5e015c69a805303923af468c8cce80c3015c69a808500d600fc6d4805302ba072411e82411a3200ec6ca8dc500c201a46e04057801a014a01fc05303922f6421f8675007e015c035810310321d641b3406b80a6072468c878a807f07247a9803f0a56041a02bc0571916014c0e481cf00d636d40d9800d1a6901ae0e380751ca9015e02981c90112346461b85410a7e333c6e08dc308aa054c2578057026614a47e48d3480c336e4856887e80af014c0e4894b2171014e0528d4f00d601840708dbd00a6449c69a915d010e038c64580a3029e015a051c1e90e8e2ab407d40879a9e029402991271a6a45743438db500d601846e1815703d21d1c55680a31916021c1bc84391ece0a6c6ca8d8304a23d5486240a383b2073a029c0e11b7a02946a7806b00c236a40aa80a31b860114088847703b23e2415f8e8d02b636e48568dc1186e03640298868822303846de80a31b8601146a780a500d600147b580d88147353c6d4815501c236f4052806b00c23ea469a80a303d21d1c55680e3191603ee731845d07b9038e21781d91f1e00a455540a39f5234d421780a51a9e06840d28aab0146322a070c0e3091e04446d480e31f5234d407d8ccf1a9e053c0b0806b00c23dc40f485010e8e1d2c55681510a7a37146e0843d049e3ed400d83c3191603846ca411181c63ea469a80fb199e353c0a7803302c20294035806122ba07a43a3874d155a14f43698dc11b8a3ed426b817f047e322c1168d831b2a2074159902081f702947b540e3814a3dac6e1841b1a9e055c02380a500d6018466780d9224e34d48ae81e90e921cac72e403b9b5208e401d40d99b86333c2578d4f006636a41e18d9502ae167c6d482330472360c6b881f31cf6131a052cd4f00d6018426584db09d213ac6e18dbd02ae011c20d9145199e00cc0528da901b213d427987d1068a3dd201dc03b1ae1036625185632159029626d8dc309d236f420d8d4f099601ac03080e300c2132c26d84e91b7a370c20d9145199e370c257896b01e22eca035c0d901a2032c6e08c37173e322a030c0611a3201440e981db1a0619c2030c8c9026a074c47240579ed6333a022c425027e3adc6e0403d8112322a01dcda917b208cc11e82411b0636541408dc4805f011c0028f891b79001e0c88ec11a6900066e08c3702d203ac3d280011b8a0ea40bb81731b7a36e46e18453095a04ba000c7a50e4e370461b80d517b2012c20a816904a200046b8817d005e370c6678f951a0203ec03081111b6a34d40038db9085636f47e18c8b038a2eca003c7a508a6155c01d83ea800330dc6e0804b04a2001c0228000800f1e9438e87271b8230dc06a804b082a05a46de803d086a36e422983d3025e0f9c251855305c6333c7ec8006807b36f4128803d199e011618b8bc4807b370c3938dc1186e0354018816902a622440bf8d8303e639ec6da8045000f34d4003803c808b1c743938c370326015c7e1827120d6322a01ed055034206fc7e38c8a800f11742309001191500063d2871d01aa333c20a842f0856370c6dc90ad02a6114c00083eb00d602942a9800704e23e1c47b82351b0500be3d280d500961054075823b02fa370c0a98f951cb200f41f08d01191601146de8d83056600ba0bec415085e10d46de8db907a6114c84e413f883610846de83d51b7104ce4548ebc825f0f4c20b83e4824f0f542378565045e16140fa83db0bcd038e0d082a8814700a47c740998cfa0c4441340978d82125c24f857300a1004e071809d012e004c28d8a488027049c04c80a3088217bc04e851b0d82141434f8611025e210c3db87ed08c6435c1fd85930d563bf42968013093d04be80186f6824f027405180990a3628dc490903f108629043f686bf03a218b4093409781c6025c69040ad927e2e9a04bc5ef0146164c83b809701c602b404e8611013214ac40987b1102a3ad440b8e990b261a7c35e86e3088228dc4088a410b4616a42d5846308ca0fec057853304160b6c0ef8bb911a23d82093ced30ab9045e155813107fe1ada071c09d0e11025e05186bd0a66073c099810d0aba242c04b40bb97a2160c355409da1f2027429e809d0c66438405d869b0aa2181430485cf0146110430880990bde038c00f82d3147a045c2c9843b0c76123440b91370f4e1afc2fa855f0db228cc4f783151221045e24186d514721abc35f8a430b2a247a071c6111392019c42187b70fda118c86b83fb025d02ee34d85510c0a18242e786e10c661af415a903102be0ba436a825302d614cc12a816d039e31ac1a680e3062a20dc09082d3022d027604e86050c12173c04c85ef017638f409382d31392019c439884321b61fb486b812f8b26) (ReplayFast.packedGroup 6 0xec01e85330a5627fc09c818500ca3cfc082403d941e1a04523821d0a6228a201dc6a10dd6180443240378d421bac2e786a706e63b7437082e9206214bc15a815f02861514299809d04160c2c1a5816b0d9e24340b68185004a02da01ac6750dad00be0d481ce805701dc03d401b82960ff200cc6750131005619588bc802300ac00a400f82d20c54003c4c903dd00060008007005e353a003c001003202240228001806e00043c38dc3002234042668dbd0996109421080348003000466780111a02051c01b800f00361e1c003803b1b520ff46b88dc30066010c3c587c509ba000c11e859e80771e1c00d80010a821e2c3e287c9021100de00d87871b8600446808001199e03cc0a38037007600f4116804709e63cbc3e8872b022a0c040298fe30839014e00080890f89011e3c38dc3000212bc667403d803600dc3c38dc3002234040008ccf028e00cc2e4403b803600dc3c38dc3002234040008ccf028e00cc0218fe71b521e1c6e180111a0200046678147007636e485684f30f9e1f4439a872b112e0d0479540378f0e370c0088d010002333c079814700ba10942108429083604fc6e08db91b8a36f43bb80ed1b5200dc09b873d0f0a3edc2808346806f00446808bd9065e049c6c1401b8f0e370c0008ccf003612bc3c38dc3002234040008ccf01e6051c5ec896b0226222421284210852106c09f8729034237046dc8dc51b7a159439a846f112e049c6c18333065e36d46d4809301da107200dc7871b8600446808001199e03cc0a38043099613346de800f02261cbc00d8faf1f0e00d60238dc0803700446808001199e03cc0a3800f02261ccc3eb87871b86017427c400f8f0e370c0088d01099a36f42658001094600f4856400791a600060008dc10a82001a000c001001e34d400d80c7000e03ac00180df1916039461b8031006a370c212805308ba01dc2308dbd081600ac0088d01035e01d401b8f851e820a6c1118d82806f001c00d80e5186e003c69a80370e45014e0088d01035e03dc7d887250e72407c7ce823f046236f46e288af1b05006e00d80358a7e001a00dcdc3084a0044680814d001e34d400d8c37032e115406a8fcf0e362bd401a84a309f100d66e18425186e035422a800f1a6a065c7e7871f0f86120422e80111a021c6c39c80f7000200d40d08f9d1b7a174c6dc84ad02dd00d669a8197006900fe0d782a0806b001c0088d011e46073c01081af2172322a00dc00711aa1a7c0038163176e128c0008007002234046e1814d001e34d402183011186006c06181a1039a14c40e581051b6a322c26680cf1b7a3c1c2e984311b72371422880351ae20c5c6d482411101006e7d58d35002234040448c8b035e0dec0e7400f801e001c0e1900c801f001c61290f70d42000403b80c701d6037c0728003191630dc01884550a7e128c0088d010086370c0a684250c1a36f4783840f0816117400d805e8003001c000800f007e43dc61286a117a100fe69a80011b72003c6e18421002234040a684cb000e12b4279803f0fa230dc01bcb8500a5003e27d8bd900ad0006003853f002234046e1814d0996001c0218037186e00c400785411b82109406a856f09e600ec3e887d500022e140018053046e34d43f58d70801f128c0038bd91e4600a401081011eca1b040074053810a15046e0845501aa01f201bcdc3000e2f6401b803f0946049479186a10d8224fa01fc03f0996001c0088d011ffa3cbc69a80f10386389a01fc0111a0206840448c8b08ce1e8a01bc007084a00fa00dc23f046237142c28d82800f001c25180111a02353c0a48043005e006c61b818f006e12ec29e8db910e6370420f87931f661d243de81e9090212140d1841d08ba0b540308d34806f353c01780111a0205246e1854508f600dc80e8d35034601cc68984cb099a115c6de8047818236e201bc0111a02353c0a48bd719161074320808303d21d1c3a48aad170a02d47f980a10882187c22c82590e2a3bfc231841b099a100a00dcd4f005e001c25180111a02052402180371b8215140b384bb0a0613ec6dc841f08a2011c69a86890346061c00d845d07a20f4c4a94047806e37040038545097636e422884fb0a06059c6a7802f0946004468081490086006c1e883d31b7a102c29884668037107c1f288830f4208b43de801b090a039c16a8002806f353c01780111a0200dc0398e311a6900de29e8dc3000e004468084cb099a36f4236842d08161a7c7834007802234046a78149000e370c01b80471a6a068c017896503d2132c266874b1b7a2bd42a280c10cfe36e2023c011000e151480e841d006e41840e781d7098d00de6a7868901fa3b248308da9031e1a9c045892703020c9c26e83c30005001e6a78167000e353c5ec853d1b8200dc6dc88a704ee34d40088d010346052402186c70d7e1b2c6e281ed007604f201bcbd900ae14f46e08451083e00dc1ef8d4f005e059c0088d010292010c5ec811f114e09dc01480271a6a1b1c02981a31b8a07746de8187047e08d4230804680c32e846ca405789b209da029c6bf2215011e6458d950ebe360a01ec5d31036025474e8f69125100be06880cb007a30da008c0530392113c0298011005e011661b80d5007f15046e0402f8022014c04480198a82322c0678dc08023370c02981c9003230dc68c8ccf095e))) (q (q (ReplayFast.packedGroup 6 0x1abc7f88de1044e019200dc00118d6006c4738f0d126618a200dce8d11ca18a200ac29d002a195200cc51f008d003e011800f0a5a0dea007c0250a5614a429684cb003642842a0853f001e0064850802902c6065c89a8bf2803342840148163226a319a007d0a10052058c82a800300ae014c26580af008206c428680330062065c0008ce30032002400786a1063a34ac49e83b710d601c446e8d3b00a2118409480271a7d00ce60081af1819006e7468005036206a42a0853f01ca143472a80731a7e34ac6718c67084a033c8a9815901ca1e2c6558033095e03cc27a801b009a08f468f8d2300060a2c1584073832a454c036cc9f035e312a035c00501b634fc6558d2b1a76319c0198153047a11840134029805232ac0cf8c0c80a72ec40cb8b9a804b14b402f852b02ba2ac47f8800900da07ec0128d19076e1e62023c02300d613fc296852b14fa14a40118a71086e2984023822500a6294a035c0230a5a1464539405180462a2c28f89b4807728540098a28806f008c03a402d804601ca012c5f70c8a0e2407c402380460ad4016806b004600dc01285330a5614bc1b18eb30072111c01d8864804b009401b8ec9177601ac01185450a6614bc1b190a71d66111c04a803b8c02188c34a86f0806f009401185051f560b1435280cd0a5e15141ae90e1019200ec785402d977600dc02885050d4a130c260802d0a89014601180510a7a14bc03f409580c2024e517801302dd01fe012802322fa1a3c0a2405180d6008c2a2852b007245f4432403780460094297803703160144162807e80a301ac01180250a66073c01b80510246008414c81a880d745f4035407f812600ea035c06b00460094109406b804614ac5dd80250a3a2da404f8aed14d6043c2a3869708962f52030c06b050a377a011c02517761a6c03f8505058a04840118545007605940308570804743dc011407f812e025434d807f1af602348be8a1e812f14540f8807e812b147428c816e8127059c0ff408d9446007c4dc408b8c66066a043c3710001021688f8e230dfd01fe012830880fb147c09c407b85ea0e6c24a85c7223e12541ab4077961214744fd407586fe0002039c37d0001012e15e804a80df083406e40618b121afc284405f9a32215a029c19914ad001e0b480068053065c0ca8bf8804f109402f85230add00260038009056a1d843844009813e07bc06f8ab11fe2001c82a853f00a643dc028811d115603fc0808e71004e00248b3845f0c421afc11380290e0201bc1dd4009804e027c60783b71b2a00241118b95044e0b0c35f85e50d1500262cb88e90011014e04f800703de14fc029806080df0e0405c853a80c3403c104870880a71a6c36c86dd0d7e1a6c85a8bbb226d001e04f800680970a742ae403f946a147c5c4402d89322e72015cfb90db10076439816e802f0e7c037802d003a01740b480170396415200ec02d00de0e7c282848b091219240d388ef0411005e037802d04a20b2419e839f0a0a1c1c34f917d01ae0634075804b02d202f40c484890056348433e8017228217542778f6b0ffa206c1f68ab102320c5c0d080a7039a070c3f98105003a023431382290aba0e146c083951b6644cc6d8401d813600740fc82290536014c030803f060e0a84629403f899a34bc6dd8c8508aa00fa030cc891b7e1154150405397fe30cc2668c34805b01bc1cf85050e0e1a7c030917d01ae063403a8169005a01cc2c985b30b6a16b407686c9017a06dc03681210ca21bf42a5883d018e003c1878053062e42ec2f084790a76178c0e0836d00ee0dec285807b17fe2fbc0d78c0680f7065c22a8d331a5e33743068c6080ef0ca40f681390af6041444f850b10020b443ff85d10b3e04ac67e830711c22ffa039c06f073e141406b80730ca500b6037807502d20e7c28280d701be02f4016865280eb01bc1cf850501ae1514039c48b005b1224039869f0bfe20c47c5802d1e1501ce0bd869f024205944a2819d07e6005a037c39f221e14147858b990b6a01d403f8163031a3dac08d85b30b5a005c1eb80d70c8601cc41d806f06b61b4203ac073073e2e6488785ad0a0a005c2d990db031a3c2c2da876100ba06dc0b181ef01be1fdc29d4065802a0192039c39f0a0a443c7858b990c9201740758163017901ae25790e280cb2c8458981b9157101260248c8c80c3128c1cf405d8a0a151202bc0db01a630fa029c30f0979011e34f86c1012e02ea022c9df008e27ac02289ef0a3627b400f8cbb1365011e8be89ed0a36277a022c04513d614bc00989de808b01144f186e3069e1af434f910f0a0a02b40904045a2fa145c4f640439442004c522403d8d7a24d201dc6a5004a1b8441380290866005a01bc02503161512011c0251f56008c3684029804a047445580290936207a012c6a10d4e0dcc3758601006e009401d851d165900ee01e80370076009435086eb0c0214741d1403b804a00dc35086eb0c0200f401d851d14d62f5429580bf021d00ee28e8b6e804b009428e8036804b00f476e8025006e1a8437586010d4e0dcc01d403d806e1a9c1b98670807706140018deb0512415485040379dba00ec01e89b9003e00dc511403d8d4e3b7401d809d0a620dcc01e81cf030a233c27181cf105205e40558802807b00dc01dcedd0d421bac30086a706e61b8450f8a0f138a) (ReplayFast.packedGroup 6 0x8e009800b0046004c5fd804500b2004c005804a803f007c009800b004e2fec02280590095009e009801f0016008e28d808c803f164c01b80130016028c047803f0d66007c0338bfb108201143bd80230ff200d40528079049a1ff41c887711ada35cc001812d05ae0b3c10f4023806e004c005808f007e0994051836f02e2020404c401b806e004c005801b011e019c420877b002a028c01d80130016006c0478087007d006e01b80130002009c1ae802906e2022c011802d05a6000c00d82b7005d00a6009800b009e00f400a80451dca20d43bd8294804f00dc009800b009e000400a802705ee432c1af8045140609ac6364027806e00f400a8027008a3b9441a882f0ef637bc6c28028804f00dc009801517f6022c011802d04d20b4c1b78003003635e40138628807b00dc009800b009e28e201bc013007a01040058001006e145c519403d8a5200f2012cb190049009e6fc80fd004d013e01b8000809b03240268c6b0a8238c40c7404d8192005480e8541009a3464314404d9c62150478640498a8a0174453403b808a36140524029805200545018ed513f100ce0198bf2806f004c00f8059008a0dc401d402d806e00ea014c01100161af41748001005a1a8437d8315069600a42a280cb01d23c3400940299c8a06140148012805b00b400840478342017c47d90a0801b32046d580cd036606b4695800d1a99010e0ca806c80733ea447e40178536005c0f5403785a600e4001402d805a002e319800a803318cc01b40178c660062008c017002100f63198042807318cc82b40278c660c9200dc6331bd5002e29780270dea14cc3fd852b0072031400d803d0a3e002a01ec51f02ea111405b82151ec100de00880bf05a600ea013c29b00220ba416780030033016c0778f108023034c28f8011001e025a008c061002201c405380968023068400c801100a10066032809702ea078c77790050e82170c02740118a5e1af402b806517aa01c400c8383026212542228011075a014c04b80b102ea06ea008c1310d7600dc026400b812a012400b807101821af4008869d05d202cc001803d001636bc778806300d21512008c027002e01c402480af008e03043f686130bd618e42c9856d00ea41d42c580031e063bc40088e7a808f073c00c83830fbe1e6c02480af002e01c42978047088a14ac05c8f6103224402024c52f0ff614ac05c804700fe02b449681ce802b00540e74047816a146c532402f8026424c0a0802e80831b9409d403b8a3e008a01bc07b0fba447a009c013006e023c297803a806f004c01b803b802e010a01bc03700260264009803b002e025a01dc105088601041c5860f010a011a01bc013031a14a40214013806e01240098017148d004e0248037007611740098a22809300b401d804100920154105801713fe1af429586a10dc61d8449c8105008206840988179030a338a024c0170a5600ec020804900ab04341054049820a0104517849113fd00de0208017006e011402c87f513fd00de068803b08ba019c41f87030f76024c033883f0e060f1401d845d00261a8401b8505143624c402a8a1d0b261d4408286c118ee1a1405d403b808201241c58017006e00ec03789ff0bda019c02c876d108620fc022855d0fda1c0c31883c50f763bb403b89f70cae01aa037c041006e005c024803b07160bd429c86b50be61fd42df88131ce601142ae80bd0c621df4035c50504c61bd400586071262015410785af01a6164c46688db059211ec1498545011206dc1db826680930124297804b8a36288a024c0170075011e29881ce8083028428d804080731af448540238156146c4dc401990be14cc15680191e0614ac29780390092008c02b851f1451008e01180470a3e28fa024c1fd00a5008e011806b17a900e600c807d00e1006600c8533002a04e200cc52b007214bc0d080191e0602a4037854101aa414482e8eb304560a74209804b018a006c1c7804881ab14ac01c852f034200640c280a881a7025c068c51b143d01be262806e819b36ac64081b519f102a60378e37036101ce1b8804480d7086c30c81168083010428f8a0480b703ac78840218052215c07280a9004202f4252878b1c7a0a3414480030112003c13e853f0a823d5c00a85bd11820a5c72a807300b6338c0358fcd1a7d02ce05f80b281971a840de8f190db100fe00f80aa8047008c01f40438046010a064c023124d031e01186cc818b008c32a40a78046029a061c02306d103060119062817f008c44240bd80461c2205cc02314e902de0118adc816b008c53840af80462942056c02314ad02ae01189c6814b008c50040a3804628da050c0231421027e0118a30813b008c520409b804628aa04cc0231441025e0118a44812b008c53e408f8046292203fc02314c101d60118a7880e3008c53d406580462e22030c023163d015e0118b7880a7008c570405180462e4a026c0231689011e0118b8e8083008c5974027804629da012c02314750076030801c8037008c28f8ad6803320cc0628544802b008c1bd400f8a5614a4296800f00320004011801b200240640c28c6b06c2009487e8ffb11ca03947f88e551bc2351400a4025803600346359019030a0b8428f8519004a1e6409d8023072e2e0a012c02306c20d7c80081e105c205c461290f702c6023c112894120aa)) (q (ReplayFast.packedGroup 4 0x54002800b0002151400188d31e1a022401c400380360004024800480030324002800b019200140018c210001000e0648005002a005c003816320aa000c87b8009001e0c541de800c801f001400390f7019203f44814009801e03240028975002e001c8a98ab1184a128c87b86a10a7e006c6e88dcf1a0a30e464684550c1a00046e683151e0e00aa003c0051fae0014064818501922ac429f80050036001c8a6900f04123acc0044007800a1f141ae87990006001c1de87da800f000c002836106ba03247f88017000e0dc480c8de10031005e29f80c9000a006c06f8089012240345588eb30306042c104800987e20072002c0c9002a006c023800522920082002c0c9002a011c0078e370a7e0014286801f19c634fc633814d084a0084067816322a641540048c0d000600c4041845500020c7468f8237002d007e00a8043032e454c019401b8a82032400a804d008d005e390827e8017002c0c240138022004c005801b003e0eac2ae808b002e008c5018001125601ca011c04f002f004c00d801f0756157404c80170a0a145404f401f8036004c005801f0046023c307806710861fb401280c720b218e447f855c804b00dc01180a3092a004c005808f007e2fec022806710821acc00f809b088a1d44100809d02e2030c177888b0049) (ReplayFast.packedGroup 0 0x4c008801b0192))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24377 : (runProg 6 (evenMask 217) (s24377,get4 s24377 0) p24377).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h45 h46 h64 h78 h91 h96 h102 h109 h111 h112 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s24377 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3794,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z882,(R (R Z4811 u78 78) u91 91),Z882,Z882⟩,⟨Z1787,(R (R Z6763 u64 64) u128 128),Z1787,Z1787⟩,(R u117 Z2781 117)⟩,⟨⟨Z175,(R Z4026 u78 78),Z175,Z175⟩,⟨Z1103,Z5063,Z1103,Z1103⟩,⟨(R Z2052 u48 48),(R (R Z6991 u64 64) u128 128),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z422 65),Z4275,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,(R Z5430 u91 91),Z1288,Z1288⟩,⟨(R u124 Z2278 124),(R (R (R Z7256 u30 30) u64 64) u128 128),(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z646 u78 78),Z4686,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5778,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2645,(R Z7588 u30 30),Z2645,Z2645⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3835,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z950,(R (R Z4847 u78 78) u102 102),Z950,Z950⟩,⟨(R u4 Z1833 4),Z6806,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2833 117)⟩,⟨⟨Z249,(R Z4062 u91 91),Z249,Z249⟩,⟨Z1137,(R Z5137 u102 102),Z1137,Z1137⟩,⟨(R Z2131 u109 109),Z7053,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨Z490,(R Z4352 u91 91),Z490,Z490⟩,⟨Z1336,(R Z5508 u91 91),Z1336,Z1336⟩,⟨(R u46 Z2365 46),Z7321,(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3382⟩,⟨⟨Z705,(R Z4737 u78 78),Z705,Z705⟩,⟨Z1569,Z6110,Z1569,Z1569⟩,⟨Z2693,(R (R Z7677 u64 64) u128 128),Z2693,Z2693⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3883,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),(R Z4896 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1874 53),(R (R Z6877 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R Z2885 u64 64)⟩,⟨⟨Z329,Z4145,Z329,Z329⟩,⟨Z1178,Z5226,Z1178,Z1178⟩,⟨(R Z2184 u110 110),Z7095,(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R Z544 u91 91),(R Z4474 u102 102),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1396,Z5575,Z1396,Z1396⟩,⟨(R u112 (R u111 Z2489 111) 112),Z7402,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,Z3462⟩,⟨⟨Z734,(R Z4762 u78 78),Z734,Z734⟩,⟨(R u32 Z1614 32),(R (R Z6400 u64 64) u128 128),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u53 Z2726 53),(R (R (R Z7758 u30 30) u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z3991 u78 78) u91 91),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u53 Z1038 53),Z4977,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1984,(R Z6922 u30 30),Z1984,Z1984⟩,(R u57 Z2921 57)⟩,⟨⟨(R u68 Z366 68),Z4198,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1224,Z5308,Z1224,Z1224⟩,⟨(R u111 Z2226 111),Z7180,(R u111 Z2226 111),(R u111 Z2226 111)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z581 68),Z4538,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1481,(R Z5675 u102 102),Z1481,Z1481⟩,⟨Z2583,(R (R Z7500 u64 64) u128 128),Z2583,Z2583⟩,Z3527⟩,⟨⟨Z758,(R Z4788 u78 78),Z758,Z758⟩,⟨Z1726,(R (R Z6628 u64 64) u128 128),Z1726,Z1726⟩,⟨(R u117 Z2748 117),(R (R Z7817 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3803,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z890,(R Z4816 u78 78),Z890,Z890⟩,⟨Z1808,Z6770,Z1808,Z1808⟩,(R u117 Z2788 117)⟩,⟨⟨(R u65 Z202 65),(R Z4033 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1116,(R (R Z5090 u91 91) u102 102),Z1116,Z1116⟩,⟨(R u112 Z2073 112),(R Z6996 u30 30),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z430 65),Z4298,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1313 u30 30),(R (R Z5448 u91 91) u102 102),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u124 Z2284 124),(R (R Z7282 u64 64) u128 128),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3341⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4702,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1556 32),Z5812,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2659,(R (R Z7611 u64 64) u128 128),Z2659,Z2659⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z968 u91 91),(R Z4855 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1838 4),Z6821,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2843 117)⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z4086,(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1154,Z5156,Z1154,Z1154⟩,⟨(R u46 Z2143 46),Z7062,(R u46 Z2143 46),(R u46 Z2143 46)⟩,(R u121 Z2980 121)⟩,⟨⟨Z499,(R Z4366 u91 91),Z499,Z499⟩,⟨Z1340,(R Z5526 u102 102),Z1340,Z1340⟩,⟨(R u112 (R u111 Z2432 111) 112),(R (R Z7342 u64 64) u128 128),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3412⟩,⟨⟨Z710,(R Z4745 u78 78),Z710,Z710⟩,⟨Z1573,(R (R Z6168 u64 64) u128 128),Z1573,Z1573⟩,⟨(R u124 Z2700 124),(R (R (R Z7696 u30 30) u64 64) u128 128),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3914 u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4903 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u46 Z1926 46),Z6886,(R u46 Z1926 46),(R u46 Z1926 46)⟩,Z2904⟩,⟨⟨(R u4 Z335 4),Z4154,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1182,(R Z5247 u102 102),Z1182,Z1182⟩,⟨(R Z2188 u110 110),(R (R Z7117 u64 64) u128 128),(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u4 Z551 4),(R Z4489 u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u124 Z1435 124),Z5586,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7422 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3470⟩,⟨⟨(R u111 Z738 111),(R Z4767 u78 78),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z6448 u64 64) u128 128),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u53 Z2732 53),Z7771,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4001 u78 78) u102 102),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1064 117),(R Z4993 u102 102),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2004,Z6934,Z2004,Z2004⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z373 68),Z4220,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1232 u96 96),(R Z5353 u102 102),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u111 Z2233 111),Z7193,(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R (R (R Z3180 u30 30) u61 61) u64 64)⟩,⟨⟨(R u68 Z589 68),Z4566,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1496,(R Z5694 u102 102),Z1496,Z1496⟩,⟨Z2602,Z7515,Z2602,Z2602⟩,Z3536⟩,⟨⟨(R Z780 u48 48),(R Z4794 u78 78),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1736,(R (R Z6710 u64 64) u128 128),Z1736,Z1736⟩,⟨Z2753,(R (R Z7842 u64 64) u128 128),Z2753,Z2753⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z911,(R Z4824 u78 78),Z911,Z911⟩,⟨Z1816,Z6780,Z1816,Z1816⟩,(R u53 Z2809 53)⟩,⟨⟨(R u65 Z212 65),(R Z4042 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1124,Z5111,Z1124,Z1124⟩,⟨(R u57 Z2086 57),(R (R Z7021 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2952 57)⟩,⟨⟨Z461,(R (R Z4322 u91 91) u102 102),Z461,Z461⟩,⟨Z1320,(R (R Z5453 u91 91) u102 102),Z1320,Z1320⟩,⟨(R u46 (R u45 Z2304 45) 46),Z7295,(R u46 (R u45 Z2304 45) 46),(R u46 (R u45 Z2304 45) 46)⟩,Z3355⟩,⟨⟨(R u46 Z656 46),Z4713,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u32 Z1560 32),Z5868,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2665,(R Z7646 u30 30),Z2665,Z2665⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3874,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),(R Z4866 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),(R Z6839 u30 30),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2848 117)⟩,⟨⟨Z301,Z4122,Z301,Z301⟩,⟨Z1160,Z5189,Z1160,Z1160⟩,⟨Z2151,Z7070,Z2151,Z2151⟩,(R u57 Z3010 57)⟩,⟨⟨Z512,Z4398,Z512,Z512⟩,⟨Z1355,Z5533,Z1355,Z1355⟩,⟨(R u112 (R u111 Z2436 111) 112),(R Z7356 u30 30),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,Z3418⟩,⟨⟨Z717,(R Z4751 u78 78),Z717,Z717⟩,⟨Z1599,(R (R Z6292 u64 64) u128 128),Z1599,Z1599⟩,⟨(R u124 Z2707 124),(R Z7734 u30 30),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3680⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z3976 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1013 68),Z4935,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u46 Z1935 46),Z6905,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R Z2909 u128 128)⟩,⟨⟨(R u4 Z345 4),Z4173,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1193 32),(R Z5256 u102 102),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2212 u47 47),(R (R Z7144 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u4 Z560 4),(R Z4497 u102 102),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5662 u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7460 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3488⟩,⟨⟨Z743,(R (R Z4772 u78 78) u102 102),Z743,Z743⟩,⟨Z1659,(R Z6494 u30 30),Z1659,Z1659⟩,⟨(R u117 Z2738 117),(R (R Z7790 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4008 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1076,Z5010,Z1076,Z1076⟩,⟨Z2010,(R (R Z6945 u64 64) u128 128),Z2010,Z2010⟩,(R u121 Z2932 121)⟩,⟨⟨Z387,Z4246,Z387,Z387⟩,⟨(R u57 Z1239 57),(R Z5362 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,(R (R Z7226 u64 64) u128 128),Z2242,Z2242⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z599,Z4582,Z599,Z599⟩,⟨Z1531,(R Z5707 u102 102),Z1531,Z1531⟩,⟨Z2610,(R (R (R Z7530 u30 30) u64 64) u128 128),Z2610,Z2610⟩,Z3543⟩,⟨⟨(R u1 Z814 1),(R (R Z4799 u78 78) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u102 102),Z6725,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u53 Z2757 53),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R (R Z4840 u78 78) u102 102),Z917,Z917⟩,⟨(R u4 Z1825 4),Z6787,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u65 Z219 65),(R Z4048 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1128,(R Z5132 u102 102),Z1128,Z1128⟩,⟨(R u121 Z2117 121),Z7037,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2956 57)⟩,⟨⟨Z476,(R Z4334 u91 91),Z476,Z476⟩,⟨Z1329,(R Z5479 u91 91),Z1329,Z1329⟩,⟨(R u46 (R u45 Z2355 45) 46),Z7299,(R u46 (R u45 Z2355 45) 46),(R u46 (R u45 Z2355 45) 46)⟩,Z3373⟩,⟨⟨Z663,Z4732,Z663,Z663⟩,⟨Z1564,Z5994,Z1564,Z1564⟩,⟨Z2678,(R (R Z7659 u64 64) u128 128),Z2678,Z2678⟩,Z3616⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3879,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z984 4),(R Z4875 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),(R (R Z6855 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R Z2881 u64 64)⟩,⟨⟨Z317,Z4134,Z317,Z317⟩,⟨Z1169,(R Z5220 u91 91),Z1169,Z1169⟩,⟨Z2171,(R (R Z7081 u64 64) u128 128),Z2171,Z2171⟩,(R u57 Z3014 57)⟩,⟨⟨Z518,Z4414,Z518,Z518⟩,⟨Z1366,Z5550,Z1366,Z1366⟩,⟨(R u111 Z2447 111),(R (R Z7376 u64 64) u128 128),(R u111 Z2447 111),(R u111 Z2447 111)⟩,Z3425⟩,⟨⟨(R Z729 u47 47),(R (R Z4756 u78 78) u102 102),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R Z1603 u96 96),(R (R Z6348 u64 64) u128 128),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2721 53),(R (R (R Z7747 u30 30) u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3686⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3984 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1027 53),(R Z4965 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u46 Z1944 46),Z6910,(R u46 Z1944 46),(R u46 Z1944 46)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u4 Z352 4),Z4186,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1211,Z5268,Z1211,Z1211⟩,⟨(R u111 Z2221 111),Z7173,(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨(R u4 Z566 4),(R Z4510 u102 102),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1474,(R Z5668 u102 102),Z1474,Z1474⟩,⟨Z2577,(R (R Z7482 u64 64) u128 128),Z2577,Z2577⟩,Z3495⟩,⟨⟨(R u111 Z749 111),(R Z4782 u78 78),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R u65 Z1694 65),(R (R (R Z6568 u30 30) u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2742 117),(R (R Z7802 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4014 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1097 u30 30),Z5049,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2026,(R (R Z6970 u64 64) u128 128),Z2026,Z2026⟩,(R u121 Z2936 121)⟩,⟨⟨(R u1 Z401 1),Z4258,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1270 121),Z5417,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2268 u48 48) u60 60),(R (R Z7247 u64 64) u128 128),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u45 Z615 45),Z4614,(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5748,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2632,Z7579,Z2632,Z2632⟩,Z3574⟩,⟨⟨Z859,(R (R Z4804 u78 78) u91 91),Z859,Z859⟩,⟨(R Z1764 u102 102),(R (R Z6747 u64 64) u128 128),(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u53 Z2761 53),Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3797,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z885,(R (R Z4812 u78 78) u91 91),Z885,Z885⟩,⟨Z1788,Z6764,Z1788,Z1788⟩,(R u117 Z2783 117)⟩,⟨⟨(R u1 Z176 1),(R Z4029 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1113,Z5071,Z1113,Z1113⟩,⟨(R Z2055 u48 48),(R Z6992 u30 30),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z424 65),Z4290,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1302,(R (R Z5443 u91 91) u102 102),Z1302,Z1302⟩,⟨(R u112 Z2279 112),Z7257,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3331⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4690,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1553,Z5788,Z1553,Z1553⟩,⟨Z2646,(R (R (R Z7596 u30 30) u64 64) u128 128),Z2646,Z2646⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3837,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z964 u91 91),(R (R Z4848 u78 78) u102 102),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1834 4),Z6807,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2834 117)⟩,⟨⟨Z250,Z4066,Z250,Z250⟩,⟨Z1146,Z5138,Z1146,Z1146⟩,⟨Z2136,Z7056,Z2136,Z2136⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z491 u78 78),(R Z4354 u91 91),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1337,(R Z5521 u102 102),Z1337,Z1337⟩,⟨(R u46 Z2366 46),(R (R Z7331 u64 64) u128 128),(R u46 Z2366 46),(R u46 Z2366 46)⟩,Z3384⟩,⟨⟨Z706,(R (R Z4739 u78 78) u102 102),Z706,Z706⟩,⟨Z1570,(R Z6130 u30 30),Z1570,Z1570⟩,⟨(R u124 Z2694 124),(R (R Z7681 u64 64) u128 128),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3884,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),(R Z4897 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R (R Z6883 u64 64) u128 128),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,Z2891⟩,⟨⟨Z330,Z4146,Z330,Z330⟩,⟨Z1179,Z5231,Z1179,Z1179⟩,⟨(R Z2185 u110 110),Z7096,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u121 Z3036 121)⟩,⟨⟨(R Z545 u91 91),(R Z4475 u102 102),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 Z1400 32),Z5579,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u112 Z2498 112),(R (R Z7410 u64 64) u128 128),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3465⟩,⟨⟨(R u111 Z735 111),(R Z4763 u78 78),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨(R u32 Z1623 32),(R Z6410 u30 30),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2728 53),(R (R (R Z7762 u30 30) u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z3992 u78 78) u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1053 117),Z4978,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1998 u47 47),Z6923,(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u68 Z367 68),(R Z4206 u102 102),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1229 u96 96),Z5309,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u111 Z2228 111),(R (R Z7187 u64 64) u128 128),(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z583 68),Z4546,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1485,(R Z5676 u102 102),Z1485,Z1485⟩,⟨Z2585,Z7503,Z2585,Z2585⟩,Z3528⟩,⟨⟨(R u32 Z761 32),(R Z4789 u78 78),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1729,(R (R Z6652 u64 64) u128 128),Z1729,Z1729⟩,⟨(R u117 Z2749 117),Z7821,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3806,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z899,(R Z4817 u78 78),Z899,Z899⟩,⟨Z1813,Z6773,Z1813,Z1813⟩,(R Z2805 u102 102)⟩,⟨⟨(R u65 Z206 65),(R Z4034 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1119,(R Z5100 u91 91),Z1119,Z1119⟩,⟨(R u112 Z2076 112),(R (R (R Z7000 u30 30) u64 64) u128 128),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z431 65),Z4306,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1315,(R (R Z5449 u91 91) u102 102),Z1315,Z1315⟩,⟨(R u124 (R u112 Z2285 112) 124),(R (R Z7286 u64 64) u128 128),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,Z3351⟩,⟨⟨(R Z651 u109 109),Z4704,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u32 Z1557 32),Z5816,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2660,(R Z7633 u30 30),Z2660,Z2660⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z969 u91 91),(R Z4857 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1848 68),Z6823,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2844 117)⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z4098,(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1155,Z5163,Z1155,Z1155⟩,⟨Z2145,(R (R Z7067 u64 64) u128 128),Z2145,Z2145⟩,(R u121 Z2981 121)⟩,⟨⟨Z500,(R Z4368 u91 91),Z500,Z500⟩,⟨Z1346,(R Z5527 u102 102),Z1346,Z1346⟩,⟨(R u112 (R u111 Z2433 111) 112),(R (R Z7352 u64 64) u128 128),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3413⟩,⟨⟨Z711,(R Z4747 u78 78),Z711,Z711⟩,⟨Z1593,Z6174,Z1593,Z1593⟩,⟨(R u124 Z2701 124),(R (R Z7704 u64 64) u128 128),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3973 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),Z4907,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1928,(R (R Z6900 u64 64) u128 128),Z1928,Z1928⟩,(R Z2906 u128 128)⟩,⟨⟨(R u4 Z339 4),Z4165,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1184 32),(R Z5248 u102 102),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2189,(R (R Z7127 u64 64) u128 128),Z2189,Z2189⟩,(R u124 Z3088 124)⟩,⟨⟨(R u4 Z554 4),(R Z4490 u102 102),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u124 Z1436 124),(R Z5653 u102 102),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7433 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3471⟩,⟨⟨(R u111 Z740 111),(R Z4768 u78 78),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z6489 u64 64) u128 128),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u53 Z2735 53),(R (R Z7775 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4002 u78 78) u102 102),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1065 117),(R Z4998 u102 102),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2007,Z6935,Z2007,Z2007⟩,(R (R u57 Z2929 57) u61 61)⟩,⟨⟨(R u68 Z377 68),Z4230,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1233 u96 96),(R Z5354 u102 102),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u111 Z2234 111),Z7194,(R u111 Z2234 111),(R u111 Z2234 111)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u68 Z590 68),Z4567,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1497,(R Z5697 u102 102),Z1497,Z1497⟩,⟨Z2607,(R (R Z7521 u64 64) u128 128),Z2607,Z2607⟩,Z3538⟩,⟨⟨(R u112 Z791 112),(R Z4795 u78 78),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1738,(R (R Z6712 u64 64) u128 128),Z1738,Z1738⟩,(R u53 Z2754 53),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z913,(R Z4825 u78 78),Z913,Z913⟩,⟨Z1817,Z6781,Z1817,Z1817⟩,(R u53 Z2810 53)⟩,⟨⟨(R u65 Z213 65),(R Z4043 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1125,(R Z5127 u102 102),Z1125,Z1125⟩,⟨(R u57 (R u45 Z2089 45) 57),(R (R Z7026 u64 64) u128 128),(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,(R u57 Z2953 57)⟩,⟨⟨Z462,(R Z4326 u91 91),Z462,Z462⟩,⟨Z1325,(R Z5462 u91 91),Z1325,Z1325⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),Z7296,(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,Z3357⟩,⟨⟨Z657,Z4714,Z657,Z657⟩,⟨(R u32 Z1561 32),Z5871,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2666,(R Z7647 u30 30),Z2666,Z2666⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3875,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z978 4),(R Z4867 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),(R Z6841 u30 30),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2859⟩,⟨⟨Z302,Z4126,Z302,Z302⟩,⟨Z1161,Z5192,Z1161,Z1161⟩,⟨(R u46 Z2154 46),(R Z7072 u30 30),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u57 Z3011 57)⟩,⟨⟨Z514,Z4402,Z514,Z514⟩,⟨Z1358,Z5540,Z1358,Z1358⟩,⟨(R u112 (R u111 Z2437 111) 112),(R Z7357 u30 30),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,Z3420⟩,⟨⟨Z719,(R Z4752 u78 78),Z719,Z719⟩,⟨(R (R Z1600 u91 91) u96 96),Z6302,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u124 Z2709 124),(R Z7739 u30 30),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3682⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z3978 u78 78),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u68 Z1015 68),Z4950,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1937,(R Z6907 u30 30),Z1937,Z1937⟩,(R Z2910 u128 128)⟩,⟨⟨(R u4 Z346 4),Z4174,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1197 32),(R Z5257 u102 102),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2215 u47 47),(R (R Z7151 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u4 Z561 4),(R Z4498 u102 102),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5663 u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2560,Z7462,Z2560,Z2560⟩,Z3489⟩,⟨⟨(R u111 Z744 111),(R Z4774 u78 78),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R u1 Z1663 1),(R (R Z6530 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2739 117),(R (R Z7796 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4010 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1082,Z5019,Z1082,Z1082⟩,⟨(R u111 Z2012 111),(R Z6949 u30 30),(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u1 Z389 1),Z4248,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z5376,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2264 u48 48),(R Z7228 u30 30),(R Z2264 u48 48),(R Z2264 u48 48)⟩,(R Z3209 u110 110)⟩,⟨⟨Z602,Z4586,Z602,Z602⟩,⟨Z1533,Z5716,Z1533,Z1533⟩,⟨Z2611,(R (R Z7538 u64 64) u128 128),Z2611,Z2611⟩,Z3566⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4801 u78 78) u91 91) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1761 u102 102),(R (R Z6730 u64 64) u128 128),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u53 Z2758 53),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z935,(R (R Z4843 u78 78) u102 102),Z935,Z935⟩,⟨(R u4 Z1827 4),(R (R Z6792 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2820 53)⟩,⟨⟨Z225,Z4050,Z225,Z225⟩,⟨Z1129,(R Z5133 u102 102),Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z7038,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨Z482,(R Z4336 u91 91),Z482,Z482⟩,⟨Z1330,(R Z5480 u91 91),Z1330,Z1330⟩,⟨(R u46 (R u45 Z2356 45) 46),Z7301,(R u46 (R u45 Z2356 45) 46),(R u46 (R u45 Z2356 45) 46)⟩,Z3375⟩,⟨⟨(R u46 Z665 46),(R Z4733 u78 78),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1565,(R (R Z6028 u64 64) u128 128),Z1565,Z1565⟩,⟨Z2679,Z7661,Z2679,Z2679⟩,Z3617⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3880,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z986 4),(R Z4892 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),(R (R Z6862 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2882⟩,⟨⟨Z321,(R Z4141 u102 102),Z321,Z321⟩,⟨Z1172,(R Z5221 u91 91),Z1172,Z1172⟩,⟨Z2177,Z7084,Z2177,Z2177⟩,(R u57 Z3015 57)⟩,⟨⟨(R Z540 u91 91),Z4416,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1367,Z5555,Z1367,Z1367⟩,⟨(R u111 (R Z2453 u109 109) 111),(R (R Z7382 u64 64) u128 128),(R u111 (R Z2453 u109 109) 111),(R u111 (R Z2453 u109 109) 111)⟩,Z3427⟩,⟨⟨(R Z731 u47 47),(R Z4757 u78 78),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z6362 u30 30),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2722 53),(R Z7748 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3986 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1030 53),Z4968,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1947,(R (R Z6916 u64 64) u128 128),Z1947,Z1947⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z353 4),Z4190,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1212,Z5276,Z1212,Z1212⟩,⟨(R u111 Z2222 111),Z7176,(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R u124 Z3102 124)⟩,⟨⟨(R u68 Z574 68),Z4514,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1475,(R Z5670 u102 102),Z1475,Z1475⟩,⟨Z2580,Z7490,Z2580,Z2580⟩,Z3498⟩,⟨⟨(R u111 Z750 111),(R Z4783 u78 78),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R u65 Z1698 65),(R (R Z6598 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2743 117),Z7806,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4015 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1098 u30 30),Z5052,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2030,(R Z6972 u30 30),Z2030,Z2030⟩,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z415 65),(R Z4266 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),(R Z5420 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2269 112),(R Z7248 u30 30),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨Z620,Z4616,Z620,Z620⟩,⟨(R Z1548 u96 96),Z5752,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2634,Z7580,Z2634,Z2634⟩,Z3575⟩,⟨⟨Z864,(R (R Z4807 u78 78) u91 91),Z864,Z864⟩,⟨Z1765,Z6749,Z1765,Z1765⟩,(R u53 Z2762 53),Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3799,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z887,(R (R Z4814 u78 78) u102 102),Z887,Z887⟩,⟨Z1789,Z6767,Z1789,Z1789⟩,(R u117 Z2784 117)⟩,⟨⟨(R u1 Z180 1),(R Z4030 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1114,Z5072,Z1114,Z1114⟩,⟨(R Z2056 u48 48),(R Z6994 u30 30),(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z427 65),Z4291,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1310 u30 30),(R (R Z5444 u91 91) u102 102),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u124 (R u112 Z2280 112) 124),(R (R Z7264 u64 64) u128 128),(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,Z3337⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4692,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1554 32),Z5809,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2649,Z7597,Z2649,Z2649⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3841,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z966,(R Z4849 u78 78),Z966,Z966⟩,⟨(R u4 Z1836 4),(R (R Z6817 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2835 117)⟩,⟨⟨Z251,(R Z4076 u102 102),Z251,Z251⟩,⟨Z1151,Z5144,Z1151,Z1151⟩,⟨Z2138,(R Z7058 u30 30),Z2138,Z2138⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z492 u78 78),(R Z4362 u91 91),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1338,(R Z5522 u102 102),Z1338,Z1338⟩,⟨(R u46 Z2367 46),(R Z7333 u30 30),(R u46 Z2367 46),(R u46 Z2367 46)⟩,Z3385⟩,⟨⟨Z707,(R Z4740 u78 78),Z707,Z707⟩,⟨Z1571,Z6134,Z1571,Z1571⟩,⟨Z2696,(R (R Z7687 u64 64) u128 128),Z2696,Z2696⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3885,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4899 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z6884,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,Z2897⟩,⟨⟨Z332,Z4149,Z332,Z332⟩,⟨Z1180,Z5233,Z1180,Z1180⟩,⟨Z2186,(R (R Z7106 u64 64) u128 128),Z2186,Z2186⟩,(R u121 Z3039 121)⟩,⟨⟨Z546,(R Z4478 u102 102),Z546,Z546⟩,⟨(R u32 Z1405 32),Z5582,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R u112 (R Z2506 u110 110) 112) u128 128),Z7411,(R (R u112 (R Z2506 u110 110) 112) u128 128),(R (R u112 (R Z2506 u110 110) 112) u128 128)⟩,Z3467⟩,⟨⟨Z736,(R Z4764 u78 78),Z736,Z736⟩,⟨(R u32 (R Z1627 u30 30) 32),Z6416,(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨(R u53 Z2729 53),(R (R (R Z7768 u30 30) u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3994 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1058 117),(R Z4991 u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2001 u47 47),Z6924,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u68 Z371 68),Z4210,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1230 u96 96),Z5312,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2230,Z7190,Z2230,Z2230⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z586 68),Z4548,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1487,(R Z5678 u102 102),Z1487,Z1487⟩,⟨Z2598,(R (R Z7511 u64 64) u128 128),Z2598,Z2598⟩,Z3530⟩,⟨⟨(R u32 Z764 32),(R Z4790 u78 78),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1734,(R (R Z6672 u64 64) u128 128),Z1734,Z1734⟩,⟨(R u117 Z2750 117),(R (R Z7826 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3808,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z903,(R Z4821 u78 78),Z903,Z903⟩,⟨Z1814,(R (R Z6778 u64 64) u128 128),Z1814,Z1814⟩,(R u53 Z2807 53)⟩,⟨⟨(R u65 Z207 65),(R Z4036 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1122,(R Z5103 u102 102),Z1122,Z1122⟩,⟨(R Z2079 u102 102),(R (R Z7008 u64 64) u128 128),(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z2946⟩,⟨⟨Z440,Z4310,Z440,Z440⟩,⟨Z1316,(R (R Z5450 u91 91) u102 102),Z1316,Z1316⟩,⟨(R u124 (R u112 Z2287 112) 124),Z7293,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,Z3352⟩,⟨⟨Z653,Z4706,Z653,Z653⟩,⟨(R u32 Z1558 32),Z5862,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2661,(R (R Z7642 u64 64) u128 128),Z2661,Z2661⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z970,(R Z4858 u78 78),Z970,Z970⟩,⟨(R u68 Z1851 68),(R (R Z6828 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2845 117)⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z4102,(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1156,Z5185,Z1156,Z1156⟩,⟨(R u46 Z2147 46),Z7068,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u121 Z2982 121)⟩,⟨⟨Z503,(R Z4374 u102 102),Z503,Z503⟩,⟨Z1347,(R Z5528 u102 102),Z1347,Z1347⟩,⟨(R u112 (R u111 Z2434 111) 112),(R Z7353 u30 30),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,Z3415⟩,⟨⟨Z713,(R Z4749 u78 78),Z713,Z713⟩,⟨Z1594,(R (R Z6232 u64 64) u128 128),Z1594,Z1594⟩,⟨(R u124 Z2703 124),(R (R Z7711 u64 64) u128 128),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3974 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4909 u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1931,Z6901,Z1931,Z1931⟩,(R Z2907 u128 128)⟩,⟨⟨(R u4 Z340 4),Z4166,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1186,(R Z5249 u102 102),Z1186,Z1186⟩,⟨Z2198,(R Z7132 u30 30),Z2198,Z2198⟩,(R u124 Z3092 124)⟩,⟨⟨(R u4 Z555 4),(R Z4493 u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5654 u102 102),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7443 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3472⟩,⟨⟨(R u111 Z741 111),(R (R Z4769 u78 78) u91 91),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z6490 u64 64) u128 128),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7781 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4004 u78 78) u102 102),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1067 117),(R Z5000 u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u111 Z2008 111),Z6937,(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u68 Z378 68),Z4234,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1234 u96 96),(R Z5359 u102 102),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2235,(R (R Z7201 u64 64) u128 128),Z2235,Z2235⟩,(R Z3206 u128 128)⟩,⟨⟨(R u68 Z592 68),Z4570,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1498,(R Z5701 u102 102),Z1498,Z1498⟩,⟨Z2608,(R Z7522 u30 30),Z2608,Z2608⟩,Z3539⟩,⟨⟨(R u112 Z793 112),(R Z4797 u78 78),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1740,Z6716,Z1740,Z1740⟩,(R u53 Z2755 53),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z914,(R (R Z4838 u78 78) u102 102),Z914,Z914⟩,⟨Z1818,(R Z6783 u30 30),Z1818,Z1818⟩,(R u53 Z2817 53)⟩,⟨⟨(R u65 Z214 65),(R Z4044 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1126,(R Z5128 u102 102),Z1126,Z1126⟩,⟨(R u57 (R u45 Z2095 45) 57),(R (R Z7030 u64 64) u128 128),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,(R u57 Z2954 57)⟩,⟨⟨Z464,(R Z4328 u91 91),Z464,Z464⟩,⟨Z1326,(R Z5467 u91 91),Z1326,Z1326⟩,⟨(R u46 (R u45 Z2353 45) 46),(R Z7297 u30 30),(R u46 (R u45 Z2353 45) 46),(R u46 (R u45 Z2353 45) 46)⟩,Z3359⟩,⟨⟨(R u46 Z659 46),Z4718,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u32 Z1562 32),Z5970,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2667,(R (R (R Z7651 u30 30) u64 64) u128 128),Z2667,Z2667⟩,Z3614⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3876,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z980 4),(R Z4872 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),(R Z6843 u30 30),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2878⟩,⟨⟨Z303,(R Z4129 u91 91),Z303,Z303⟩,⟨Z1162,(R Z5208 u91 91),Z1162,Z1162⟩,⟨Z2160,Z7073,Z2160,Z2160⟩,(R u57 Z3012 57)⟩,⟨⟨Z515,Z4404,Z515,Z515⟩,⟨Z1363,Z5541,Z1363,Z1363⟩,⟨(R u111 Z2445 111),(R (R (R Z7361 u30 30) u64 64) u128 128),(R u111 Z2445 111),(R u111 Z2445 111)⟩,Z3422⟩,⟨⟨Z722,(R (R Z4753 u78 78) u91 91),Z722,Z722⟩,⟨(R (R Z1601 u91 91) u96 96),Z6314,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u124 Z2710 124),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3683⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z3980 u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1016 68),(R Z4952 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u46 Z1939 46),Z6908,(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R Z2911 u128 128)⟩,⟨⟨(R u4 Z347 4),Z4182,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1200 32),Z5258,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2219,(R (R Z7162 u64 64) u128 128),Z2219,Z2219⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R u4 Z563 4),(R Z4505 u102 102),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5666 u102 102),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2575,(R (R Z7467 u64 64) u128 128),Z2575,Z2575⟩,Z3491⟩,⟨⟨(R u111 Z746 111),(R Z4778 u78 78),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R u65 Z1689 65),(R (R Z6532 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2740 117),Z7797,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4012 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1088,Z5027,Z1088,Z1088⟩,⟨(R u111 Z2020 111),(R (R Z6958 u64 64) u128 128),(R u111 Z2020 111),(R u111 Z2020 111)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u1 Z392 1),Z4250,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),Z5388,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2266 u60 60),Z7230,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3211⟩,⟨⟨(R u45 Z603 45),Z4598,(R u45 Z603 45),(R u45 Z603 45)⟩,⟨Z1535,Z5721,Z1535,Z1535⟩,⟨Z2613,Z7576,Z2613,Z2613⟩,Z3568⟩,⟨⟨(R u65 Z849 65),(R (R Z4802 u78 78) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1762,Z6736,Z1762,Z1762⟩,(R u53 Z2759 53),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z938,(R (R Z4844 u78 78) u102 102),Z938,Z938⟩,⟨(R u4 Z1828 4),Z6797,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2821 53)⟩,⟨⟨Z228,Z4054,Z228,Z228⟩,⟨Z1134,(R Z5134 u102 102),Z1134,Z1134⟩,⟨(R u121 Z2123 121),Z7041,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R Z487 u78 78),(R Z4346 u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1331,(R Z5497 u91 91),Z1331,Z1331⟩,⟨(R u46 (R u45 Z2357 45) 46),(R (R Z7306 u64 64) u128 128),(R u46 (R u45 Z2357 45) 46),(R u46 (R u45 Z2357 45) 46)⟩,Z3376⟩,⟨⟨(R u46 Z667 46),(R Z4735 u78 78),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1566,(R (R Z6098 u64 64) u128 128),Z1566,Z1566⟩,⟨(R Z2690 u60 60),(R (R Z7666 u64 64) u128 128),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3619⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3881,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z987 4),(R Z4893 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),(R (R Z6868 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R Z2883 u64 64)⟩,⟨⟨Z327,(R Z4142 u102 102),Z327,Z327⟩,⟨Z1176,(R Z5223 u102 102),Z1176,Z1176⟩,⟨Z2182,Z7086,Z2182,Z2182⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z541,Z4418,Z541,Z541⟩,⟨Z1394,Z5557,Z1394,Z1394⟩,⟨(R u112 (R u111 Z2485 111) 112),(R (R Z7387 u64 64) u128 128),(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,Z3428⟩,⟨⟨Z732,(R Z4758 u78 78),Z732,Z732⟩,⟨(R u32 Z1611 32),(R Z6364 u30 30),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u53 Z2724 53),(R (R (R Z7753 u30 30) u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z3988 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1032 53),Z4969,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1977,Z6917,Z1977,Z1977⟩,(R u57 Z2918 57)⟩,⟨⟨(R u68 Z361 68),(R Z4194 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1215,Z5283,Z1215,Z1215⟩,⟨Z2224,(R Z7178 u30 30),Z2224,Z2224⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨(R u68 Z577 68),Z4520,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1476,(R Z5671 u102 102),Z1476,Z1476⟩,⟨Z2581,Z7492,Z2581,Z2581⟩,Z3501⟩,⟨⟨(R u111 Z751 111),(R (R Z4784 u78 78) u91 91),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨(R u65 Z1700 65),(R (R Z6600 u64 64) u128 128),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2744 117),(R (R Z7807 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4016 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1100 u30 30),Z5056,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2033,Z6973,Z2033,Z2033⟩,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z418 65),Z4270,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R Z5421 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2271 124),(R Z7250 u30 30),(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨Z637,Z4674,Z637,Z637⟩,⟨(R (R Z1549 u78 78) u96 96),Z5760,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2635,Z7586,Z2635,Z2635⟩,Z3577⟩,⟨⟨Z877,(R (R Z4808 u78 78) u91 91),Z877,Z877⟩,⟨Z1770,Z6752,Z1770,Z1770⟩,(R u53 Z2763 53),Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3801,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z888,(R Z4815 u78 78),Z888,Z888⟩,⟨Z1799,(R Z6769 u30 30),Z1799,Z1799⟩,(R u117 Z2786 117)⟩,⟨⟨(R u1 Z186 1),(R Z4032 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1115,(R Z5076 u102 102),Z1115,Z1115⟩,⟨(R u112 Z2064 112),(R Z6995 u30 30),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z428 65),Z4294,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1311 u30 30),(R (R Z5445 u91 91) u102 102),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u124 Z2282 124),(R (R Z7277 u64 64) u128 128),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3339⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4694,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1555 32),Z5810,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2658,(R (R Z7604 u64 64) u128 128),Z2658,Z2658⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z967 u91 91),(R Z4850 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1837 4),Z6820,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2836 117)⟩,⟨⟨(R Z275 u78 78),Z4082,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1153,Z5146,Z1153,Z1153⟩,⟨(R u46 Z2141 46),Z7059,(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R u121 Z2979 121)⟩,⟨⟨Z493,(R Z4364 u91 91),Z493,Z493⟩,⟨Z1339,(R Z5523 u102 102),Z1339,Z1339⟩,⟨(R u46 Z2368 46),Z7335,(R u46 Z2368 46),(R u46 Z2368 46)⟩,Z3386⟩,⟨⟨Z708,(R Z4741 u78 78),Z708,Z708⟩,⟨Z1572,Z6150,Z1572,Z1572⟩,⟨(R u124 Z2697 124),(R Z7688 u30 30),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3886,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4900 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z1919 u102 102) u109 109),Z6885,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,Z2898⟩,⟨⟨Z334,Z4150,Z334,Z334⟩,⟨Z1181,Z5234,Z1181,Z1181⟩,⟨(R Z2187 u110 110),Z7109,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u124 Z3086 124)⟩,⟨⟨(R u4 Z548 4),(R Z4480 u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1418 u60 60),Z5583,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7412,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3469⟩,⟨⟨Z737,(R Z4766 u78 78),Z737,Z737⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z6446 u64 64) u128 128),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u53 Z2731 53),Z7769,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3996 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1062 117),(R Z4992 u102 102),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2003 u47 47),(R (R Z6931 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z372 68),Z4214,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1231,Z5338,Z1231,Z1231⟩,⟨(R u111 Z2232 111),Z7191,(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3158⟩,⟨⟨(R u68 Z587 68),Z4554,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1495,(R Z5679 u102 102),Z1495,Z1495⟩,⟨Z2601,Z7514,Z2601,Z2601⟩,Z3531⟩,⟨⟨(R u32 Z766 32),(R Z4793 u78 78),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1735,(R (R Z6688 u64 64) u128 128),Z1735,Z1735⟩,⟨(R u117 Z2752 117),(R (R Z7836 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3809,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z908,(R Z4822 u78 78),Z908,Z908⟩,⟨Z1815,Z6779,Z1815,Z1815⟩,(R u53 Z2808 53)⟩,⟨⟨(R u65 Z208 65),(R Z4041 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1123,Z5104,Z1123,Z1123⟩,⟨Z2083,(R (R Z7015 u64 64) u128 128),Z2083,Z2083⟩,(R u57 Z2951 57)⟩,⟨⟨Z459,(R Z4314 u91 91),Z459,Z459⟩,⟨Z1317,(R (R Z5452 u91 91) u102 102),Z1317,Z1317⟩,⟨(R u46 (R u45 Z2302 45) 46),Z7294,(R u46 (R u45 Z2302 45) 46),(R u46 (R u45 Z2302 45) 46)⟩,Z3353⟩,⟨⟨Z654,Z4708,Z654,Z654⟩,⟨(R u32 Z1559 32),Z5864,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2663,(R Z7645 u30 30),Z2663,Z2663⟩,Z3595⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨(R u4 Z973 4),(R Z4864 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),(R (R Z6838 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2847 117)⟩,⟨⟨Z281,Z4114,Z281,Z281⟩,⟨Z1157,Z5188,Z1157,Z1157⟩,⟨(R u46 Z2149 46),Z7069,(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z2999⟩,⟨⟨Z505,Z4382,Z505,Z505⟩,⟨Z1349,(R Z5530 u102 102),Z1349,Z1349⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z7355 u30 30),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3417⟩,⟨⟨Z716,(R Z4750 u78 78),Z716,Z716⟩,⟨Z1595,Z6234,Z1595,Z1595⟩,⟨(R u124 Z2706 124),(R (R Z7732 u64 64) u128 128),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3975 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4925 u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u46 Z1933 46),Z6902,(R u46 Z1933 46),(R u46 Z1933 46)⟩,Z2908⟩,⟨⟨(R u4 Z341 4),Z4170,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1191 32),(R Z5253 u102 102),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2210 u47 47),(R (R (R Z7136 u30 30) u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u4 Z557 4),(R Z4494 u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1447,(R Z5661 u102 102),Z1447,Z1447⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z7452 u30 30) u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3475⟩,⟨⟨Z742,(R Z4770 u78 78),Z742,Z742⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z6492 u64 64) u128 128),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u117 Z2737 117),(R (R Z7786 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4006 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1069 117),Z5002,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2009,Z6938,Z2009,Z2009⟩,(R u121 Z2931 121)⟩,⟨⟨(R u68 Z379 68),Z4238,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1235,(R Z5361 u102 102),Z1235,Z1235⟩,⟨Z2239,(R (R Z7214 u64 64) u128 128),Z2239,Z2239⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z595,Z4574,Z595,Z595⟩,⟨Z1499,(R Z5704 u102 102),Z1499,Z1499⟩,⟨Z2609,(R Z7526 u30 30),Z2609,Z2609⟩,Z3540⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4798 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1746,(R Z6721 u30 30),Z1746,Z1746⟩,(R u53 Z2756 53),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z916,(R (R Z4839 u78 78) u102 102),Z916,Z916⟩,⟨(R u4 Z1822 4),Z6784,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2818 53)⟩,⟨⟨(R u65 Z218 65),(R Z4046 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1127,(R Z5129 u102 102),Z1127,Z1127⟩,⟨(R u121 Z2112 121),(R (R Z7036 u64 64) u128 128),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2955 57)⟩,⟨⟨Z466,(R Z4330 u91 91),Z466,Z466⟩,⟨Z1328,(R Z5472 u91 91),Z1328,Z1328⟩,⟨(R u46 (R u45 Z2354 45) 46),Z7298,(R u46 (R u45 Z2354 45) 46),(R u46 (R u45 Z2354 45) 46)⟩,Z3372⟩,⟨⟨(R u46 Z661 46),Z4730,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u32 Z1563 32),Z5981,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2672,Z7652,Z2672,Z2672⟩,Z3615⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3877,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),(R Z4874 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),(R (R (R Z6847 u30 30) u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z2880 u64 64)⟩,⟨⟨Z310,(R Z4130 u91 91),Z310,Z310⟩,⟨Z1163,(R Z5212 u91 91),Z1163,Z1163⟩,⟨Z2164,Z7076,Z2164,Z2164⟩,(R u57 Z3013 57)⟩,⟨⟨Z517,Z4406,Z517,Z517⟩,⟨Z1364,Z5542,Z1364,Z1364⟩,⟨(R u111 Z2446 111),(R (R Z7369 u64 64) u128 128),(R u111 Z2446 111),(R u111 Z2446 111)⟩,Z3424⟩,⟨⟨(R Z728 u47 47),(R Z4754 u78 78),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z6346 u64 64) u128 128),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2715,(R Z7743 u30 30),Z2715,Z2715⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z3982 u78 78),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1023,(R Z4964 u91 91),Z1023,Z1023⟩,⟨(R u46 Z1942 46),Z6909,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u4 Z351 4),Z4185,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1202 32),Z5266,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u111 Z2220 111),(R (R Z7166 u64 64) u128 128),(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R u4 Z564 4),(R Z4506 u102 102),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1473 u61 61),(R Z5667 u102 102),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2576,(R (R Z7473 u64 64) u128 128),Z2576,Z2576⟩,Z3493⟩,⟨⟨(R u111 Z747 111),(R Z4780 u78 78),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R u65 Z1692 65),(R (R (R Z6565 u30 30) u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2741 117),Z7801,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4013 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1095,Z5045,Z1095,Z1095⟩,⟨(R u111 Z2021 111),Z6960,(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u1 Z398 1),(R Z4254 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),Z5410,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2267 u48 48) u60 60),(R (R Z7237 u64 64) u128 128),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R u45 Z609 45),Z4606,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1544,Z5723,Z1544,Z1544⟩,⟨Z2623,(R (R Z7577 u64 64) u128 128),Z2623,Z2623⟩,Z3570⟩,⟨⟨(R u65 Z851 65),(R (R Z4803 u78 78) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1763 u102 102),Z6739,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u53 Z2760 53),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3833,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,(R (R Z4845 u78 78) u102 102),Z940,Z940⟩,⟨(R u4 Z1831 4),(R (R Z6805 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2822 53)⟩,⟨⟨Z248,Z4058,Z248,Z248⟩,⟨Z1135,(R Z5136 u102 102),Z1135,Z1135⟩,⟨(R u121 Z2125 121),(R (R Z7052 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u124 (R u121 Z2975 121) 124)⟩,⟨⟨(R Z488 u78 78),(R Z4350 u91 91),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1335,(R Z5504 u91 91),Z1335,Z1335⟩,⟨(R u46 (R u45 Z2358 45) 46),(R (R Z7319 u64 64) u128 128),(R u46 (R u45 Z2358 45) 46),(R u46 (R u45 Z2358 45) 46)⟩,Z3380⟩,⟨⟨(R u46 Z670 46),(R (R Z4736 u78 78) u91 91),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1568,(R (R Z6100 u64 64) u128 128),Z1568,Z1568⟩,⟨(R Z2692 u60 60),(R (R Z7672 u64 64) u128 128),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3882,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z989 4),(R Z4894 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,(R (R Z6873 u64 64) u128 128),Z1871,Z1871⟩,(R Z2884 u64 64)⟩,⟨⟨Z328,(R Z4143 u102 102),Z328,Z328⟩,⟨Z1177,Z5224,Z1177,Z1177⟩,⟨(R Z2183 u110 110),(R (R Z7094 u64 64) u128 128),(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R Z543 u91 91),(R Z4470 u102 102),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1395 32),Z5558,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u112 (R u111 Z2487 111) 112),(R (R Z7391 u64 64) u128 128),(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,Z3441⟩,⟨⟨Z733,(R Z4759 u78 78),Z733,Z733⟩,⟨(R u32 Z1612 32),(R (R Z6398 u64 64) u128 128),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u53 Z2725 53),(R Z7754 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z3990 u78 78) u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1033 53),Z4975,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1981,Z6920,Z1981,Z1981⟩,(R u57 Z2920 57)⟩,⟨⟨(R u68 Z365 68),(R Z4196 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1218,Z5284,Z1218,Z1218⟩,⟨Z2225,Z7179,Z2225,Z2225⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨(R u68 Z580 68),Z4530,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1479,(R Z5674 u102 102),Z1479,Z1479⟩,⟨Z2582,Z7495,Z2582,Z2582⟩,Z3503⟩,⟨⟨Z752,(R (R Z4787 u78 78) u102 102),Z752,Z752⟩,⟨Z1712,(R (R Z6626 u64 64) u128 128),Z1712,Z1712⟩,⟨(R u117 Z2745 117),(R (R Z7811 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4025 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1102 u30 30),(R Z5061 u102 102),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2046,(R (R Z6981 u64 64) u128 128),Z2046,Z2046⟩,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z421 65),Z4274,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R Z5429 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u124 (R u112 Z2274 112) 124),(R Z7251 u30 30),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨Z639,Z4678,Z639,Z639⟩,⟨(R (R Z1550 u78 78) u96 96),Z5777,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2639,(R (R Z7587 u64 64) u128 128),Z2639,Z2639⟩,Z3579⟩,⟨⟨Z879,(R (R Z4809 u78 78) u91 91),Z879,Z879⟩,⟨Z1782,(R Z6754 u30 30),Z1782,Z1782⟩,(R u117 Z2780 117),Z3792⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24377 ok24377)
