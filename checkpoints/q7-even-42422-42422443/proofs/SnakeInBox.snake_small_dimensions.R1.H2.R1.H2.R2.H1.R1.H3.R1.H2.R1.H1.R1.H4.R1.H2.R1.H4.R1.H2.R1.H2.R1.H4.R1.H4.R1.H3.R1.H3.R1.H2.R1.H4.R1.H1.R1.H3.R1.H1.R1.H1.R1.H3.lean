import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s28559 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506533) (lf 90117) (lf 90117)) (node (lf 12416524455) (lf 119861129461846) (lf 12416524455) (lf 12416524455)) (node (lf 15638077641) (lf 1080983764853358682) (lf 15638077641) (lf 15638077641)) (node (lf 16980484269) (lf 1153029266276384782) (lf 16980484269) (lf 16980484269))) (node (node (lf 1646745) (lf 15436144742) (lf 1646745) (lf 1646745)) (node (lf 96218744414351) (lf 8855446056262632734764) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948497) (lf 1022425976594284558) (lf 16174948497) (lf 16174948497)) (node (lf 2056403) (lf 1153009475872096282) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 1135019265344110668) (lf 1812127763) (lf 1812127763)) (node (lf 1098979476296319124) (lf 9371909858729212428340) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956382669815962) (lf 1022425978070679588) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881521099197104318) (lf 8560081975002093977638) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 87971266199692) (lf 1144052852877934716) (lf 87971266199692) (lf 87971266199692)) (node (lf 12819308721) (lf 9298140910026889052236) (lf 12819308721) (lf 12819308721)) (node (lf 131407277777063) (lf 1022439174492110918) (lf 131407277777063) (lf 131407277777063)) (node (lf 3326247) (lf 140752387293244) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335431) (lf 3391859) (lf 1335431) (lf 1335431)) (node (lf 12550774955) (lf 131956428636256) (lf 12550774955) (lf 12550774955)) (node (lf 44535388921925) (lf 9298194964217533874272) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911023) (lf 8560009907512451268628) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624270987) (lf 94566926155820) (lf 13624270987) (lf 13624270987)) (node (lf 11216124826914660876304) (lf 810743598491795502) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134419) (lf 1022439171136667668) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 7231916398394055458848) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268876947) (lf 139646903238740) (lf 10268876947) (lf 10268876947)) (node (lf 855785096216887446) (lf 1135006070466347060) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 69825364451415) (lf 124806381404208) (lf 69825364451415) (lf 69825364451415)) (node (lf 3383707) (lf 1153049059096592422) (lf 3383707) (lf 3383707))) (node (node (lf 1843361) (lf 11677630510) (lf 1843361) (lf 1843361)) (node (lf 1597507) (lf 1135019264605880396) (lf 1597507) (lf 1597507)) (node (lf 66527500738633) (lf 6493893502061884063756) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277113) (lf 1153049061109858372) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1613957) (lf 3473789) (lf 1613957) (lf 1613957)) (node (lf 97318390292645) (lf 17046683768) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027697804) (lf 9372081023002843512934) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 141303419347177) (lf 8560117993903508357140) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7527046280383705464964) (lf 837768495663366196) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 8855446057362144362542) (lf 1466419) (lf 1466419)) (node (lf 122610110881991) (lf 1044959918186889238) (lf 122610110881991) (lf 122610110881991)) (node (lf 1693419988264583272) (lf 7674737335355692335136) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3825410071) (lf 119855828107354) (lf 3825410071) (lf 3825410071)) (node (lf 12416622745) (lf 963872582892437562) (lf 12416622745) (lf 12416622745)) (node (lf 123710025179345) (lf 107758783856700) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260687) (lf 8560226095687728234544) (lf 3260687) (lf 3260687))) (node (node (lf 99517413531813) (lf 12080578612) (lf 99517413531813) (lf 99517413531813)) (node (lf 918844288368394372) (lf 1144037459110920276) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811083) (lf 1153022669072302092) (lf 811083) (lf 811083)) (lf 3293509))) (node (node (node (lf 335897) (lf 13691297868) (lf 335897) (lf 335897)) (node (lf 26941189316623) (lf 9371864818334892130348) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071971074081079438) (lf 1022425976460066828) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 974965) (lf 7674566193072293806102) (lf 974965) (lf 974965))) (node (node (lf 5436088337) (lf 102263507845178) (lf 5436088337) (lf 5436088337)) (node (lf 31339638579221) (lf 918833285667848244) (lf 31339638579221) (lf 31339638579221)) (node (lf 1008925627905540248) (lf 124805307662368) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1153060609606975724) (lf 7674674287159932289060) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1270046982567772170) (lf 131950455947364) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 68723570860085) (lf 1144016568390189114) (lf 68723570860085) (lf 68723570860085)) (node (lf 843875) (lf 17181925436) (lf 843875) (lf 843875)) (node (lf 3244315) (lf 999917876880851000) (lf 3244315) (lf 3244315))) (node (node (lf 15503515811) (lf 119860458373196) (lf 15503515811) (lf 15503515811)) (node (lf 8486466154191170060422) (lf 981902373222563926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1663147) (lf 6493974567954688507918) (lf 1663147) (lf 1663147)) (lf 3424599)))) (node (node (node (node (lf 548871) (lf 3424615) (lf 548871) (lf 548871)) (node (lf 15637749925) (lf 14362280022) (lf 15637749925) (lf 15637749925)) (node (lf 6107521091) (lf 8855473103149164445786) (lf 6107521091) (lf 6107521091)) (node (lf 7584211047) (lf 999917874062278670) (lf 7584211047) (lf 7584211047))) (node (node (lf 1006739467) (lf 1106040) (lf 1006739467) (lf 1006739467)) (node (lf 7010555477762724118670) (lf 1080958476085919788) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085556881) (lf 1022399588717477908) (lf 123709085556881) (lf 123709085556881)) (node (lf 1728691) (lf 140747823611930) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 119855827861588) (lf 12013707411) (lf 12013707411)) (node (lf 12416606359) (lf 8855446060660679245876) (lf 12416606359) (lf 12416606359)) (node (lf 6107603021) (lf 1044959919126413348) (lf 6107603021) (lf 6107603021)) (node (lf 17249067233) (lf 1153022670817132582) (lf 17249067233) (lf 17249067233))) (node (node (lf 10738630796) (lf 112161729380396) (lf 10738630796) (lf 10738630796)) (node (lf 17248542897) (lf 9371954907919625748556) (lf 17248542897) (lf 17248542897)) (node (lf 8781695141208057757862) (lf 1130525566220091472) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457327) (lf 972891881472655422) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 11745452171) (lf 15435874404) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 126451891093604) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 7231862348601457147924) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 94566926450732) (lf 1155085) (lf 1155085)) (node (lf 11879702697) (lf 9371864819434403758126) (lf 11879702697) (lf 11879702697)) (node (lf 46734814781461) (lf 1022407285433204758) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523817079) (lf 1153018272367902752) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237015) (lf 117656670470230) (lf 1237015) (lf 1237015)) (node (lf 1107989974287171734) (lf 8043699252721969889338) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 15101321431) (lf 124809066709040) (lf 15101321431) (lf 15101321431)) (node (lf 3260681) (lf 1153022671488221232) (lf 3260681) (lf 3260681))) (node (node (lf 11208532131) (lf 11677761582) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 1144031961552699476) (lf 14161584323) (lf 14161584323)) (node (lf 132506789404873) (lf 1153003977374351372) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440955) (lf 1044953874094161990) (lf 3440955) (lf 3440955)))) (node (node (node (lf 319495) (lf 3408255) (lf 319495) (lf 319495)) (node (lf 130304007577765) (lf 7527082324569524437036) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027415695) (lf 1022395190134030348) (lf 14027415695) (lf 14027415695)) (node (lf 141303419347121) (lf 118757188403220) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1215997189231337478) (lf 981883683739484212) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 1482931) (lf 8855473078959908634670) (lf 1482931) (lf 1482931)) (node (lf 119311441649815) (lf 84669039607834) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693419988130267192) (lf 1153035864554209312) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 10268893333) (lf 123154228609120) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665770) (lf 981886980059775034) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123710025113761) (lf 114355853721660) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195157) (lf 1153043562209460272) (lf 3195157) (lf 3195157))) (node (node (lf 810742502000967812) (lf 12482936890) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630279) (lf 138546787418196) (lf 1630279) (lf 1630279)) (node (lf 1941731) (lf 1153029266142167052) (lf 1941731) (lf 1941731)) (lf 3227975))) (node (node (node (lf 1187975) (lf 1106004) (lf 1187975) (lf 1187975)) (node (lf 91277957943850287122169870) (lf 94566053740588) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 1044959917515800588) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 1153011674626949142) (lf 811091) (lf 811091))) (node (node (lf 11879456911) (lf 981896878013235276) (lf 11879456911) (lf 11879456911)) (node (lf 31339638464533) (lf 9371864822732938641460) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159866572952) (lf 1130517866417356832) (lf 123159866572952) (lf 123159866572952)) (node (lf 2089087) (lf 118758262145060) (lf 2089087) (lf 2089087))) (node (node (lf 12550627475) (lf 1080990363332509798) (lf 12550627475) (lf 12550627475)) (node (lf 1423205656064065580) (lf 112156897607756) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1859779) (lf 118760007295038) (lf 1859779) (lf 1859779)) (node (lf 3244321) (lf 1153049060304551992) (lf 3244321) (lf 3244321))) (node (node (lf 2751782949) (lf 13691191372) (lf 2751782949) (lf 2751782949)) (node (lf 7047028807) (lf 1080981565830103126) (lf 7047028807) (lf 7047028807)) (node (lf 8389533805) (lf 1153011674090078222) (lf 8389533805) (lf 8389533805)) (lf 3162463)))) (node (node (node (node (lf 286739) (lf 3457387) (lf 286739) (lf 286739)) (node (lf 8560118009301034123428) (lf 14630551642) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698520779) (lf 9372026973210245202010) (lf 14698520779) (lf 14698520779)) (node (lf 7449927727) (lf 972859992816402452) (lf 7449927727) (lf 7449927727))) (node (node (lf 2885902347) (lf 16912539772) (lf 2885902347) (lf 2885902347)) (node (lf 8781505959783715618958) (lf 1035922480349102124) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8855446076609772716176) (lf 1022413882368851988) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8121131109) (lf 738678303845810208) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161207443) (lf 9060515924) (lf 14161207443) (lf 14161207443)) (node (lf 16577405079) (lf 98964100382772) (lf 16577405079) (lf 16577405079)) (node (lf 8389402709) (lf 1022425978204897318) (lf 8389402709) (lf 8389402709)) (node (lf 17248952545) (lf 1153029267886997542) (lf 17248952545) (lf 17248952545))) (node (node (lf 158336117121048) (lf 123156845821996) (lf 158336117121048) (lf 158336117121048)) (node (lf 17248493729) (lf 1135019264605716556) (lf 17248493729) (lf 17248493729)) (node (lf 62129454243941) (lf 124809469689950) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309873) (lf 1153043563148984382) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 131956831289446) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 1144046255204073572) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488510992432) (lf 1153012774004375572) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9887797121270128132100) (lf 837765197128482862) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 132503030849681) (lf 95665565368366) (lf 132503030849681) (lf 132503030849681)) (node (lf 52232641470535) (lf 82470016352278) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523800663) (lf 1153022670414479392) (lf 8523800663) (lf 8523800663))) (node (node (lf 1252047976952643590) (lf 1008926172358901850) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1405154423310975000) (lf 9371864826031473524794) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 17114587351) (lf 101161714024504) (lf 17114587351) (lf 17114587351)) (node (lf 3195149) (lf 1153025970023153712) (lf 3195149) (lf 3195149))) (node (node (lf 8338730055520019054755) (lf 102266661453876) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 1080983764853276756) (lf 1613893) (lf 1613893)) (node (lf 128108541313192) (lf 8560009903114404757516) (lf 128108541313192) (lf 128108541313192)) (node (lf 3244349) (lf 140751985573968) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1368199) (lf 11543814188) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907620) (lf 810742498980167724) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966988943) (lf 1022405085738827788) (lf 14966988943) (lf 14966988943)) (node (lf 132506789224625) (lf 1153025968144105492) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1140973581) (lf 1080962875541815348) (lf 1140973581) (lf 1140973581)) (node (lf 1532083) (lf 9372080992216517935150) (lf 1532083) (lf 1532083)) (node (lf 8191327264458147414166) (lf 1022431474957811738) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007675) (lf 1153049058693939232) (lf 1007675) (lf 1007675))) (node (node (lf 10805780629) (lf 1080987063388209157) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124557991190806554) (lf 1008908577824047162) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 141302345375905) (lf 15235481660) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162391) (lf 140749836877880) (lf 3162391) (lf 3162391))) (node (node (lf 88859811084653856798556166) (lf 12483067962) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504384708614) (lf 1135033558256894036) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1958115) (lf 1044953870201847820) (lf 1958115) (lf 1958115)) (lf 3178833))) (node (node (node (lf 1187973) (lf 14630821978) (lf 1187973) (lf 1187973)) (node (lf 97318524510351) (lf 8265105209906579554348) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396716465226405969936) (lf 1022399588314824718) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2007267) (lf 1153022669743390742) (lf 2007267) (lf 2007267))) (node (node (lf 14026940557) (lf 112159246549068) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740197) (lf 1035926877187506228) (lf 101716973740197) (lf 101716973740197)) (node (lf 50033349713947) (lf 1044959918857977888) (lf 50033349713947) (lf 50033349713947)) (node (lf 14093884496544902529086) (lf 972885282657959972) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14698373275) (lf 1135033558995271782) (lf 14698373275) (lf 14698373275)) (node (lf 12819325103) (lf 1135019264605585484) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280644) (lf 1044959920871243838) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195173) (lf 1044942872669356092) (lf 3195173) (lf 3195173))) (node (node (lf 3288670245) (lf 14630469716) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 9372026971011221946454) (lf 13490512069) (lf 13490512069)) (node (lf 7315693645) (lf 972874286065123342) (lf 7315693645) (lf 7315693645)) (lf 3342687)))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 1335429) (lf 1335429)) (node (lf 3959808043) (lf 138553095848026) (lf 3959808043) (lf 3959808043)) (node (lf 1663115) (lf 1035951066443448416) (lf 1663115) (lf 1663115)) (node (lf 1974511) (lf 6493974571253223391252) (lf 1974511) (lf 1974511))) (node (node (lf 11476770955) (lf 810742499852582956) (lf 11476770955) (lf 11476770955)) (node (lf 11215841098488869093392) (lf 1135001672419835948) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107619411) (lf 1022424877485293588) (lf 6107619411) (lf 6107619411)) (node (lf 8389566549) (lf 1153011675298037792) (lf 8389566549) (lf 8389566549))) (node (node (lf 1220629) (lf 131950455947348) (lf 1220629) (lf 1220629)) (node (lf 12819161239) (lf 9371981916323250487348) (lf 12819161239) (lf 12819161239)) (node (lf 1826911) (lf 1044959919260631078) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 1153035864956862502) (lf 3227907) (lf 3227907))) (node (node (lf 1319065) (lf 138550008840236) (lf 1319065) (lf 1319065)) (node (lf 140750240546976) (lf 9298194953222417596492) (lf 140750240546976) (lf 140750240546976)) (node (lf 62129454243881) (lf 1044959923018727518) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522869) (lf 1153035866970128452) (lf 3522869) (lf 3522869)))) (node (node (node (lf 565253) (lf 3375485) (lf 565253) (lf 565253)) (node (lf 33538124849165) (lf 16107110512) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886822541) (lf 9298240003512342544486) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303419363561) (lf 972874286467776532) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 112711552835723) (lf 95666438078510) (lf 112711552835723) (lf 112711552835723)) (node (lf 132503030833297) (lf 963865985822670894) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104419007622332438) (lf 1022431474689376278) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2089207) (lf 1153025968949411872) (lf 2089207) (lf 2089207))) (node (node (lf 963853893275631750) (lf 1080983766262743130) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416622745) (lf 1080966172667183162) (lf 12416622745) (lf 12416622745)) (node (lf 6510338081) (lf 1130517868027969592) (lf 6510338081) (lf 6510338081)) (node (lf 3326221) (lf 1153029268558086192) (lf 3326221) (lf 3326221))) (node (node (lf 88255274378863047984037892) (lf 119858847760436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926090784102505085681668) (lf 123152013983828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 892971) (lf 1153012773467504652) (lf 892971) (lf 892971)) (node (lf 3178821) (lf 140753059381352) (lf 3178821) (lf 3178821)))) (node (node (node (lf 204805) (lf 12080685108) (lf 204805) (lf 204805)) (node (lf 1062946280693858444) (lf 9371783753541599313964) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845511) (lf 1022418279878557708) (lf 16040845511) (lf 16040845511)) (node (lf 8892402629997261095088) (lf 1153049057888632852) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214731789) (lf 918836587491065914) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 837768493448773684) (lf 12550824083) (lf 12550824083)) (node (lf 9076798001593970114710) (lf 1022408385615937568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056379) (lf 792723698397610020) (lf 2056379) (lf 2056379))) (node (node (lf 14563942553) (lf 1135030260460388448) (lf 14563942553) (lf 14563942553)) (node (lf 1126004372998013082) (lf 1144016568390025274) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9445746397715736690848) (lf 127550328954940) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3293463) (lf 972886383511781432) (lf 3293463) (lf 3293463))) (node (node (lf 11745435815) (lf 138550948364346) (lf 11745435815) (lf 11745435815)) (node (lf 14430036163) (lf 1144046255204073556) (lf 14430036163) (lf 14430036163)) (node (lf 1859787) (lf 5903633721598635327502) (lf 1859787) (lf 1859787)) (lf 3342673))) (node (node (node (lf 1253521) (lf 15033491552) (lf 1253521) (lf 1253521)) (node (lf 105015240155279) (lf 8855419034664868462636) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174948557) (lf 1022413881966198798) (lf 16174948557) (lf 16174948557)) (node (lf 2023651) (lf 1153030366324899862) (lf 2023651) (lf 2023651))) (node (node (lf 7674638256168252850316) (lf 1080976069681348684) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702591025301) (lf 1144013269855010868) (lf 134702591025301) (lf 134702591025301)) (node (lf 1126021967331868874) (lf 1022418281489170468) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141304358887647) (lf 999917875538673700) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10805797005) (lf 1144046255808168048) (lf 10805797005) (lf 10805797005)) (node (lf 17114325167) (lf 981896875664425036) (lf 17114325167) (lf 17114325167)) (node (lf 57731273252903) (lf 1022439174357893188) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211559) (lf 140751447654460) (lf 3211559) (lf 3211559))) (node (node (lf 7046832169) (lf 16107044948) (lf 7046832169) (lf 7046832169)) (node (lf 14027399365) (lf 8486511200076538052698) (lf 14027399365) (lf 14027399365)) (node (lf 16980517101) (lf 140747018305550) (lf 16980517101) (lf 16980517101)) (lf 3375461))))) (node (node (node (node (node (lf 155653) (lf 3539301) (lf 155653) (lf 155653)) (node (lf 15637749927) (lf 123159664394326) (lf 15637749927) (lf 15637749927)) (node (lf 15638143177) (lf 119854821310554) (lf 15638143177) (lf 15638143177)) (node (lf 15906480301) (lf 8560181040999756775438) (lf 15906480301) (lf 15906480301))) (node (node (lf 1646761) (lf 16107217008) (lf 1646761) (lf 1646761)) (node (lf 105015105904783) (lf 9298167914032467279916) (lf 105015105904783) (lf 105015105904783)) (node (lf 123709085556937) (lf 1022431474152505358) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056371) (lf 1153011674895384602) (lf 2056371) (lf 2056371))) (node (node (lf 3422740499) (lf 1144026464464650316) (lf 3422740499) (lf 3422740499)) (node (lf 9002839869819446395028) (lf 8265123228703135580212) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510305365) (lf 1022431475628900388) (lf 6510305365) (lf 6510305365)) (node (lf 9408965512754617893054) (lf 1153018272770555942) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10738679956) (lf 95669054717996) (lf 10738679956) (lf 10738679956)) (node (lf 12819308705) (lf 9371927886321861476428) (lf 12819308705) (lf 12819308705)) (node (lf 128108608413863) (lf 1044959921408114758) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440941) (lf 140753058463804) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597575) (lf 3424627) (lf 1597575) (lf 1597575)) (node (lf 11611234443) (lf 15033368672) (lf 11611234443) (lf 11611234443)) (node (lf 5167996997) (lf 9371981940512506298464) (lf 5167996997) (lf 5167996997)) (node (lf 2089199) (lf 1153009475469443092) (lf 2089199) (lf 2089199))) (node (node (lf 11476885643) (lf 981879285692973100) (lf 11476885643) (lf 11476885643)) (node (lf 97318524526761) (lf 8043699246124900122670) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698569923) (lf 1130525562193559572) (lf 14698569923) (lf 14698569923)) (node (lf 16980549813) (lf 7674638256163890004000) (lf 16980549813) (lf 16980549813))) (node (node (lf 12147925139) (lf 139646433132551) (lf 12147925139) (lf 12147925139)) (node (lf 1107989974287270054) (lf 1144013269855305780) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1576312652513886294) (lf 1022424879364341808) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3178761) (lf 828759092486406192) (lf 3178761) (lf 3178761))) (node (node (lf 15100813465) (lf 117659421818926) (lf 15100813465) (lf 15100813465)) (node (lf 4765294659) (lf 1144026463994839116) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738601) (lf 1152999579327774732) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309881) (lf 972891882009526342) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (node (lf 97318390292621) (lf 139654889193596) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062962225558880396) (lf 1144052852273938552) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057856721) (lf 1153022669609173012) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1171471) (lf 918833288956182580) (lf 1171471) (lf 1171471)) (node (lf 3959857203) (lf 1035923578652753966) (lf 3959857203) (lf 3959857203)) (node (lf 135804653084887) (lf 1022407285701640218) (lf 135804653084887) (lf 135804653084887)) (node (lf 13872496543863466164280) (lf 1153030366995988512) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214797333) (lf 1135026961925505114) (lf 2214797333) (lf 2214797333)) (node (lf 1531963) (lf 9298122885732774887482) (lf 1531963) (lf 1531963)) (node (lf 141302345490649) (lf 124807723647036) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293455) (lf 1153035865627951152) (lf 3293455) (lf 3293455))) (node (node (lf 6641602578041397330052) (lf 138550545711156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 109964384813188) (lf 126450683117652) (lf 109964384813188) (lf 109964384813188)) (node (lf 614443) (lf 140746884087820) (lf 614443) (lf 614443)) (lf 3342661))) (node (node (node (lf 598041) (lf 13691314252) (lf 598041) (lf 598041)) (node (lf 34637904994319) (lf 981879282807242796) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071978771065159822) (lf 1022431474018287628) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 958515) (lf 972865490508840982) (lf 958515) (lf 958515))) (node (node (lf 5436219409) (lf 1144016568860000314) (lf 5436219409) (lf 5436219409)) (node (lf 29140480991253) (lf 8265060178308352278580) (lf 29140480991253) (lf 29140480991253)) (node (lf 123159866687640) (lf 1022424878290599968) (lf 123159866687640) (lf 123159866687640)) (node (lf 140754468946164) (lf 1153022670682914852) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1270064574753816586) (lf 8926462052) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 68723570860077) (lf 9372080998813587701818) (lf 68723570860077) (lf 68723570860077)) (node (lf 811075) (lf 1022424880303865918) (lf 811075) (lf 811075)) (node (lf 3277083) (lf 1044953873154637880) (lf 3277083) (lf 3277083))) (node (node (lf 15503581351) (lf 123158993305676) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 9371927891819419615318) (lf 1646665) (lf 1646665)) (node (lf 9224444023323630321834) (lf 7674566188674247294990) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3391835)))) (node (node (node (node (lf 155659) (lf 3457383) (lf 155659) (lf 155659)) (node (lf 12416589993) (lf 138552827412566) (lf 12416589993) (lf 12416589993)) (node (lf 6107521035) (lf 1035947769116541018) (lf 6107521035) (lf 6107521035)) (node (lf 8523751535) (lf 1044953870336065550) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812045835) (lf 16912449541) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959783715651750) (lf 94566053871660) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178579089) (lf 1022405086275698708) (lf 132505178579089) (lf 132505178579089)) (node (lf 9224480056518695862450) (lf 1153025968546758682) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161191059) (lf 123154228576340) (lf 14161191059) (lf 14161191059)) (node (lf 12819308711) (lf 9371954894725486215220) (lf 12819308711) (lf 12819308711)) (node (lf 8389353557) (lf 1022413883576811558) (lf 8389353557) (lf 8389353557)) (node (lf 141304224686305) (lf 140748628918310) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1318945) (lf 11543412780) (lf 1318945) (lf 1318945)) (node (lf 17248542881) (lf 1035940071327170636) (lf 17248542881) (lf 17248542881)) (node (lf 9076843046387410583718) (lf 1044959922079203408) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178801) (lf 1153035866567475262) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (node (lf 12550758563) (lf 983140) (lf 12550758563) (lf 12550758563)) (node (lf 5436448781) (lf 1135033558256894052) (lf 5436448781) (lf 5436448781)) (node (lf 62129722499121) (lf 7674584206371291693076) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9887652990688889487364) (lf 1135001673023848492) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 132503030849705) (lf 981880382318870574) (lf 132503030849705) (lf 132503030849705)) (node (lf 5704818709) (lf 1022408384944848918) (lf 5704818709) (lf 5704818709)) (node (lf 8121147495) (lf 828750296393383968) (lf 8121147495) (lf 8121147495))) (node (node (lf 1252013892092182534) (lf 117656804687958) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1107989973884518550) (lf 8265060181606887161914) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 17114603743) (lf 1022439173015715888) (lf 17114603743) (lf 17114603743)) (node (lf 3293449) (lf 118759067451440) (lf 3293449) (lf 3293449))) (node (node (lf 11476967587) (lf 126455514972206) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 1008926169741606996) (lf 14161600707) (lf 14161600707)) (node (lf 131957033582792) (lf 1153006176397639692) (lf 131957033582792) (lf 131957033582792)) (node (lf 3473723) (lf 140751985492038) (lf 3473723) (lf 3473723)))) (node (node (node (lf 581639) (lf 3441023) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 810742496564248620) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966988999) (lf 1022398488668962828) (lf 14966988999) (lf 14966988999)) (node (lf 132507057660081) (lf 999880487445430292) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11745239183) (lf 1008905281503756340) (lf 11745239183) (lf 11745239183)) (node (lf 12550840499) (lf 9371981913024715604014) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631447) (lf 1022421579353014298) (lf 122609976631447) (lf 122609976631447)) (node (lf 1024123) (lf 999917875270238240) (lf 1024123) (lf 1024123))) (node (node (lf 10805780631) (lf 123154362826848) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550665754) (lf 8855419042361449857082) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345441489) (lf 124808529051708) (lf 141302345441489) (lf 141302345441489)) (node (lf 3277077) (lf 1153049059767681072) (lf 3277077) (lf 3277077))) (node (node (lf 810742502202318980) (lf 117660227125306) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12027664485213765386246) (lf 139646433263700) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 2056429) (lf 972886380558991372) (lf 2056429) (lf 2056429)) (lf 3260743))) (node (node (node (lf 1253511) (lf 14362386518) (lf 1253511) (lf 1253511)) (node (lf 91277957943849737030778894) (lf 1135001672419541036) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192781) (lf 140752723214348) (lf 62128917192781) (lf 62128917192781)) (node (lf 111830139851395718072385586) (lf 1153012774138593302) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940559) (lf 1008918475643289676) (lf 14026940559) (lf 14026940559)) (node (lf 33538661720085) (lf 981883680853753908) (lf 33538661720085) (lf 33538661720085)) (node (lf 1794139) (lf 124809066577952) (lf 1794139) (lf 1794139)) (node (lf 69826975096895) (lf 140748494700580) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14698111123) (lf 1080990363466727526) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 1035940071327039564) (lf 1564735) (lf 1564735)) (node (lf 1859747) (lf 124809066823742) (lf 1859747) (lf 1859747)) (node (lf 3277089) (lf 118760006991932) (lf 3277089) (lf 3277089))) (node (node (lf 3288670247) (lf 138552156323916) (lf 3288670247) (lf 3288670247)) (node (lf 5436416069) (lf 1135024762163855446) (lf 5436416069) (lf 5436416069)) (node (lf 7584194637) (lf 7305658328797149446158) (lf 7584194637) (lf 7584194637)) (lf 3244383)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 126458467762266) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 1135026961187274842) (lf 13758980235) (lf 13758980235)) (node (lf 8523735087) (lf 1153003977911222292) (lf 8523735087) (lf 8523735087))) (node (node (lf 5033385995) (lf 17046741118) (lf 5033385995) (lf 5033385995)) (node (lf 8781505959233624260750) (lf 9371981911925203976236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 1022418280415428628) (lf 1728595) (lf 1728595)) (node (lf 8121131093) (lf 7231862355198526914592) (lf 8121131093) (lf 8121131093))) (node (node (lf 12013756563) (lf 126452763508820) (lf 12013756563) (lf 12013756563)) (node (lf 12819259559) (lf 1144013269855141940) (lf 12819259559) (lf 12819259559)) (node (lf 8389402701) (lf 1022431475763118118) (lf 8389402701) (lf 8389402701)) (node (lf 1157564759124345056) (lf 972886382303821862) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 158336117121040) (lf 11543543852) (lf 158336117121040) (lf 158336117121040)) (node (lf 17248428193) (lf 1144026463994675276) (lf 17248428193) (lf 17248428193)) (node (lf 66527500755045) (lf 138003609223262) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375413) (lf 7674737355146901635140) (lf 3375413) (lf 3375413)))) (node (node (node (lf 106501) (lf 3473785) (lf 106501) (lf 106501)) (node (lf 33538393350181) (lf 15436021862) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306155323589) (lf 138546787582052) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312605488510795824) (lf 6789194534027151147028) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9887797121270329483268) (lf 95666437783598) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11879686313) (lf 1135002771931168814) (lf 11879686313) (lf 11879686313)) (node (lf 52232641372183) (lf 124804636573718) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 118757993709600) (lf 7986798679) (lf 7986798679))) (node (node (lf 118207768879251) (lf 119855693725786) (lf 118207768879251) (lf 118207768879251)) (node (lf 1405189058262794264) (lf 981886979388637242) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1144037465621479638) (lf 124806918275128) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3244301) (lf 7305793455477668479024) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 112162266251316) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 119854821228628) (lf 55530505183301) (lf 55530505183301)) (node (lf 1080992019110232232) (lf 1153009474932572172) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3277117) (lf 1153049061915164752) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1630343) (lf 11543830572) (lf 1630343) (lf 1630343)) (node (lf 8707655931444491223180) (lf 9371756731943835041836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040730767) (lf 1022407284762116108) (lf 16040730767) (lf 16040730767)) (node (lf 141303419117745) (lf 7674728321559367811092) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2214731791) (lf 98964972961844) (lf 2214731791) (lf 2214731791)) (node (lf 1466531) (lf 7527109350565335220276) (lf 1466531) (lf 1466531)) (node (lf 9076798002144061571222) (lf 138003206062106) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072827) (lf 972868789983297572) (lf 2072827) (lf 2072827))) (node (node (lf 12416393365) (lf 1080987064797626464) (lf 12416393365) (lf 12416393365)) (node (lf 105015911211163) (lf 1035930175722520634) (lf 105015911211163) (lf 105015911211163)) (node (lf 1013431976446263456) (lf 16846094396) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211543) (lf 1153025970560024632) (lf 3211543) (lf 3211543))) (node (node (lf 10847144904496058220550) (lf 126456320278586) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14430052551) (lf 1144040757645852756) (lf 14430052551) (lf 14430052551)) (node (lf 2056431) (lf 140751985016844) (lf 2056431) (lf 2056431)) (lf 3211601))) (node (node (node (lf 1253509) (lf 14630469639) (lf 1253509) (lf 1253509)) (node (lf 105015240155303) (lf 9371909854331165917228) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396716473473078722576) (lf 1022405085873045518) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2007251) (lf 140747555176470) (lf 2007251) (lf 2007251))) (node (node (lf 11879587985) (lf 1035940073407561804) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740181) (lf 1080962874132299828) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825607806998102042) (lf 140752723378208) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902398014) (lf 8560172045895129923620) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 120409073868939) (lf 1144040758115811430) (lf 120409073868939) (lf 120409073868939)) (node (lf 17114325179) (lf 1144026463994544204) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280612) (lf 1022425980218163268) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260709) (lf 140750642249788) (lf 3260709) (lf 3260709))) (node (node (lf 3825541157) (lf 15033172052) (lf 3825541157) (lf 3825541157)) (node (lf 14027399367) (lf 1135024762164019286) (lf 14027399367) (lf 14027399367)) (node (lf 7315693613) (lf 1153018271159943182) (lf 7315693613) (lf 7315693613)) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (node (lf 3154468875) (lf 139652607492186) (lf 3154468875) (lf 3154468875)) (node (lf 14698504387) (lf 1080987063388242016) (lf 14698504387) (lf 14698504387)) (node (lf 16175194287) (lf 6789122476433113088020) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624254603) (lf 810742499986800684) (lf 13624254603) (lf 13624254603)) (node (lf 91882494582086001678942224) (lf 1144008871808794668) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107586627) (lf 1022425976996937748) (lf 6107586627) (lf 6107586627)) (node (lf 8389566517) (lf 7674593220167616217120) (lf 8389566517) (lf 8389566517))) (node (node (lf 10182836929063844724740) (lf 8926462036) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16577454247) (lf 1080962874669400116) (lf 16577454247) (lf 16577454247)) (node (lf 53332690034775) (lf 140748629237798) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260675) (lf 999917875672891430) (lf 3260675) (lf 3260675))) (node (node (lf 15100813465) (lf 139649520484396) (lf 15100813465) (lf 15100813465)) (node (lf 140750240481440) (lf 9371981929517390020684) (lf 140750240481440) (lf 140750240481440)) (node (lf 66528037642341) (lf 140754334498910) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178809) (lf 999917877686157380) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1155205) (lf 3391869) (lf 1155205) (lf 1155205)) (node (lf 90673421238059478307651620) (lf 138554572243056) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062963875027697860) (lf 9372026979807314968678) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 141303419363537) (lf 8560081965106489327636) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11611021453) (lf 1135002772535476270) (lf 11611021453) (lf 11611021453)) (node (lf 16174686377) (lf 981880382990008366) (lf 16174686377) (lf 16174686377)) (node (lf 122610110882003) (lf 1130517865746268182) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577781975) (lf 7674728328156437577760) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 1080983766396960858) (lf 1253401) (lf 1253401)) (node (lf 1515689) (lf 102262635135034) (lf 1515689) (lf 1515689)) (node (lf 53332689952801) (lf 1130525564609478712) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162383) (lf 8560181059691454447664) (lf 3162383) (lf 3162383))) (node (node (lf 88255274414891845003001860) (lf 123157382692916) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 1035951066443415636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909411) (lf 972874285930905612) (lf 909411) (lf 909411)) (lf 3195205))) (node (node (node (lf 204817) (lf 12080701492) (lf 204817) (lf 204817)) (node (lf 1433647) (lf 918828887621337132) (lf 1433647) (lf 1433647)) (node (lf 14966907023) (lf 76972458213388) (lf 14966907023) (lf 14966907023)) (node (lf 9445818464107209818288) (lf 1153006177068728342) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 3288473613) (lf 102263507550266) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 8855274923874838855732) (lf 1482805) (lf 1482805)) (node (lf 123709622509769) (lf 1022413883174158368) (lf 123709622509769) (lf 123709622509769)) (node (lf 2072701) (lf 972874287541518372) (lf 2072701) (lf 2072701))) (node (node (lf 14564139161) (lf 126452763508836) (lf 14564139161) (lf 14564139161)) (node (lf 1126002723126591642) (lf 9298239979323086733370) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1153045214162190496) (lf 127558583386172) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3326231) (lf 1153030368606601272) (lf 3326231) (lf 3326231))) (node (node (lf 15503532199) (lf 139650460008506) (lf 15503532199) (lf 15503532199)) (node (lf 15503777987) (lf 138546787582036) (lf 15503777987) (lf 15503777987)) (node (lf 1859755) (lf 7305586271203111387150) (lf 1859755) (lf 1859755)) (lf 3424597))) (node (node (node (lf 1384593) (lf 1089636) (lf 1384593) (lf 1384593)) (node (lf 131404458762415) (lf 981879284820557868) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027432081) (lf 78071969841166) (lf 14027432081) (lf 14027432081)) (node (lf 2023635) (lf 1153035863883120662) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 112159112495180) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 8043744285419708792884) (lf 134702322458773) (lf 134702322458773)) (node (lf 1126021967331868826) (lf 90166597746724) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304358756543) (lf 140751985213476) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10403094669) (lf 138547525812344) (lf 10403094669) (lf 10403094669)) (node (lf 12819325103) (lf 8486484170782192386124) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563847118798918) (lf 1044959921273897028) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227943) (lf 122060286967868) (lf 3227943) (lf 3227943))) (node (node (lf 7046897705) (lf 983124) (lf 7046897705) (lf 7046897705)) (node (lf 14564270277) (lf 9298167939321234718810) (lf 14564270277) (lf 14564270277)) (node (lf 16175177933) (lf 1153025967741452302) (lf 16175177933) (lf 16175177933)) (lf 3391845))))) (node (node (node (node (node (lf 90119) (lf 3359079) (lf 90119) (lf 90119)) (node (lf 11879653541) (lf 14362116182) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 1135026961187111002) (lf 1663051) (lf 1663051)) (node (lf 1135039063399170220) (lf 1153030365788028942) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 7379454317793767374980) (lf 16107233392) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015105872015) (lf 9371954890327439704108) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178579145) (lf 124809066430478) (lf 132505178579145) (lf 132505178579145)) (node (lf 1859795) (lf 1153018271965249562) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 117656804573268) (lf 10134659219) (lf 10134659219)) (node (lf 1098977826827436180) (lf 8855419039062914973748) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510305357) (lf 124809066610724) (lf 6510305357) (lf 6510305357)) (node (lf 17249067261) (lf 972878685722312742) (lf 17249067261) (lf 17249067261))) (node (node (lf 10738679948) (lf 98967589650476) (lf 10738679948) (lf 10738679948)) (node (lf 17248542905) (lf 8855446073854818779212) (lf 17248542905) (lf 17248542905)) (node (lf 9076870068535266394310) (lf 124809066971216) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457325) (lf 1153029269497610302) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 3473779) (lf 1204363) (lf 1204363)) (node (lf 11745452195) (lf 138553498501216) (lf 11745452195) (lf 11745452195)) (node (lf 42336231399437) (lf 9372026976508780085344) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718383) (lf 6493992585651732906004) (lf 17114718383) (lf 17114718383))) (node (node (lf 13624369291) (lf 94566926286892) (lf 13624369291) (lf 13624369291)) (node (lf 11879702701) (lf 8486421103894734667822) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 1044959918052671508) (lf 14698569875) (lf 14698569875)) (node (lf 16913440948) (lf 972874287273082912) (lf 16913440948) (lf 16913440948))) (node (node (lf 12147957909) (lf 139647037456468) (lf 12147957909) (lf 12147957909)) (node (lf 1107989974287270038) (lf 9372080995515052818484) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 123710025195735) (lf 1022425978875985968) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211529) (lf 972878686393401392) (lf 3211529) (lf 3211529))) (node (node (lf 1335331) (lf 119858445107246) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 9372081008709192351820) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642313) (lf 666609714691473420) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359035) (lf 8560226107782356140102) (lf 3359035) (lf 3359035)))) (node (node (node (lf 122887) (lf 3359103) (lf 122887) (lf 122887)) (node (lf 95119232770189) (lf 9297942734051098345516) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027648652) (lf 16845135932) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507057856689) (lf 882786895388966932) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1215980696489771014) (lf 98964972666932) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 3959840803) (lf 1080959575597547566) (lf 3959840803) (lf 3959840803)) (node (lf 122610110881943) (lf 1022408385213284378) (lf 122610110881943) (lf 122610110881943)) (node (lf 1693419988264583224) (lf 972891879459389472) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 3825410069) (lf 1144034161046044762) (lf 3825410069) (lf 3825410069)) (node (lf 34638710399003) (lf 9371909862027747311674) (lf 34638710399003) (lf 34638710399003)) (node (lf 123710025179297) (lf 108858295500860) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326223) (lf 999917876343980080) (lf 3326223) (lf 3326223))) (node (node (lf 774711505958748292) (lf 139650057355316) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 112163408068740) (lf 131948912345172) (lf 112163408068740) (lf 112163408068740)) (node (lf 109412288176133264657432618) (lf 1153025967607234572) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3162439))) (node (node (node (lf 598057) (lf 1089620) (lf 598057) (lf 598057)) (node (lf 34637770711055) (lf 1008900880974118956) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071978771065127054) (lf 124809066414092) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 974931) (lf 8560009908611962896406) (lf 974931) (lf 974931))) (node (node (lf 9731956877) (lf 112159112200268) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286629) (lf 918833286741590068) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311374549144) (lf 1022425977802244128) (lf 119311374549144) (lf 119311374549144)) (node (lf 140754468946156) (lf 882795691481989156) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 1270064576834265106) (lf 138547525812324) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 68723570810925) (lf 981896874993287244) (lf 68723570810925) (lf 68723570810925)) (node (lf 811043) (lf 1022431477373730878) (lf 811043) (lf 811043)) (node (lf 3178785) (lf 140751985377336) (lf 3178785) (lf 3178785))) (node (node (lf 8486285992611741450374) (lf 13691027532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899528773) (lf 1008923970986836054) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 972865489971970062) (lf 1941613) (lf 1941613)) (lf 3195229)))) (node (node (node (node (lf 286731) (lf 3359083) (lf 286731) (lf 286731)) (node (lf 15637815465) (lf 139652339056726) (lf 15637815465) (lf 15637815465)) (node (lf 1679563) (lf 9298194960918998990938) (lf 1679563) (lf 1679563)) (node (lf 7584210991) (lf 140751985033230) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812062219) (lf 16912523388) (lf 1812062219) (lf 1812062219)) (node (lf 8781442908838841073806) (lf 1144008871808630828) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353737) (lf 1022407285298987028) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007157) (lf 999917874867585050) (lf 2007157) (lf 2007157))) (node (node (lf 10403111059) (lf 123154362794068) (lf 10403111059) (lf 10403111059)) (node (lf 12819308695) (lf 1035926877187637300) (lf 12819308695) (lf 12819308695)) (node (lf 8389353549) (lf 91266109374502) (lf 8389353549) (lf 8389353549)) (node (lf 17249050865) (lf 1153025969352065062) (lf 17249050865) (lf 17249050865))) (node (node (lf 158331889188880) (lf 117659287601196) (lf 158331889188880) (lf 158331889188880)) (node (lf 12416589985) (lf 1080976068271964236) (lf 12416589985) (lf 12416589985)) (node (lf 9076870067985174806694) (lf 140752723771472) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244337) (lf 999917877283504190) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (node (lf 12550758539) (lf 16912449636) (lf 12550758539) (lf 12550758539)) (node (lf 5167947789) (lf 1144040757645852772) (lf 5167947789) (lf 5167947789)) (node (lf 62129454063665) (lf 8560027921910960783380) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9887797105876965343236) (lf 1144008872278605868) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702673) (lf 1008901980485746734) (lf 11879702673) (lf 11879702673)) (node (lf 12544308434414017740820) (lf 1022413882503069718) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121147479) (lf 972878685319659552) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777027746147745798) (lf 1035945570965700694) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1515577) (lf 918836585276473402) (lf 1515577) (lf 1515577)) (node (lf 14967070935) (lf 1044959919931719728) (lf 14967070935) (lf 14967070935)) (node (lf 3326217) (lf 1044931877553012784) (lf 3326217) (lf 3326217))) (node (node (lf 11476983971) (lf 131953073193006) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 119853479051348) (lf 14161633475) (lf 14161633475)) (node (lf 131957033582760) (lf 6493974566855176880140) (lf 131957033582760) (lf 131957033582760)) (node (lf 3522875) (lf 999917878491463760) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1171591) (lf 3473791) (lf 1171591) (lf 1171591)) (node (lf 130303739076749) (lf 8043591158634331406380) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027382927) (lf 1022399588180606988) (lf 14027382927) (lf 14027382927)) (node (lf 141303419314385) (lf 1044916484390223892) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 783705509597364358) (lf 98964972798004) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12148170915) (lf 9372026949020989390894) (lf 12148170915) (lf 12148170915)) (node (lf 122609976533143) (lf 1022424877887946778) (lf 122609976533143) (lf 122609976533143)) (node (lf 1040507) (lf 1044953871544025120) (lf 1040507) (lf 1040507))) (node (node (lf 12416393367) (lf 1035951068523839584) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550600218) (lf 981886981401952314) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709622460577) (lf 138002668585020) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293461) (lf 936849882932019256) (lf 3293461) (lf 3293461))) (node (node (lf 1368103) (lf 119859250413626) (lf 1368103) (lf 1368103)) (node (lf 12027736542807803314182) (lf 1080990361923141716) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1941707) (lf 1153035863212032012) (lf 1941707) (lf 1941707)) (lf 3293511))) (node (node (node (lf 1384583) (lf 14362402902) (lf 1384583) (lf 1384583)) (node (lf 97318524510375) (lf 1144008871808499756) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192777) (lf 140754333827084) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023669) (lf 6789194535126662774806) (lf 2023669) (lf 2023669))) (node (node (lf 10805715085) (lf 1008918475777507404) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025198314593337380) (lf 1008905279020630068) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376087627) (lf 1022439171941974048) (lf 6376087627) (lf 6376087627)) (node (lf 69826438225983) (lf 972881984123027492) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12550627467) (lf 126452763656294) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705583) (lf 1080976068271833164) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731139018789) (lf 138003206357054) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326241) (lf 118760409694268) (lf 3326241) (lf 3326241))) (node (node (lf 3825541159) (lf 139651667968076) (lf 3825541159) (lf 3825541159)) (node (lf 7047028805) (lf 1144031961552814166) (lf 7047028805) (lf 7047028805)) (node (lf 7584194605) (lf 1153012773601722382) (lf 7584194605) (lf 7584194605)) (lf 3277151)))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 131956025983066) (lf 3154485291) (lf 3154485291)) (node (lf 1663171) (lf 1144034160576233562) (lf 1663171) (lf 1663171)) (node (lf 16175194343) (lf 6493947549655459119124) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722763) (lf 17046757502) (lf 9597722763) (lf 9597722763)) (node (lf 1450033) (lf 9298239971626505338924) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 81370504724500) (lf 5839167571) (lf 5839167571)) (node (lf 8121131061) (lf 7305649331493499338784) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161240211) (lf 126452897726548) (lf 14161240211) (lf 14161240211)) (node (lf 12819259543) (lf 8855473082258443518004) (lf 12819259543) (lf 12819259543)) (node (lf 8389304397) (lf 124809066627110) (lf 8389304397) (lf 8389304397)) (node (lf 3162371) (lf 1153030367398641702) (lf 3162371) (lf 3162371))) (node (node (lf 1297089471455625232) (lf 131952938975276) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 104465954111648) (lf 8855473095452583051340) (lf 104465954111648) (lf 104465954111648)) (node (lf 66528037642343) (lf 127558584303720) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424565) (lf 8560181070686570725444) (lf 3424565) (lf 3424565)))) (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (node (lf 26941055082509) (lf 138553901154406) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 139646433427556) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488242360368) (lf 792714902304587796) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11610988683) (lf 95666437914670) (lf 11610988683) (lf 11610988683)) (node (lf 11879686289) (lf 1144009971320127534) (lf 11879686289) (lf 11879686289)) (node (lf 12618104422856248672326) (lf 1022424877619511318) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17114783975) (lf 140748226265120) (lf 17114783975) (lf 17114783975))) (node (node (lf 14429659287) (lf 119855827943514) (lf 14429659287) (lf 14429659287)) (node (lf 1515701) (lf 1008908577555513402) (lf 1515701) (lf 1515701)) (node (lf 1843297) (lf 1022424879901212728) (lf 1843297) (lf 1843297)) (node (lf 3260685) (lf 7674728336952530599984) (lf 3260685) (lf 3260685))) (node (node (lf 55528894341157) (lf 12080283700) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042054213) (lf 1135026961187029076) (lf 55531042054213) (lf 55531042054213)) (node (lf 131957033337000) (lf 972867688861040652) (lf 131957033337000) (lf 131957033337000)) (node (lf 3350935) (lf 1044957173837004894) (lf 3350935) (lf 3350935)))) (node (node (node (lf 139271) (lf 11678031918) (lf 139271) (lf 139271)) (node (lf 1062946280693907596) (lf 7527109346167288709164) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966939847) (lf 1022408384273760268) (lf 14966939847) (lf 14966939847)) (node (lf 9445818464107210014928) (lf 999917874464931860) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 3288473615) (lf 1144013270325116980) (lf 3288473615) (lf 3288473615)) (node (lf 1466515) (lf 837768492375031860) (lf 1466515) (lf 1466515)) (node (lf 9076770979996205891734) (lf 1044959918455324698) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089211) (lf 1153012775078117412) (lf 2089211) (lf 2089211))) (node (node (lf 14563877013) (lf 1080987063388209159) (lf 14563877013) (lf 14563877013)) (node (lf 1126004372998078634) (lf 1080966172667314234) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1153045214564909216) (lf 122052435230780) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227927) (lf 972885284000137272) (lf 3227927) (lf 3227927))) (node (node (lf 10847144907794660253702) (lf 131953878499386) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15503794375) (lf 131949449314388) (lf 15503794375) (lf 15503794375)) (node (lf 1958091) (lf 1153049057351761932) (lf 1958091) (lf 1958091)) (lf 3244369))) (node (node (node (lf 1384581) (lf 14630838362) (lf 1384581) (lf 1384581)) (node (lf 97318524477583) (lf 8265123224305089069100) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432137) (lf 1022407284896333838) (lf 14027432137) (lf 14027432137)) (node (lf 2007219) (lf 1153025968278323222) (lf 2007219) (lf 2007219))) (node (node (lf 14027071633) (lf 1035940071326973959) (lf 14027071633) (lf 14027071633)) (node (lf 101716973625493) (lf 98964100251700) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245066907) (lf 140754333990944) (lf 122610245066907) (lf 122610245066907)) (node (lf 14093884496544365527102) (lf 1153029267752779812) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 981886983751221386) (lf 1135039056553410672) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564847) (lf 8486466156383682871372) (lf 1564847) (lf 1564847)) (node (lf 107598678076771388835266596) (lf 1022431477776384068) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309861) (lf 140750776483900) (lf 3309861) (lf 3309861))) (node (node (lf 7046766629) (lf 819284) (lf 7046766629) (lf 7046766629)) (node (lf 14564270279) (lf 9372081014206750490710) (lf 14564270279) (lf 14564270279)) (node (lf 8389501005) (lf 972878684111699982) (lf 8389501005) (lf 8389501005)) (lf 3490145)))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 11745468587) (lf 15033204832) (lf 11745468587) (lf 11745468587)) (node (lf 14698504331) (lf 1144037459110953056) (lf 14698504331) (lf 14698504331)) (node (lf 17114718439) (lf 720657308266528788) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403045515) (lf 837764097616855084) (lf 10403045515) (lf 10403045515)) (node (lf 11216124826914795126800) (lf 9372080991117006307372) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698602707) (lf 1022431474555158548) (lf 14698602707) (lf 14698602707)) (node (lf 7852564565) (lf 1153012774809681952) (lf 7852564565) (lf 7852564565))) (node (node (lf 10182981044251920580612) (lf 9060679764) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16577454231) (lf 9298239976024551850036) (lf 16577454231) (lf 16577454231)) (node (lf 69825498701915) (lf 140754334040102) (lf 69825498701915) (lf 69825498701915)) (node (lf 3416479) (lf 1044953871946678310) (lf 3416479) (lf 3416479))) (node (node (lf 1319057) (lf 98967723868206) (lf 1319057) (lf 1319057)) (node (lf 1153025970560958624) (lf 1080976068808933452) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 62129454227529) (lf 140753059471464) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211577) (lf 1044953873959944260) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1220741) (lf 3416479) (lf 1220741) (lf 1220741)) (node (lf 90673421238059478307651596) (lf 139654083887216) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 936861435992506508) (lf 1135033558257041510) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141303419363505) (lf 1153018271562596372) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 13758505101) (lf 1135002772669693998) (lf 13758505101) (lf 13758505101)) (node (lf 16174686353) (lf 8855419035764380090414) (lf 16174686353) (lf 16174686353)) (node (lf 119311441748167) (lf 124809066496022) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023655) (lf 8560172043696106668064) (lf 2023655) (lf 2023655))) (node (node (lf 1677910037) (lf 119855693889626) (lf 1677910037) (lf 1677910037)) (node (lf 1515673) (lf 1144016568389894202) (lf 1515673) (lf 1515673)) (node (lf 6510223393) (lf 1044959920468590648) (lf 6510223393) (lf 6510223393)) (node (lf 3211535) (lf 1153030368069730352) (lf 3211535) (lf 3211535))) (node (node (lf 99517145063587) (lf 126455917625396) (lf 99517145063587) (lf 99517145063587)) (node (lf 97926681115941660810297348) (lf 1080987063388209236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909387) (lf 8560081960708442816524) (lf 909387) (lf 909387)) (lf 3227973))) (node (node (node (lf 335889) (lf 12483338298) (lf 335889) (lf 335889)) (node (lf 26941189349391) (lf 8043699245025388494892) (lf 26941189349391) (lf 26941189349391)) (node (lf 1071978771065159878) (lf 124803965485068) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9445818464106941382832) (lf 6051252714582900473878) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 5435957261) (lf 102263507681338) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286643) (lf 9297996781644673400884) (lf 33538930286643) (lf 33538930286643)) (node (lf 123709622509721) (lf 1022418281220735008) (lf 123709622509721) (lf 123709622509721)) (node (lf 14020088513050675347516) (lf 8560081973902582349860) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7969822190145161576596) (lf 126452897726564) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227823600260169882) (lf 9372026955618059157562) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859683) (lf 17180680252) (lf 1859683) (lf 1859683)) (node (lf 3162395) (lf 8560226100085774745656) (lf 3162395) (lf 3162395))) (node (node (lf 11745419427) (lf 13690896460) (lf 11745419427) (lf 11745419427)) (node (lf 127008023044291) (lf 139646433427540) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056395) (lf 1153003977508569102) (lf 2056395) (lf 2056395)) (lf 3490133))) (node (node (node (lf 1646737) (lf 1106020) (lf 1646737) (lf 1646737)) (node (lf 131403519221903) (lf 9298140892434703007788) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948553) (lf 124804099702798) (lf 16174948553) (lf 16174948553)) (node (lf 2023603) (lf 999917874599149590) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 112159246712908) (lf 1543675923) (lf 1543675923)) (node (lf 828761849185206420) (lf 8265105214304626065460) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1126021967331803290) (lf 124805576097828) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 9445881521099734106334) (lf 1153049058962374692) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10805747853) (lf 139646903238776) (lf 10805747853) (lf 10805747853)) (node (lf 140200551866543) (lf 8855419052257054507084) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798886) (lf 140752723673156) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260711) (lf 127557845188668) (lf 3260711) (lf 3260711))) (node (node (lf 11342766245) (lf 16912449620) (lf 11342766245) (lf 11342766245)) (node (lf 15638012101) (lf 9371954915616207143002) (lf 15638012101) (lf 15638012101)) (node (lf 16175177901) (lf 7305793436785970806798) (lf 16175177901) (lf 16175177901)) (lf 3424613))))) (node (node (node (node (node (lf 155655) (lf 3408231) (lf 155655) (lf 155655)) (node (lf 12416524453) (lf 131955757547606) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 1144034160576069722) (lf 6107537483) (lf 6107537483)) (node (lf 1957999) (lf 1153035863346249742) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 1089656) (lf 1138699) (lf 1138699)) (node (lf 131404458745999) (lf 1035922479141126188) (lf 131404458745999) (lf 131404458745999)) (node (lf 132506252353741) (lf 1044959917650018318) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859763) (lf 1153022670011826202) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 119855693643860) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296204436) (lf 9371927873127721943092) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8389402715) (lf 1022439172210409508) (lf 8389402715) (lf 8389402715)) (node (lf 17249067249) (lf 8560118003799113007142) (lf 17249067249) (lf 17249067249))) (node (node (lf 10335977612) (lf 102266124582956) (lf 10335977612) (lf 10335977612)) (node (lf 12819243169) (lf 9298167931624653324364) (lf 12819243169) (lf 12819243169)) (node (lf 9076870068535266394278) (lf 138003206504528) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522861) (lf 1153030369009254462) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335435) (lf 3539315) (lf 1335435) (lf 1335435)) (node (lf 12550791339) (lf 139653010145376) (lf 12550791339) (lf 12550791339)) (node (lf 5436448837) (lf 9372081019704308629600) (lf 5436448837) (lf 5436448837)) (node (lf 1958063) (lf 738671706776043540) (lf 1958063) (lf 1958063))) (node (node (lf 7453250302387237781643) (lf 1080958477495304236) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132503030849709) (lf 8855355985369596788782) (lf 132503030849709) (lf 132503030849709)) (node (lf 981902380672499858) (lf 1022405086409916438) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023543) (lf 8560081971703559094304) (lf 2023543) (lf 2023543))) (node (node (lf 810731505810817156) (lf 981902375571374166) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107986675349635222) (lf 918836584202731578) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 15101321435) (lf 1022431476434206768) (lf 15101321435) (lf 15101321435)) (node (lf 3227913) (lf 8560118009296671146032) (lf 3227913) (lf 3227913))) (node (node (lf 2617548835) (lf 123156980039726) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 1135024762163740756) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642281) (lf 1153002877862707212) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 999917877820375110) (lf 3391803) (lf 3391803)))) (node (node (node (lf 188423) (lf 3383707) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 9371729710346070769708) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989003) (lf 127558583541864) (lf 14966989003) (lf 14966989003)) (node (lf 141303419347153) (lf 936830091722719252) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9961448974183116652550) (lf 98965106884660) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3959840787) (lf 1144009971320258606) (lf 3959840787) (lf 3959840787)) (node (lf 135804250415303) (lf 1022413882771505178) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466164280) (lf 8560226086891635212320) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3825475609) (lf 1144034161180262490) (lf 3825475609) (lf 3825475609)) (node (lf 34638576115739) (lf 8265123232001670463546) (lf 34638576115739) (lf 34638576115739)) (node (lf 141302345490641) (lf 124807857881148) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178773) (lf 140751985311792) (lf 3178773) (lf 3178773))) (node (node (lf 810740302977712260) (lf 112162668904506) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 112163609419908) (lf 8053882964) (lf 112163609419908) (lf 112163609419908)) (node (lf 1958125) (lf 972885281047347212) (lf 1958125) (lf 1958125)) (lf 3211591))) (node (node (node (lf 79791760605869320014184452) (lf 688135) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169894) (lf 1080958476085788716) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071978770662473870) (lf 1022439170599796748) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 974899) (lf 1153009475603660822) (lf 974899) (lf 974899))) (node (node (lf 10805715087) (lf 112159246417996) (lf 10805715087) (lf 10805715087)) (node (lf 33538930286613) (lf 8486421107193269551156) (lf 33538930286613) (lf 33538930286613)) (node (lf 1008925627905540248) (lf 1022431475360464928) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 139105000128748) (lf 936838887815741476) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1270064576834265098) (lf 139646903238756) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1423205656064114732) (lf 1008918473160163404) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1892579) (lf 1130517868430622782) (lf 1892579) (lf 1892579)) (node (lf 3211553) (lf 1153043562746331192) (lf 3211553) (lf 3211553))) (node (node (lf 1384489) (lf 131955086458956) (lf 1384489) (lf 1384489)) (node (lf 5436416071) (lf 1035945568885309526) (lf 5436416071) (lf 5436416071)) (node (lf 7584194661) (lf 1153009475066789902) (lf 7584194661) (lf 7584194661)) (lf 3244381)))) (node (node (node (node (lf 548875) (lf 3391851) (lf 548875) (lf 548875)) (node (lf 15637881001) (lf 123159932829786) (lf 15637881001) (lf 15637881001)) (node (lf 13758980291) (lf 9371981937213971415130) (lf 13758980291) (lf 13758980291)) (node (lf 8523735143) (lf 1153049057485979662) (lf 8523735143) (lf 8523735143))) (node (node (lf 5033287691) (lf 16912449543) (lf 5033287691) (lf 5033287691)) (node (lf 8781505959783715651726) (lf 8855473077860397006892) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132506252353681) (lf 1022408384810631188) (lf 132506252353681) (lf 132506252353681)) (node (lf 8389599349) (lf 6789140497428692369440) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013723795) (lf 8926298196) (lf 12013723795) (lf 12013723795)) (node (lf 12416508055) (lf 1080962874132430900) (lf 12416508055) (lf 12416508055)) (node (lf 6510256205) (lf 1022424878693253158) (lf 6510256205) (lf 6510256205)) (node (lf 17249050849) (lf 972885282792177702) (lf 17249050849) (lf 17249050849))) (node (node (lf 1297089471455625232) (lf 119858310889516) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 17248493745) (lf 112158239916108) (lf 17248493745) (lf 17248493745)) (node (lf 1908841) (lf 140754334384208) (lf 1908841) (lf 1908841)) (node (lf 3260721) (lf 140751985426494) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597603) (lf 3424633) (lf 1597603) (lf 1597603)) (node (lf 6862972516324592599178) (lf 17046683748) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082829) (lf 1135039055815114852) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312605488510992464) (lf 1153011674492731412) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 81000834017446539126980612) (lf 810743599364210734) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174686383) (lf 1080959575597416494) (lf 16174686383) (lf 16174686383)) (node (lf 1761367) (lf 1022418280549646358) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 8560118000500578123808) (lf 8523800679) (lf 8523800679))) (node (node (lf 1252047977019793414) (lf 1135024762902249558) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 66524279119897) (lf 918836586618650682) (lf 66524279119897) (lf 66524279119897)) (node (lf 17114587355) (lf 140754334122032) (lf 17114587355) (lf 17114587355)) (node (lf 3178765) (lf 140749300006960) (lf 3178765) (lf 3178765))) (node (node (lf 12013887651) (lf 138550143057966) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 1035947767908483156) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1080992019110232232) (lf 972865489837752332) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3195197) (lf 1044953874765250640) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1237127) (lf 3506559) (lf 1237127) (lf 1237127)) (node (lf 792728653582860428) (lf 8264952087519248678956) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040845521) (lf 1022401787203895308) (lf 16040845521) (lf 16040845521)) (node (lf 141303419314353) (lf 140747420958740) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1187857) (lf 1035926877187244039) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 1144009971320422446) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 1022425977399590938) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007707) (lf 140751985180704) (lf 1007707) (lf 1007707))) (node (node (lf 14563877015) (lf 1035951068658057312) (lf 14563877015) (lf 14563877015)) (node (lf 94905178115550791936065562) (lf 9371927876426256826426) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 141302345441441) (lf 14496325692) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326229) (lf 1044936275599523896) (lf 3326229) (lf 3326229))) (node (node (lf 10846892702916925472774) (lf 123157785346106) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 98531217821732469624815622) (lf 126451891093588) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941675) (lf 999917873928060940) (lf 1941675) (lf 1941675)) (lf 3342663))) (node (node (node (lf 1646727) (lf 14630469637) (lf 1646727) (lf 1646727)) (node (lf 105015240155307) (lf 8043744281021662281772) (lf 105015240155307) (lf 105015240155307)) (node (lf 12396644407632368042000) (lf 1022398488803180558) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056437) (lf 1153018271696814102) (lf 2056437) (lf 2056437))) (node (node (lf 11879456909) (lf 112159112331340) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025196665124454420) (lf 98962758074420) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6376087579) (lf 1130525562998865952) (lf 6376087579) (lf 6376087579)) (node (lf 14093884496544902529118) (lf 1153025969217847332) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14698111115) (lf 126452897874022) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 112158239785036) (lf 1564859) (lf 1564859)) (node (lf 64328208785445) (lf 1130525565012131902) (lf 64328208785445) (lf 64328208785445)) (node (lf 3178789) (lf 999906875724562492) (lf 3178789) (lf 3178789))) (node (node (lf 7046766631) (lf 14362001492) (lf 7046766631) (lf 7046766631)) (node (lf 7047094345) (lf 9298194958719975735382) (lf 7047094345) (lf 7047094345)) (node (lf 8389501029) (lf 7674638246268285353998) (lf 8389501029) (lf 8389501029)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (node (lf 3959791659) (lf 14630715482) (lf 3959791659) (lf 3959791659)) (node (lf 1794251) (lf 9372081016405773746266) (lf 1794251) (lf 1794251)) (node (lf 17114734831) (lf 6051252713483388846100) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403029131) (lf 783720902088310828) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688749) (lf 9372026947921477763116) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107603027) (lf 124804502355988) (lf 6107603027) (lf 6107603027)) (node (lf 8389566565) (lf 972867690203217952) (lf 8389566565) (lf 8389566565))) (node (node (lf 7748434236364146507923) (lf 131950321729620) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12013854871) (lf 1035926878395613236) (lf 12013854871) (lf 12013854871)) (node (lf 1567320846488993868) (lf 1022439172344627238) (lf 1567320846488993868) (lf 1567320846488993868)) (node (lf 3195139) (lf 972891879862042662) (lf 3195139) (lf 3195139))) (node (node (lf 1297089471455625232) (lf 11543707692) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 140750240546992) (lf 1035940072535146572) (lf 140750240546992) (lf 140750240546992)) (node (lf 62129454243913) (lf 17181728984) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473717) (lf 8560226106682844512324) (lf 3473717) (lf 3473717)))) (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (node (lf 33538393350157) (lf 139653412798566) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306155323533) (lf 1144052852273938532) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312604388730732592) (lf 7231916391796985692180) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 13758472331) (lf 1080959577006932014) (lf 13758472331) (lf 13758472331)) (node (lf 16174686381) (lf 8265105211006091182126) (lf 16174686381) (lf 16174686381)) (node (lf 12618104422856248672278) (lf 1022425977131155478) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114783959) (lf 972881983854592032) (lf 17114783959) (lf 17114783959))) (node (node (lf 14429642899) (lf 1035947770123173978) (lf 14429642899) (lf 14429642899)) (node (lf 12416622761) (lf 102261292957754) (lf 12416622761) (lf 12416622761)) (node (lf 6510338129) (lf 1022431476971077688) (lf 6510338129) (lf 6510338129)) (node (lf 3293453) (lf 8560172052492199690288) (lf 3293453) (lf 3293453))) (node (node (lf 88253503491431971867082756) (lf 117659824472116) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042086981) (lf 1144034160575987796) (lf 55531042086981) (lf 55531042086981)) (node (lf 909421) (lf 1153011673955860492) (lf 909421) (lf 909421)) (node (lf 3547567) (lf 140752388292702) (lf 3547567) (lf 3547567)))) (node (node (node (lf 204807) (lf 11678048302) (lf 204807) (lf 204807)) (node (lf 1062944631225090188) (lf 837764094328520748) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966939791) (lf 1022413881831981068) (lf 14966939791) (lf 14966939791)) (node (lf 9445818464107210014896) (lf 1044953870738718740) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5435957263) (lf 1144013269854748679) (lf 5435957263) (lf 5435957263)) (node (lf 12550824099) (lf 8264979113515059462196) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061472918) (lf 1022407286104293408) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056411) (lf 6789194542823244169252) (lf 2056411) (lf 2056411))) (node (node (lf 12416458905) (lf 123154228772960) (lf 12416458905) (lf 12416458905)) (node (lf 1126004372998078618) (lf 1135009369001066554) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1153045214564843680) (lf 138003608223804) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3277079) (lf 1153029269094957112) (lf 3277079) (lf 3277079))) (node (node (lf 127004935774371) (lf 12483231802) (lf 127004935774371) (lf 127004935774371)) (node (lf 127008023060679) (lf 1135039055815114836) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958059) (lf 1153002877996924942) (lf 1958059) (lf 1958059)) (lf 3260753))) (node (node (node (lf 1646725) (lf 15033475168) (lf 1646725) (lf 1646725)) (node (lf 131403519221927) (lf 981879283478380588) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101206733) (lf 1022408384407977998) (lf 15101206733) (lf 15101206733)) (node (lf 2056439) (lf 8560172038198548529174) (lf 2056439) (lf 2056439))) (node (node (lf 14027202705) (lf 1035940073541779532) (lf 14027202705) (lf 14027202705)) (node (lf 134702591025317) (lf 1135006070466052148) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610245001371) (lf 1022408385884373028) (lf 122610245001371) (lf 122610245001371)) (node (lf 115457101795695841518534718) (lf 972891879727824932) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10805797013) (lf 1144046255673950320) (lf 10805797013) (lf 10805797013)) (node (lf 2089151) (lf 8265123241897275113548) (lf 2089151) (lf 2089151)) (node (lf 1892455) (lf 124809066872900) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 118761215098940) (lf 3162407) (lf 3162407))) (node (node (lf 3825606697) (lf 15435874388) (lf 3825606697) (lf 3825606697)) (node (lf 15638012103) (lf 1008926170010091610) (lf 15638012103) (lf 15638012103)) (node (lf 8389500973) (lf 1153022669206519822) (lf 8389500973) (lf 8389500973)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3359091) (lf 1204359) (lf 1204359)) (node (lf 11611234467) (lf 126458870415456) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 8855473106447699329120) (lf 1679437) (lf 1679437)) (node (lf 1958119) (lf 7674566191972782178324) (lf 1958119) (lf 1958119))) (node (node (lf 11476787339) (lf 918828890909671468) (lf 11476787339) (lf 11476787339)) (node (lf 11216124826914795094032) (lf 810743597149618222) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134467) (lf 124809066479636) (lf 14430134467) (lf 14430134467)) (node (lf 7852564533) (lf 6789194540624220913696) (lf 7852564533) (lf 7852564533))) (node (node (lf 10182981059645284720644) (lf 138547525812308) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16577257623) (lf 9372026952319524274228) (lf 16577257623) (lf 16577257623)) (node (lf 69825498701911) (lf 96763667513392) (lf 69825498701911) (lf 69825498701911)) (node (lf 3514795) (lf 140751985229862) (lf 3514795) (lf 3514795))) (node (node (lf 15100813457) (lf 112161863598126) (lf 15100813457) (lf 15100813457)) (node (lf 140749837828256) (lf 9372026965513663807564) (lf 140749837828256) (lf 140749837828256)) (node (lf 62129454227497) (lf 5903597691702104670220) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227961) (lf 140751985475652) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1351813) (lf 3441021) (lf 1351813) (lf 1351813)) (node (lf 90673421238057828838834188) (lf 16912449656) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707800064226900869260) (lf 1144040757646000230) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507191877809) (lf 7674674278363839266836) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 13758734477) (lf 1144009971790233646) (lf 13758734477) (lf 13758734477)) (node (lf 8855234388183685070992) (lf 9371927869829187059758) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311441748119) (lf 1130525562327777302) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023639) (lf 1153029267484344352) (lf 2023639) (lf 2023639))) (node (node (lf 2214797335) (lf 119854821228551) (lf 2214797335) (lf 2214797335)) (node (lf 12416622761) (lf 8265105217603160948794) (lf 12416622761) (lf 12416622761)) (node (lf 1585320401457250336) (lf 140754334187576) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244303) (lf 972891880533131312) (lf 3244303) (lf 3244303))) (node (node (lf 99517413499043) (lf 131953475846196) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681115943860034904068) (lf 1135030259721961556) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 909355) (lf 1153018271025725452) (lf 909355) (lf 909355)) (lf 3260741))) (node (node (node (lf 598033) (lf 12483354682) (lf 598033) (lf 598033)) (node (lf 34637904994343) (lf 918828890037256236) (lf 34637904994343) (lf 34637904994343)) (node (lf 999913480043151502) (lf 1022424876948422668) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9445818463007429755056) (lf 6493974572352735019030) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 3288604689) (lf 1080966174076698682) (lf 3288604689) (lf 3288604689)) (node (lf 31339638579237) (lf 9371783757939645825076) (lf 31339638579237) (lf 31339638579237)) (node (lf 123159866687688) (lf 87967574491168) (lf 123159866687688) (lf 123159866687688)) (node (lf 1153060609606975724) (lf 1153018272636338212) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1269787) (lf 131950321729636) (lf 1269787) (lf 1269787)) (node (lf 33539064504365) (lf 1135009369001230394) (lf 33539064504365) (lf 33539064504365)) (node (lf 827491) (lf 17181728828) (lf 827491) (lf 827491)) (node (lf 3195163) (lf 1153035866164822072) (lf 3195163) (lf 3195163))) (node (node (lf 127005338427555) (lf 117661435084876) (lf 127005338427555) (lf 127005338427555)) (node (lf 15503909063) (lf 1144052852273938516) (lf 15503909063) (lf 15503909063)) (node (lf 2056363) (lf 1153006176531857422) (lf 2056363) (lf 2056363)) (lf 3359063))) (node (node (node (lf 1384601) (lf 15436128358) (lf 1384601) (lf 1384601)) (node (lf 105015105904807) (lf 9371927868729675431980) (lf 105015105904807) (lf 105015105904807)) (node (lf 16175079633) (lf 1022424877082640398) (lf 16175079633) (lf 16175079633)) (node (lf 2056419) (lf 6493974574551758274586) (lf 2056419) (lf 2056419))) (node (node (lf 1812111379) (lf 1135019265209892940) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296319140) (lf 9298122882434240004148) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1126020317460381850) (lf 1022424878559035428) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9445881521099734106302) (lf 6789194543922755797030) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 87971266199692) (lf 1144052852743716988) (lf 87971266199692) (lf 87971266199692)) (node (lf 17114325167) (lf 981896877006602316) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563297027211302) (lf 124809066889286) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309863) (lf 17181638716) (lf 3309863) (lf 3309863))) (node (node (lf 11879653543) (lf 17046683732) (lf 11879653543) (lf 11879653543)) (node (lf 14564335817) (lf 1035947767908565082) (lf 14564335817) (lf 14564335817)) (node (lf 16980484301) (lf 8560172033800502018062) (lf 16980484301) (lf 16980484301)) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p28559 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1041e343558db20d521abc6d906ad0d6636c835886b71b641ad47a78d961e9a373c6d30dcd1b9636986e48dbf1b4c36f50cb807e432a859c5fd216541b636b906ca08f014482350dd846e08cc6db47158e2a004a850c3e721410286066809f0142178a1d5c3e10ad20eac34550db8bb608b4115868b0943127c2508030814f176c2ec80a7207543660c48183012e030286bc60f0af9435602680510519434e2f981b504754346512851d14312fbe35786b117dd433e6fd82611e19433630c840d08c5432e0368021038d432630c84790cb51c863658720a18f3f0c3fc50c58d2e430e10c90bf86da42fa860c2b704b142fe30986f18d961bc285ec145203942ee34b85ef0dbb1b2c36e47978f2e1e1640e8784a1733bac72782e91ea13f2610c8fc8a047186423f865a8de31b7481186f08f4b148437747218e421e9285bc03d007e0b2c18250b585da1ffe3ff881d0f2d42ce01d803f054e087412947838ffa20c43c150b1836a33f2857c1e91a31406680c8066a15b019c80c80b2a1570edc77a46178c2e1bfa854c6150b0d429e30d82af0cad429640e87fe8e77011441a873b0189428e307857a8e4f20a439380668edb1f640c787b50ed942862399081a102019a139c27303c91d4641a8750904320f4410866a8e531ca4033509f831e424e84987548e9320dc3a44b898a1a2e2284eca5321370d8452c5019a11e1c925dfc769032d2ed62838bb49757143428388ec96ef2eac28a8b76976b14342858b66970f03f40964b8185d2294a5b8cb8116e22e1c2848bbe96e3140c2828b7097032fec5c0850f17691cc680c8730891f123c0425099809e014419548239062208c33550978eca425641a873aa12720a43b450918d5e183c23184610a320f2437b903d0af5423e41b8730a11b05640798084a11701340298460a1130d8c1b08898a10f03d404250858e6220dc3a94be18a3a2f82841c93512660212394c729023a204c3a550818e4e20a43ea42b98572021283fc0eb010941f60ad8084a0f70af415d8084a0f3085c1b1834ca0ef050425b507586560c8c086814d0271417636b8623082e1c0c33d84f8a06b41b427f85e3094a128c111821f00610b6616c82d7207d203682e86fe8fc320c43f045c58b8a18bc81a880c908b03dc04247ad8f6e1eb2405c81d10151bc642287a50d9a1bc43338348a0e73f8441c50718c620a54145506f8d5e183c377506d8bb21a1427f506b882e178a834c6270bc51b862fc870d0dc1419e23c8460a087103421d4fc187fa02127dfc6d91f7e0d6c7e082d705b2410a7eec6d90dc61b9433a8fdc8ebb20d43ae50658ed616062c080669f7f1b642f0822b045a3efa831c7690f3f20a43cf502985a240a23d1c7ef0f4541862c185b0a0bf17ec32a505d8cfa0d5282dc60b0ddd416630d865a902320442e250578bfa415620b904ea0831b8c33984f890771b6434482d705b24104280471d8e3a20ea390c72110721b72829c6d9044e0dc41ac505188ee154a7edc603017e095237ac6cd0de905ce36c822d02e60d6a3fac3df1f751c7e36c8fda89c7185c38044df8e3e1fd226bc4df0102138a268c4d70cf61342827c6190bc5413620c84150061412e36686af0c1e1bc22bfc5610afd41262b3861f07be1aec2c650478ace15ac0f241a383460cf41cc50458b8a20e4423880c8fc720f43f15043883a410620d8030a07f104c2078030a07b2024425503b8ad215ac01850398bfe1b9281bcfc3102940d64238814a067182c818c6cd0de140be8118844901320c4404502d8432099a815c5d70ba60d52407c80f0b89408637b902104cd40a62eb85d306de0d52813c2b704a1409605f82568ddf1b343775023908e20e23c4c81d0f1140863c4881d1099407e0828126a03b0ccc03387a10b03204c394427780a2160413b81e4860f00fc0fe81a9038d0bf617e8675060d406e3a49019906e1d9a0b3c49d09f505960b3800b02c9405e06c818c8213042c084868aa02b0b2c1aa50138d7e04e2808c2c906493eee35e8fbaa01f051c6f2500da01a3a7c0fd8ea6a01b07dc0fc8eaea01700f40a98084a01306a40e2500780a2087410f81e4a00707fc0fe825086a7400c75e83eb1d8d09fe13f8353200b06b4117500387de0fb475d445588aa40041f0844b074e10ea800c3f107e610ea7ffc6d90442178a7fec051040202127fdc1f706613fe627b85e29fef10442f14ff580a60fdc0424ff3870a0e047544ff182fa0c127f7c4010c9a16ca7f6c383071a0e447984771906e1dc27f5c00d000206dc2f981ba8f8b20d43e24fe9890602127f3c40101093f2e36b85271f953f9624a84b49fc7189c2334fe1908e1e927decfbd0a013f7e30082549f8f157c34f85f31f8d3f762e783549fb70d5c1ac86750b9e1b9a7ecc75510521cfa7ebc6bf0d153f5636b841109fd3f4e36985ff08221b9c33984fe8fe73f0c3f94fd18dae12742968fcb882e13e27e2c6d7093a14b420b85008f4f1a6c2fb83650db90d2e3668fcb0e4220e41a587a70e3a212437986f50cc216dc36e434b8696198c7e24fcf90923f3641e87a69f971b343d288450696199c3794fc985860d227e3c1b50ae93f161a685b90db9203e41e880e9f87211c4224fc189fe1a241ad4fbf89fe3ef625184a500613eee2b3862103c616322d6c6b90e0516ae2d580830b59) (q (ReplayFast.packedGroup 6 0x1cda8dcc0ff023946de40f91b58ea61d2408e51b3801602b28d8c1d30eee1dba8d7c7750e9946b60d381d2a34f02248d3473da11e1cf28bac11b22ea04b28d5c2d5006146a604480c6a34f03148d3873c8ec304040b1812d0eaa1d828d3d08f015946960b1875d0e5d468e3438679064d4686818919f9f9e0d228cec205038d466e10381c49f8301047e05199812a03028cbc40d22192fe65fc8bbb0a0e2eba5fcc5110a162fe28cac7f10d852bd634e869f0d222bd28c9c51f0a422fda8c8c6c5231f1cac415518d820204aa8c5c0d501a63a8a8c4c08d0189461e07080d71bc146163aa812a9c5300d401c80371c51460e30982190de134566bf8d150af236528c0c5f70d321b728bfc6af209640f440e517d843209a28bdc7f1109545e60d381b697db091c0e24be5994a0bac6844be197da2f845f251778c3e07842c651758e921d4a8b9c61f0bc545c630986f6a2df07d42c0516d85a20dbc1ab516b8be245028b4c6a90de5459e168910ea2cb078c1955163821a04e28b0c6010dbd20d63098834a2bf0b441b78354a2bb187c35d83df0b09456e20185b4a2b306d434f8572904b0d84412515786de40ae19a8398901b1c141b9902b101a1b7a8aac32d0649454e3558822a2a31a8c36f514f843a09528a6c21d0bc5452e06c80b2a2931ae41bb912ca28f1ae48965145836a0bb28a1c5930ae545061db85748e03188c380513fa09a178a89ec477081a445630f9114a277025401851278c4a449a564c613159144d61b89134a2731aec2c3513785960d5a1acc22d06b144d61139014a26702fc301821d054a0952898c72b10714196832818ca25f020c03f84e8a25b188c37f480d8b8e173c406502b8cda19d481586fea257188c381512980f21242893c3790e05449603c84e8a2471044886512182e23f5288fc6010dcd44761108354a1034204238511b8442405288cc1bf04a1445e20884f8a22b0f7c22e511387520f02888c6b50c3a1bf2887c37121bd443630180bf0881442e8528570a213163c1e48584a05f40bc36e510782e23efa882c17109fd440e2c685852203080c2da50ff821a404a87ec1a10ab143ee1dc87c300cd43e63488570a1ef028423050f58d821f7c41550f38b1e1b02878c1a10ab543be4108848a1db0cb417f50eb813a0332874c71d1059439e10785aea1cb1a442c986c2a1c708841ad50e183de1c9a86fc22706a9435e3928791053d43062c990218be24082156c7170e790aa615682a9010942b61618350a147105c27c50a18c4614ac37e50918d6e14c47e45079840a072a83ac2b505660212820c6930d8140d6392879105414096292849d09f140861db85709fe708641a84fab841a16ca22fc5d508bd3c7e78f85791f553f2631186fc9f7b164c3604b878d9a4242423c04b214120f601990ac906f1b5c81a48358d9a4082050c04d014120c684c9074905f1b5c7de48298dae4102406c6d5101911560298454904f158486b48258da23f2240fc047170d20762b090a2903717f4860427380a209ca409c6d120f1201630190248ff70e0c7f9434d8da20d322b8c55f0ae1046e01a811a8af715842bd41b9806e06e20ddc037037506de01b81b6877700e41dd43b980720ee21dec039077902be01980ae816300cc05840ab806602aa056c033015902ce01980b2825b011c0964131808e04c2097c047025d04ae023812a818f011406340c5808a0312064c0450191074602481d083a701240e941cf8092073a08fc035023d0efe01c83be83ab01240ea411d806a04721e6c04b07990f3e02583ce8797012c1e543d180960f42379c6cd0de515f62b0857c8fef20f43fd472b908e1caa3efc84710091f5e42387de8027204c00947bf90261efa3bec8130ef91dce40987728e6b204c39a478f90261e3a3a0c8130e811f2e40987d68f93204c3e5471990521c623dec8290f791dee414877a8eab20a43aa47b790521f223ccc7b70f311e1e3db87868fbb1fdc3ee4811903a20423fec81d10351fc6418882e8f2b20c43ca47db90621f6a3f7c8310ff91ed63da87f08f871ed43e147d98f6a1f623e7c7b50f9d1e463f787908eff1fbc3bf47758fde1dd238bc8370e2d1f9641b87e48f7720dc3dd47af906e1eba3afc8370ebd1c5641a87148fd320d43f44777906a1dda335c8270cd51cb6412866a8e57207c33540678e5a019a392c72b00cd1c8e39280668e371c8c03340138e36004a38cc71900251c5e38b801286931b441a443518da20d421a7c6d1069d1bde36686f689e71b3c27945738abe15ca2bac55f0ae9185e36a8616a153159c85450cd88f24332864c5fb2191138e36a84e28dc31b4c370505d8a5e4172809c04f202509de0ff8276a03f00f480f50398da640e20b3c6d702cd405636c9014a01307f4804427f814609fa7f7c20f1fdd079602881e487c3014c1f046ff8daa1bfa380c6d50e011bf636a86fc8e071b5438145ad8daa16b20e2c03f038913f636b84fc89f71b5c27d435d8db20d72280c6d70a0113e636b84f889ff1b5c27f46e38da61b8a0d8c56b03610ebe2b483ae8b1b159c2c64139809e04e2066c04d0199030601d80c0824f00f4093458b8ace162a2c4c5670b11161e2b385868b0b159c2c241c3807e070a0e5c03f0395071e01f81c6839300fc0e443c180820f021e2c04107890f0e02083c2878f) (ReplayFast.packedGroup 6 0x4c1e1fd84e0a60b037421480aca607022c05652f182864bc2980c6b70a6244aa97fc3e707954bf62778a0ea5f704fc84f812ca4ff083c04251b5827a46d493f52f981a2469a97bc08901a2031297ac10f02714bce3a4876703194bc607e92b6a5df0e8c25983caa5db041409c52eb84123fd2974c895112602128e6c04b23994b9e00b801f01090bde00a801d01090bc617b82f10d154b961f3846ea377423c8dd51e9828a0b9c7fd91e9023d4b8e21680aca5c3011c83252df841e16c2179c12705e60be434552dd8c3e161a96dc435078d026e0a191b88133026404d85e2a5b313145da52d787fe053c26284e0a5ab0ff41e152d384ca031a926c1fd24991ca601a8728a5a30e8c2bc83cc815f022421480ae976b053c8b14b77807603b40424b718892114c2f147638ec2058c02d87630e6a02b25b2c3e507460f2c1dc87bb0f8d0ea61d483c484fb09f45b88b770a22144c5b2427d976a2dc2138c27104fa178a39bc4ab23a110be078842f01360302058c0b10e6e45e2967c0ff05d2046a966c14f098a04e2392c72525971e8c19852c980920fa42bc8725258f1dfc0e952c580fe020c1e1802d024d4b0e09f8101213e04aa960c4cb022204e295fc1f306614af620b84fea577009c06652b983d2069c0dd51c1827a470295bc18f203604727f3c0f71fcd4ad635181c6a567323c2bc8c9aa563400c1398324a55f027481d4d33876e35ea67cc5db255d325e02780512345324e64b8cf91a660bac6494c8381a6320a957c257233a0952956c601255719c43734bc38b2a2f0a954c42901ba02ca953c2e7028a046a952c13d24ff03f40954b9d87fe13a25cac567172a49fc1db8b9d172f16445cb4b958b36164c5ca83b717994a8e2b38b0d16221654587528d8ee21e7419850afa51a35ec1f58d8a83eb07d48578d08a5430bac8bc529f8c9e16aa94ec143193d0396072809501994a6e01f803b04ad4a462ed86870ad619c412a825124ba4a4294cc0d9252f022c055519d8ad6467294ac15509d14a4e07180d519054a4618081c696372c6c58b528f85d62bba64bd28f192e0b94646528f85ce0ba467e41f583ea07bc67b528d87de0fb46ba528b81b2038463151bb8e9246ea944c5d10bb21172943c2f524c10a6e316829a9a17342c69681eb1a31342e0fc81ef1a1549961fa9264a50b056c941c3f509d14a061308c869507179c541527f8ace2f5493ecbc70b222f3a93dcb6f16d6164c5b44b1b8b222c6a398c731031d49e68f28764a4c315ac9304c19a4f230642cd8c1ea4f3164c2ca8c1a8f273f843c952778ada338a93ac13f025949ce06f9034a4e312ac577526f880616c2936c53d1b0949ae2b592698412071a933c569078549962b3856909820f8214dc2610535497601e925c92a7342465282e91a7925361fc83c292930fe40788435092123ae2b3807700ea00ec2d785d90ace01044a6894912a6110c2c888eb18d210b46bd5263860e0a2a930c207038d497e66e8cd705d2322a92ec107012e40ea92dc16f02d600c292cc60b0d5240c2830c3f720c1494e02392531bb9495e2e385cf051d41861019060a4ab0e9c1e15253809638147069251829e13241fa84e4832b06543b387490235493e0a4901ea49b06a40e1524b83fe08342c5524985a21af419242d785ae08ac1aa52478c06095a901c691240549161cc86530729490e07390ea8c7f192c31f85e290771a2441d482f8bc208ac116882ea4831264279523f856e195a91ec207039548ee2f7859321d948e63a087628cbf40bc377465d8cbe171c32e52378bf6121c32a5235829604e290fd21f0c5d48ce1e4846908b920ee280841d107548c61ef86bb099d1e9635887a4977f1c9c5df522f8b361b02916c84b0fe21b02915d2010ae548a62929116a44f0b2435f8324a44b480436052238fe21b12910c6c3243f1fc440c521d85a20d5290dc1b50e5a42942b95219a2f640c2170c2e10e55485e10481caa42b0ff41e3521385921a2a908c60b0bd611ac317520f842e0d22906c6bd0d152a0e30586a90b362a0c818520b88ee410a904c3b1088543b6426884b214a1fc42b986c3036643b233ec67d05fd47f68fe884ca40f1fdc40b5195a32a212a902c59b0ae6480436152038b3615c2900c7f71059442e8858832a3ff0b3c0918300a3fb1ff431851fb8d360d8436e51f9a06e1bba8fbc49d1fa92a0e81b862e94fb2a0c53e8a630a0e29aa53ec5030a2229f2541ca6514ea142c54151bda37a0f028fac265039d043e088810f0d15474e206862723a51d163e78744a3e71ccc3db83caa3e3188414551ef829e132409c44458b8e175421f443d888a173421e476d81c21db423751ed823647ae19891e98f461d328e8c3e5074604748e883b8a3cf15e40e851e58ea204aa8f1c25b019947862e785e10881477e17a812688cb1f3c3ad445f88be11928eec61d0e050a6e39287910535476e07b8490a3b33c7c7dc51d7825600440e751d58b8e175422051d38c0645328e8c7c30e9d473e0ac84e68e77023439d51cd87d21c9a8e5c6bd0c42078c2c351c98b9a178412851c78c02471635186e6865310bc21b85e286430ca433e8320a2b7083c8ad51c3881a11028ccc0e52331044e089868aa38303f48db51bf841200ac08482fb038d46f623b84e0a377046c00580aa8eeb12bc27047378eea))) (q (q (ReplayFast.packedGroup 6 0x14542858b82a7a311049e88442a85f1764345542d957e078c607542b8c3e1612a14d3490d15509e09292eca84b1a6436586b3892a1acaa11c1b3228150862b683baa83f00ec01e8180a83b0b2c1ad541b87de1c9aa0cc3ef08dd505e2c791caa82b0144029858c8efb073c3be8756a78318249e0541383520c9aa08c6090b2a1aac2be540f827e1db2a06c08b0e630364398419581fe050c0ca540b8b2a1aac36154098a8e120c9ca83c28d671584359539b85a64e6aa03c4170a4e13f2a02c229044a00c2a01c5f30ae1500605f91e11fb514962929396a7ff044c17e53fd893a1a2a9fdc69327e14ed634993b4a0d7189c83553f9876e480a904c40524114fde0f18322a7eb1af40f18326a7df166c9f753a7a3964e9c7dd53f38bfe47129f8c6ad0d814fbe2f6857310061fbc3c38819047616fc318423d8f0a08f29f6c5ed036a166c90285730cce42d29f5d20327d3481c31746b38d66208a9f3c1cd065a0c8a9f2c59518554f7605f93df27b94e36166938ca7c7041c09352238d26488a9f0c3fb07814f7e0cd812527854f7630185d723aa491c94d81c11fd14f6e295912aa71b087c9c653d98b9a178412b44a7894e05d29ebc03f0076093a312c175020e06221bfc62506fe16b29eac0bd016e03329e9c6ad096d4f4624183c2a79f11dc8e153cd817a10f29e5c24f02f60bf27fbc5fb1fed4f2607780c0a78f06fc12b53c583820bf29e1c0bf03114f062ca8630985f30bc2c98c38a77f166c61e44398cf61402218c4310872178a902c5e724094ef62f3859b2406481c31853bb8baa10ea9dcc60d0c614ede0c480ef21b14ed635686c4a767055409353b180a60f7401853af8c4e0a2a87bc5d70bb6178487b53ad829e04e28f8c1e323e1459635e9164a757165461653a98bda08f241dc43d0882010481f44a78052129a410c6cf092e2082417c82f10760d729d3c20f07ee16d29d2c2b70bfa196a9d1ceef0472371233ec66d0cf9446610f9118a74342943fe8573046618c29cfc14d02714e760f186bd23960c8c2c7832d0d854e6e11281dd03614e662f786970ae54e5e9ca925b09f613f4252841d00614e56251841b09f14e4e2089391817e4e3e3018442a71b06fc0d8538b8ace245481d4fe989123fa29c3d3870d1213e29c4c2fd2392093c0bd84fea70f13f427c867309460bfc0df925aa70b496442587f10b361aa436053838c32149c2315381a32a49629bfc6910d2e2f6a8fec60b0bce49642cd91fca0e318848e581e30b1e41c290ec22124394df610e85fd0bc54dee23b9196a453127491448298dca17344145221a44218c29bcc365042a0a5c3d390d310871e1c421502fa05e40c2247c48d091d20968fd90731049483e161835f241d2f0e2cd8bc2970f15845c340a58bba02929bbc3ff25b502c60f480b0a59307bc96442f382a60bca948c5c925214ade0a192b6a37b0fcc8de51ed828a47b286dc6d921b50eae02983aaa34f03448d352fb82024bea98dc1ef26350b5682382d4a6671aa499953758a724bc29b9c13f031d4dc638790388c8b0834322535188064d4235bc04f0d6d4d0e19a9342a59f0514967536f81ae4622968c3ed25a102be06b80aea54307a495048eb8b9223aa8f3c1ef23cd439635590e4a6db0fec272535388024d4a9b5c14925d94b5e2a092d6a4ab0ff41e0517983d245e2901c5e7240533e62e48cf8a3bf054c8ef51778d7a45da8d4c0d123512fb61028beca317035c8c5518781c6461a413c6af104d207e09e881e903b1abc40e427383fe09ca929c04524a50fc61f89254a3bb0fec93350098d6a4772089c03f2011029608980a502e94d26167934885b340fc16c816906b5453e0e68322854f0a9c8a75369882213f22dcc5b70b7246829b3c6bd0b194d9620184e8a0fb082c83e5363840a070a9b0c4010ca24d7e10685b4a6bb0ffc27246458c8a092415f535b8c4e11821dcc5fd0cb1002601c87bd0e4e00241dc535981d243aa9abc5d70bc2119a8d3c42d234d4d562e385d704a14d4e21983c6a6a319342da532f81e24cba9a7c43526113f9e1068fe68147029405185e2a69b03dc1068651057d4d2e07a8490a6930b3401850e3805e0712843c619081a17ec2f146b78296421a30bc6b70c2d3ffe8718fff02db05b40b4903aa68f17ec20690cd268b09c407480a0a6870b2417f4fd9a31204047ec4291a12a1d44062800b02550a2614885d705114d0637186a31381447688e86010cea1b9a99fd0150d46173c373533d85a20dbc88e52c182964b0409c84a509f11fce82d87f30a7d4b060a592c122c613fa99dc67b06494ce619a9010a66f19d41924fc18bf608343288fc108754cd62f491faa6671a3c32f51b581fa46d2998c7070c2d4cbe21a80c0822b4b741f04113822a044a996c42b26570224995531b84ca4c6a995c0d101594ca612285e2a64f0e8c97f53258a6e13bc291532380720fac2c05321831e1cee39d87648e631cc4056531f87ea0212970c13f25c14c763e78066a63715e40ea531987ea0564260854509c14c5e1ff93168c87190c2da425982b213a2127c24f0b9e096298bc15901ea4b9a98ac465079d48363ab87c907953f667ec812a96ef05645bb42d58056079416a920ca62710ec13e531187460f2a987c15b261b100c2725279a4f20632985d2f302354c261d383f10781) (ReplayFast.packedGroup 6 0x9242f153c582ee4f1404253d3a7a61b0aa11d00b0311507e0d0852926d150160d0839ea7f3041c9d953ef8c2a16229e9c58f091e19722d4c5a90d7618541eb8584a6d3121c2ab52ed865a0a541cf5225a2ba26aa89ec529227946868ae89d2a2ab02dc209844089730f2425c514d82e2501a40ec59510394506313914c97ef007c5fb50c182e2507c0c28fbf00d203027e4c765032110e6297841708723f2284cc12700fe071a839c70520b318043724d698b364faa60fc59b2741306e30a910897ef01ac0934b858416402a5a8c079057d2cfe1ec83ae965713a426a4ad795ae49620c9c4110f5a19cc27c41918322016c0c94b098a324da21a4c21706c6460483983489583166c912920295031a4c860457b8b2a15ea510c6a920b5273e3498495287926ee2b385ab1b39269e089832693231e0c86949558d7a50aa1cec295065a0e724a8c1b522b21ffc17748eb87e210ea3d6c5ff0dcd1e4e1618217036a0d3c3c982ee8be3185435e91088b430abc82c432f85861aa416fc36d0c2608648d042dd944228742f385f1092e0b7c6b486a90d260cbc1b7933d05a2443c99f8991134e26ec0da85a1052e481416e93ee865f0cbc4e745f185be35a41978a210be21eb4a3a8a0e8f5b166c5a387ad16564fe48528fd110664fec59f47ad8c161aa42ff86e70ce6445c28c87990ddd17c65fb947516a10cbe6b486a90d261eb4507832f143a157c2cd85f10586208441686c08be31eb450782df0a1226ec9f989e2865f1eb4507849705be35a435486cd0d2644b460d895512a2157c84c8b090586208439588490ff20cbc54086010be22b041b688ea8be344cc152821d170a09442f89422865f0d7c19748eb8d9a157c16188230f52483c8188c1f1502184c4758b84a13344b49f9850917091eb66b487ad06d6288484c92588f5b0b7c6b486a91442182c3d689bb0586450450e87990dde14648aa921b8926428a8aac55f0d521b34349872b0ff24fe44f151418c161aa42ff86e70ce6445c28c86ef21331e6450e4a2194420b7a60fc55f0d9a208c395884b0ff240c482590210c26307c2c791cb158128868968a2091d744cc56047ada25a23ac84c47998b3619ae35486932459168e2f89141204206cc2c793550cad168635486cd0abe166c90d432f8586085c35486cd0abe17cc0da872d0cd642943c287990f5a4564869823f05da0d242d185a101b60cbc1b690d69ad335a4513512d8bf21c34372509985920cd435191c706020bfca13905d82260c827b5c34f1ddb3f843fc48eb893a1afc16486a311d535ae1648335064535a616f8ae38d720ddc382912c95af21247e6920e94e3186c36b85fb28090b7e16f8a24943f424c09742df85be0dbc50f4a4f8bae095250fc2df06d651ac82e8693144e1aa41ba89a7139e184c818884d1092429438e85152302278c4c880bf272628741d885ef270a15d451081b310350b7ea35947505bd280e30993328b73077419142dfa8f6520416f85b90a2a280c24a86cb0d26273c4dd89e306da0b0c4d391331322460441f87f122a64feca0b8a1e8b734174a3d948105be51ac28a83350592273c84c89e306da0c8c4d3913325d90b7e527947b0d520b7c4e789a7137620941b082c30b710b7e82e948109ae51ac28a8f8f0e2635ac16f85190c361b5c43b887913c64e5c1128ff685bf5204527851505be280a527d05d290251ac84c8a7085bf1254a4084d728f61aa4365905d0d2635a47c786f30e26212c42487e10fe2208c38e93d3276a04a4196832105be20147b58b2b06c22b8a16fd24d1dda0b7c5278ad6a1330cd4164866d0cf61af433e8301284e0c840d481fd03ca105c27f8177073251fc1ca4a71866a0b24a40947b0d5251ac82e869321324ce4191942725da0bf401f81bf272e1464379841710964b048aa8a71167d52162c98826a1e743cc8ae54838bfa09528aac4950fc21fc49e99155276952067e8946aa8ff0abc3894ab78b2645622bfc60f0afd29c619a839507321c4c15b82af14e22adc85fc363042e17dc85f547d8a42280aa3dd05d144d51e61b69454a8ef459c16b81e4a8eb05c48b6546d86760c92976c33525d945560949154a0bb0ddc82e946ca2131ab424a87e10fe212d488493fa949f293c8c0c363230151ce161913123f551c610e82a523e151be2f38810a8db2894a35c50b141d51a6079946783fe0afa976d3ff024a4bb499c54658ce2518e08982fea8c31ae41bb9330a3570b4c8d5545fa42a0f1c1fc865891d71b5c84c868b0ad215ac83688eb24b551762f084fea8b700fc01e8304a8b31a8c909512b8a5e44aaa2bc61908f21962a2ac6132061514e35e90a8a8a307f40f2502f8c1617a4817544fa49e0c92a26c307049d4df630d937ca8970fec2745449817e0612a23d3472191028e0518174a88b05c47e954418a5e0dfa7e4c52f1f9150162088fd520da128c25294050bc50df62fd847923850b2e165837ca32f11e4206843e9fff04a4a20480588f2465a16cc2cb04423ffc40281bf05b1510e1fc83c69e7f14f479f5441865a4042547ca890b262a3a86fd3d908850df61be90de86730b240928339060150fe30e8584a87b1ab48c793faa29b1804956914ca8770fec1e35439831605faa1bc49527a550d62088440847b08f442051538ac2454aa19c5931735436e35f90daa863)) (q (ReplayFast.packedGroup 6 0x161249acfbf1ba224d42858b49230229da49acdd10a2a08c449a42d98c060b627dfcdd10a2a19cc2858a11224205c447888ef1f7d2d4e19a837516a53ffe4998a2f1ffe0b748ad8709222145961fb82090b69456e7ff82dd0a5628ba051c1a10ce619c433793dd27be4f0c05182fb22464e241598fe896a719d433693f6950f45949288fba926b27949bd899285b34f7416c4933a3aa428c6e8893528ee456c4998c2d16a61aa4309836d2062212438e851523022e2c5439409249524ce49a89330e222e367ff82dc9513012c024857e926724d48ea86a30e262a244998dd0951324d48ea86a30e26428c30886ab22b651dc6e8867306d62a24416882b0e3a3f0c28a903117262d6488b91810a8e448c5464a89926a0dac8ea86a30e261aac8ad947721461a3454494e718612a2630886ab1ba21a3481888490e3a1454a748b55171a4604a048a88a9d31aaca73c5950d81456e8ad8a10a8ef19b419a836f22da35aca3b8e3903fe05dc1ca4935a9ce0dbc49a50c18342448486054e7926a19b46b5833528ee07fc1cb4935926a374449f924a926b374449a924b8a220b7249acc0106d647546e886710cde492c2858c0717fe24d482588490e3a14548c08b7914ee4ea69ee80a2a497142c5a451d58cda3ffc8ca82dca3a719b48cac7092141428e4d483752145456e2858dd0a27b17dc4c950a39ffe0b746e88933127d400635590f5104d3ffe2888dd09c77131426b4e39a67a4ffa25bc68d0cda1f843f884b71ffe1b126e8c6a3145930063398fca927f0684815493383ae145428589330e223002499c711171a48a41da41d78d46075c4998dd1145a182c354913d127d374638486a303ae290a49fc5e70b36539249ec3f108c124ce0eb86218d4628fa0ebc67303ae428c29381d6876b06843368d6b066a4ce4a70936b03120bf412393fe85f3149c88b423d8d52465451041d78bd2142c28a86290cda0ed42c7893d0b2a166c5bc8933126a2ffc31082f905f6048c09294e1127e075c14a8a77015205ec89b8b49042e46041b1823c8c4306843368189278602f419a94e105fa4ffc1028620927b0ed42c7850b0a2a300c5bf8591227a302c19a81a10c5219b4a70893d05fa06249e18113040a03bc310c5870c420afa49ec93d128219b417d8123024a24fc53d81d7015205ec71d913710822d343c2821706c64ea20ebcdd107e210f40eb8fe90b8e07fc2c34dd18b0a492c7f491d483af110c21e85d5207e3fa40eb8586927f4f743019075017e4f648008584876b17a428585150e1218a434691d3127e300c60a894116fe24f40d0860b227a18c440c88170fde1c742b893990dba0ec41da84ab036638e41c782fd024a38ec21e854b26c23fa47b18dd11d9a079c06c8239028e20f271dc0bf02f629ec89b9181169938e6a7082f91c76456c71c54e58c624f3640c87f1245d474e38490e90d521a34360860b0bd220cc3fe8631227b0a5419a94e0a1d3142c33a86710cde50c49e6860d0c122afc60791d3221e44f453f8b4f21d22f8a9e6d4310a16301c2f4868d279a20cc41687fd0e3a18c431786dd052a11a49d0940114fd4f36603868d0cda4fec5f186c1128e251431486ab181e35ac19a933903c2076c0f194e1026a04dc14a8fe9207e4ef488683b1279a0afa5eacbc517aa164c5e6527d978649f2a71cbd717b6166c5e454e183420e52a6fc5950b2230caa6ec7991441502689194092725536e1fa83e0a9b302740ba54d786ee1c0293fc40124fd535628f86b120b5534e3829038a9a311a482151d78eaa1dec8eb54cf883e4c22a66c18f2997424c952510ba1ca164c88554c994e648a453f54c7881a531623c843aa0bf11e430c905ea0d3089c8345019a0324a62a61d01b023d52e62fd94b8a8e303f43944ab78be62adaa32c68728c951663699458a8430fb4a104ff78dae3fda9c1c47f270545ae1ba94708d3b1a748b5457f8d5e15fa8cbc5fb232d408634e9020a6ff1a749bf51598be64562a58c5f9296148ee34b923aa1db1a4487654c180f616d285ac5f322b206d485a54bf8b2630c2a12ca01284a284aa5ec2af072d52ee13a85888147068405f86032786061408380a2a87f1ad4a1f440f890e110421e91d5081e4b5491b54b9890e196a8a8c5ff22a152de1af8a9ca8ff51fc1cc50e9a30243a49fd54b58a5e428a1bcc379225552ce2ca8593161d48062c98a8124024102a58c70d22a1449603e9124a95f0f1c1d754ad8a1e2e92a55c70f0dc9487e3048595243d52a6304862ea94f1fc482054a5946a165451d521fa43e4102a51c1a120a314a4828518f8abe463c9175487a0722ba28bac0fd22e91aee35d9486a9431864230549f88d617ac319549d8c1618baa4dc40d08855266283851314b944fe30c913ea0d71b5c83545a18e221682a4bc6d7082e41ac27f816b207552560d49268a7a71c44196833f06824f4aa40c1a12901524e368861304322042a48c6a30dc519a68ae8b7a89e319a427886d1042e17b4408548f8ce64af2917c691245d45063699140a91b1a4460f53bb8bf6121c20183fb277648da522c2171489522e107926ea90311fca4054898c0245422d0c4870b410a362f0828ca90f0f7c26c50a78bf21c3485354818a4e155aa3fd46b02b61552a3dc1a1073116862fd85a0a8d715549ae8556a87b057ca0354278482) (ReplayFast.packedGroup 6 0x4752276c0a30c42430424485ef0d52157c426884b0fe224d4a3b84ed292627221dac6a313fa44d41ba8b530c4212244fb89c90b26183c1da8b8d21760d8c9c4898a876b0ed48254b29a45a412a4c1c9f10a4227ba49fc61908b924e61b691fc91d72ccc2838b3490a723ac9ad4835847e036c11d480782560d36965875883af429481040a383ae1884a7b80a305ba1a8c4038835069a142440489ea906b075c310848929f21a8c51d4809890e17ec338866f210e4f3c206920b044e4f541f894a0869b075c1a686a313b1201e0eb834d0d4627640eb86a31432168633985a08fef1aa42c9922d20dd1e6630a86f78e2248da2d1c3d908b90ed61da884a83af1884a7b80a305ba19cc7e580a30c42142ca7b82dd0b4624fc38881d71429168e05185150c421aa4285834d29ee0b74244836b06de1bcc594879929de2d2a2d0c17128ba50721dac7f11012188424486750cda52149f390e4869b1884a7b80a305ba1aa424486a30cda0d341da89af06ea2d4c6b58a35039a164c307857d100e20243fb884b150228844f585a114750ed631080a30d520ed424485ef266642ec19a88391f861bcc1b5860b069a53dc16e947b0b461c442d58b531359168e31094f701460b743548489076a42ec41c8fc30de60dac2f793330c16183c41f834d28f605cc388922516a628c21a6c4890c420ed4354836d0c261bdc424871d21761a8c1a685a28e77051c0cb906306610d3631094f701460b740d0836d076a086435486130dee21247e6834d109a1e2438893c3052a45f475a819101a61cea25bc41727050ed635184890c420ed425b85a3a9f228ea25bc3b50d46188424480a329ee0b7425b8853135e08642d194ef13d5168e31086a90c261bdc42690a529ee028c16e871109121a8c346866d0b462a0434e9021133228d4119858f0c2a20d42c348538e2248c225bc36b06da26bca6e8a3b066a1c44a5e43b58c4253dc05182dd0912142c1b184b706d60db41da94dd180214968828a14876b19b44298851131e260c6b581dd0a4a0ed225bc621014653dc16e84b7220a12dc31080a30d52122437987990a2a142ca7b82dd1fee2df449d893922ad3fde31080a329ee2ef660082dc896f188435486f3014612243cc851506c6142ca7b82dd0ce612dc7e58a78896f3004a778a5c8847068438886750ce619b42fd8fd52452103c9e2817b1fed05ce3108495096d028ea02898b09121884860842302e653dc339833529f22ef448c891701462db42868fcb17614e261b5836d13e6268419a82a529c1108e86094ff0d1a1884a7b94fb27a65014a808a65100a188419a90a5091217bc2af86a30d1a19cc13e8b67271206cc9cc85750b26108c5dd949322d62ab2a80c71127854f4e354883313e6219443493d2a9f7501415b898aa80b53eca7f53d38e224f4ca0254fba18212242f7868d06c6430ca7d54ff82e62722a7dc621218212242f786a90d1a19b41b190bb0cbe20e43078fc30de60dac6b589a103c627da9e1c3352809441638893c282e705cc860c6a313f905ce99e898b226a188424485ef29ee157c33a867329f605cc88290c11559441635486cd0c260854377884d1022101488254fba9f627c428689dca9f753eca7b94ef13e553ee89a8621091217bc354868d29f61bbc999884d183e27e2a7dc60b0c262abaa7cc6a9144245ec91754f78c421aa435194f729f253ec4ec94fd8a222722a7cc6a3109653f428894f8a9f753dc31086a90d461bbc30994fb0a2253fa912d225134553fe4ec9135135d53f6432886913fa2724283910713e153ee8b389a0a9ef188435494f71096212438e848929f2144c28890bb13ba2194434850706c627c47df898aa9f31fc431084890d4619cc33689fd111a2244820922f0b1e164c51d8a350a06143c30a91092152161450c89eb141607841ee925b1fa953de31086a90d4641bc377861329ee28d45a989aea9ef188435486ef0c2653dc5a98511134153de83794f58a2227daa79c711290153c61b686f4a9df168438884870bf619c4337908721920af487b83f124154f0e0d086730ce219bc33685fd056e4f5c1cf82f1067e0d049e19355091e123432b94150b6153b62858a168b4717f415b85a2a2ef1aec1ef911522ee04dc82654eb8cda4cc61b99330a78b121c2ad50cd88f2103430c90cd08ba4f541f89196a78717f49aa865aa75319c43379086906b073441a47a18ee61e82918c33506ea51ea310c9fb2462285c3108511275128ce2c88a32a753300451151578ce219bc16c93a8a1e719b48ab833506de45b40bb90f2a463456c31051d5866a19b41b79477267235ac8ea91038c3e19cc336852924620f7c26d9102a3ab4dac71c515b8a1627ea893c60b0de94446511851113f543ce71c8d6aa14719b48504fbf817e19cc338866f0cda4e4c7ea912305f60fe417883411f7d3ffe2c894a89fef0cd45da93ff064d12262448a2a9ba314c489342fb817e448c9c983f91ba2062417d81251f7f41d41274dd1833206749e24b8d907e1fc4420880b0d561a3433a866d0afa4f9c3614489891227d2499c61b1fed12265c68fff0d5224cc244883f10721fc47e190a30c261bbc818836d1ba22844a3a89d09ba31aa42908a05126b1a3487944898ce63f2c49a4483a2464e4c9ef8483091201041f883c300464f74042858d0406)))) (q (q (ReplayFast.packedGroup 6 0x1884244859b01461a3433685a106c642ec41f87f127e237444f745a189da0b2c05186a30ce652d413e913314c5149616589f289db430431082cb091205cc351835709da2cd4556827d0b3617bc20685251032205c3f7871d240642ec1d8836327222992292c60d0c6218bc14a829708d2500453244ed82e64304165835711d61a8c165835704fa1494244862121820d5c276452586ae430416584890d46149485d836314f9149635184890c4243041658357108226843fe859b0bde1834318829714f913b630180bf09d910fe23493d9087d13b62cd85ef0a0e2aac206860d0882110c23483b127d50ed605f83738c06437a1abc0a30ce652d2165d1d3014505ce2d090f301461c2405182cb0c421224351868d0cda05cc1ab8bd729c62acc2f3860d06e6405488d85d714d61c0c14b863110321fc49f88531174d0d5e276817301460b2c33a866d06e640541ab911b05ae173c2eb85e1045a05a438183b50a0e2ab21dac9f91316183431084890d4619cc14b827d0a0e4ef4486890b07620ed401844ed82e6028c165862109121a8c33a86730cda2ec44848907155618341b9901506ae446c16b85cf0bae1784116816914c600c4381829704fa4ef41d883b588760bee22583ae82e753ac051c0a302e627fa153c5fd054d05ce05184ed0cca12240b98515076a142c85d86210a220b7417d80a30d461bdca1885250f320dbc8744525814625144a383630a491bde310851117790bee051867312ee25e45cf8c111faa44845ae8363152e0cd417d43b58c421bdc1da8173107e1fc49fd866501461884339850b0a220b743ee8fcb17c51f7605192292206303a37bc68d0c4220fc3f8817312690ed60b9868d107e1fc428a80a30c420ed449a8b9a8ccb2024310851105ba30044048665014650c2332c4790cc91b260d5822e8ccb19941d893a90bc2224a332c621159a0b7428884790c421bdc9d485e10bae17ec0b980a309121a8c346866d22462a74a018801214a1f7441990410d921994355832d095a310408c843b07e24ffc2c64acd8dee4ea42f085d70bf605cc051862109121a8c346848724521104566871117ea52e49fd824310662a748529402959b48a4275817301461884244868d0ce617bc2b887ef214a20fc41990bb27f644848918b4506c6532237bd3a90bc2175c2fd81730146188424486a30d1a2b3460b89470bde2ca42b890a5106614449fd82dd0e222f8c24386f7088252e405e8fc109ba066c9e24b2981461a8c5668c17275217842fd86210762492c243843a959b142c40449358d561b02449c5fb08751e664498b6285b314244ff417382e6122440486210b26028c16c8b9b0a2a2f4a16cc2d9014627fa211c5fd247d0b6640481730a2a0ed20b9c489101218842cd80a3084605cc5ec8511184905ce21182d909122024310859317f2108c16c8489101218842c9858f014619b48548799176e50b40b9915d17c51e6640480a30a16141c5e044238b1e108c3cc842301461884244859b0b1e2f648e58acd101205cc8ae8bf08847122431085930146166ca778c3a85b3188424485930b36028c16c8c3b126a121c8918422926b122440486210b26028c16c8bd30a22308a16cc66d0b1e50ac31084890b36028c16c8a3c90271ab47f242d987e20b62404c0a309db1a8c52142d9882e17eca62417389da05cc24486210d5a028c49a850b0a22251c4a282dd05b229fc4098809182124d605188938a162d3a276c17309d9204e2f7859b0c1a0a5ca7244ed8146120e44a89db1126441a0b9c6210d5a028c24484ed27f648bc2c781730a161444608879905b905ce31084ed27f6163c24486ad245e028c339866d1faa445c0af8519090620fc41c8c1b02e63f844bb897906d6204c7df8a968907460428882dd0f32120c54b44ed8912028c3108833105a20ac852871d0fae142c8c0851105ba13b42c7859b0f3225e454b89771f7e3042276c4890bde1a342b89399076206cc19a82fd007a12bc05186210cea19cc336936b064e01440f084ed0a4b455c53f44ed807a1ab488b84111faa14647f283c9075e496a1dac3b5014627b21dac9dd076a142c1bb90090a5e27821dac6a313d5076e4ec836d135d028e27681db014614643398525076a445c4ef43b58d4614945058515076914960ed83b501461884339851f1f960b72276cfd103b713b431083b50146076c28e82dd0a42146435484890d461a3449a888d112226bc505852528ee28d44ec859306da2ca249ac3b50a16076a276c3b503b61a8c5a984ed0a1628d2276c66d06ea35ac0e684890c421a3427641db8c421224346866d03b626941ba8b531ad624d450945258ce6440c23f917683b71a8c50c8b7d066a028c28c86730cda21d44388525139a43cc8af902906de45b42e785e1045a08ac9248d6b021a00c471c81db26d605ec9d88585099e0ebc9a884412429149624485ef076a1884346852496fb0ed431084890d1a51dc5be85ef139a14961b6918306c64e144c785110a4a0b725bec6a3143124d60e684ed8b26400225cc12909710ed605183b50a3a27c405183b50a3e10167e889ee876b028c28c86210d5212242af8673076a43042f784ed126a2684309836d20622134a49840509f124d62769475139113b61da89a10146260c31086a90c2627c44f984ed20620db44e490f30e22) (q (ReplayFast.packedGroup 6 0x468c80183068f2f30fc3cb8c250b92176c2b3856b06760cd40e38c1704a230d41b290b0986b2a6c2c98a92985b1e9c8fd8a58971340f45c44c258f2e30fc2b38c2d186a1aac2e4832d0bb615ac19d8335038e305c1288a8d0f4e20fc9118bca8f2f0cb461f82b50ace0a5419a838f056e305c6128797151a0d946af47979ba2164c4e987971525374654d8b610f2f0d943cb4d3397a6164c5ee416d82da0d6a61fcc370ace31042c98c4292a719e434385670ad60c9413991a28e6349dc66b42b5947a30fc4a9856b056a0b6c6e88d3d0e624ab40e4897e8e63254c6e88d3d056a0b6c33c86870e620c8c183897f9a120b946ad47318e620dbc5b1873112fe254c6e88d3d056a0b6c64b86790d0e15ac2b48d5b05ce0b941af8ca51a122a741838cf9064e02d48224c1fa49e324a591cbfd153a2c661af8cfc856b159c2d582b49627325c34383570bb617242b5867105fe47fc2d0903b016a095215ac953192e1cc433c86870ace15ac3388b1312fe2c9418082ff1632070459182a51fee0ad40f28149010a0c8c1c4936b217a136c6cb4b238e62176c8af8b6312fe356c4a98c970cf21a1c2e485670ad634b412a929119aa0d146b8837503ca2b441938c3b020a025481d4b198ce2254c34382ff0e6228f433c856b153a51940e28323040a0dd4696829715a12c4e6ad8953147a1a1c2e4856b0ce24ab436f870f16260c0417f81c501064a546ca4b13a55a159c5898b1914a62c8c2f386090d221aac9d0883320822be24a9c731147a17242b38671066a49842d58c3f1a12254c59292ad14a6356c36f8233071e34b24a9c5670b5628f461f833524c2342439885db0b9219c48af8d5b17ca254c3738bfd986e06d454e49539ab6176c2e492ad04a2095c4c08b63070249746b8834519a91cc651e85db0b92159c2f48731065a0cd493085ab187e254c34d915f1ab60d841b289d316c2296430486ab04a20a549104953987e159c2d59261065a17a42ed85c916262c6459186970c1226eca05838f1066356c1288c1f14a51cc63988bfd1ba2430469e8ca51a66254c4e24d338bb615ac2b4919d038e072469680831ab63f6c8f482e707822ba46998b12a18330fc51e507f85d247b25fec687172719c418047318ace16ac39847df87120c8a398c7df179628f401e8c970db6176c3388c3f217a34f429a81a1218233c40a3915f16b20d8458991ff20761cc428a8b928e63021c20f80b70e6231a25c4cbfd0a0e2e225fecbfd0a262e0a3eec5d90b921f72611cc230a0e303a3efc7df0db628f433c86870ace15ac9278325234641fc1ba827303ca01ec03f8127004a041c0668c3f217a33046968cd5190e14d40d080d5258633c23efc03d192e28f42f486db0bb21a1c2e485670ad219c416d91ff05fe40ec0d985ab187e42f49cc8d3d0a6a06843fc87ef19e21f7c40c903d21d250c405b93d0a1d32f745e98609282218c40f690e8a07b15ac2b4903ca1d3037c39d5003866a19e42ed86870b92159c2b5832523460dd4a32900303c943062b385ab1ab541fe33c8687064a468c1ba907ea17b1c4c4dd42ed85860d8417650a98b924aaa851c1b51a1141fe1019046a0cf01f403d85ae950b11ac5425045820a00c261fc567187d40f692d906c980f146c6034c3fa07a166c2c88c3ea07b159c9d58c349fef19e42ed86870b92159c2b58ff6a03319e4343827904ea0c8a80ac205038940260da8a969fef4ac48d1479785861a7c10b81b521a61e5c1764fd787f211041e24fc199c6317c66680d9028640627dfd1ff016a40ea7dec10d255d38e69668d988afb1aac348859321ea15f26e8c5670b5530ee9408d1897832f045114c258bb6457a60dc4010de1305e5918b130b262c62600cbd917ba166c5e54bf58b2a28da5f8c0d917c7050c0c64bc185ba2f025ebc3c90afd2ef61ff907e8aff41bc81e857e976f0b74511490b85ba242a5d8c53d1f612e9e8d58fd6973719b43398acc971b127488b4935882e24d25bec06f00d613825a9c61900a6013420690668d6b1aac7de461d8c3a1ad4a0a4b3580d601bc27244478c3217342238654966700fc9754b298d564802566c04f00a61362279c47708790ab615680c4881310242794ab380a64c7a556c40d086a0e9c2304aab829a458a165c6bd059515d64258795109a1e1485285f3042e0b0c1af869f036a456411d82ed106a0bbc2ba83ed03f242f2532c40d08ee1182380c52b0e01298e1b1821706da25e63098660928b082c15f4359819a43ac1ac49358c46119a380c7090e0124261f983e0920f028c36b85d9083a50a2475c6d7285e1402449c35f26811bf633d84f50df920260f093669003157ca3747dd816e110a3ccc55f0bde411485d47218e420d3a37bd16303051bc62b385b0854f0adc153837502fa0e52351d0a522b1198637886610cc6467a330d0310cc21bc2332c3770e0a522435c80a3066a518c6b546218bd21b722d0c20903891496389839e89db025c01844898dae4ff21abc0a3007e00f418142cb822616348b2858682e7101c40740a38c4205cc16580a30a061222165c3570595122616e870909110b2e165862102e60b7435185111431122685180a286f3163c2cd943f185d05ce0b989f928c2028a0b9c173014619b427684890a4a0de459945258a4a141c86044898a4a430428384ed2182) (ReplayFast.packedGroup 6 0x31fc8588c5f011202ac1188a53201233fa858c56b17da33fc14e8d0f029a1dc43a48d4305d64a8411890b1012e333407f811b0286418a858c5d90b9210ec9e44d5f81fe357a6e8c14d0ee20a74687908b213a3742851c2eb02354276026820b029a423c2b5803f24c207145f682db0462317c8dd9297027a33347de8cb49ba305343b8829d1a1e33fc6e88c5f2013350c11c92a09ba337448048d42a11735d42b580e301ae03746918c7f18be2fb46e88d4319fe402611892a0853b1e446ba8201208e0a7407180d71a4609d463f479187c6402214ec29d061e32d409e9027006a16043ab92a4853b0804823825b21161d643ab87910e820a746918275019231fa14ec201208e096c2b3856b03e207e467f8d7b038a16ac1188629053905363a9908b0299418e1c68ce2a08b32d42b3856907c640245898d7b07d235cc1f084af103d40262b392df215d306e2b386290c5a16ac6bd414d9a1e1de4831830d029a306c6bd81ef2012073c0d38cff066a4982804cd631afa097c1c78d229fef03840c74c1b8ba235f42ec85671fde4b7c1fb845c829b0c346b187790ace0534030814319c635dc98c92cd1ae6009460d948b1af5306e98d857918fe075407391e2829b0c346b18779006a15ac804814d1af62f948228ff7034e33fc01f9261040e071488d8d43183631fc06a80d12145306e02785671f7a33341a28c1b13a53fde8fa81d318fe306e2bc845b1ae5053684e830d1ac6053402780490ef2083c60d8cff034e47d40e78c7f04b6097c0668d23002a025417b8c5f07c63fdc3914c1b841e15ac01f808518360f8c6ba872301ba038c851cc5f17da348a804c1eb03de348c8048d7aa13b0534027856700fa42740f481eb03de33fc6918d7b0572439a84ec0cf00fa01242b3872317ca4b7c6bd50638ea6418a84dc4af0ace15a42598d7729b635ca845c30f20c74a9465a5045809207bc39150278092011c687830f196940262b3929f1af9400e1c98d7c9fef03740688d7518fe01347f34be587c62f941f48fbf96e635ca776c6870ce20c048ce4e399aee153c6be4dd18bb2172421d91989abf050c08d497f92fe34f2690c0d301be31e267ec5670b5628e461e8a9929be428a67bc5930b2228e265bccad020a324264bc0df031930fe2b387110b5530ee01e856b0ad20274083803096c74254592c76503192a7654e8b63296e2c9261accab198215e465b4c258d0e0d5c3388fbe9847418c0c64c1fa56632925fecce519b215e46784be587da35da5c4cd730ada34025acc73119e12c8e6189009163d05b62ed868702d90ad62e885d9211502e615a80b90ce21b8258cd1591dda483a568c40315a12c4e1078c1a95a308343784a538ad64052523cc5f085635d23cbccdb0466338205cc0b90f2e083c15a85db0ace0cd42d8926108062c648af8a47153a3542523c0b9066a2c9493082b50bb62c648af8ad08f2f02e43cb8a5316260cd45238d5a962702e43cb85db16260cd46ad915f15392c4e05c82b50bb6172419a82b724c20942529c0b90f2e0ad42ed86871ab62c4c9308d0914a605ec1ad8b19153a2ff45924a9d953a427258cc5db0b92409a54ec36506c62b7a529c797017249846848d5b0bb61724634825704722a74529915f21352c4e19a80b8948f49845f28b24904b080c0f2473b88061bc205cc2b50e76209452380b90bb61a1c2e4867105fe457c1288b2515a32c8c5b148258cf21a1c41283870645291e39d80b90d0e19c40d082ff15a22a345234ad18b92176c128899a951b324c1b2817d19fa348411a8c5c904b159c2b582bb055e079239dc0b9056a1a1c33882ff0e76254c15b8825183e294a412c6870cf20ad439d82af0576411c191838906d60adc2ed915f0172209433880b90d0e0bfc5928adf06c6357a39dc5db22be19c405c868705fe0ad42e48251073e0e54388836b06ea1cec4128b25148f2c2c2888af8904b20945b18bfd163120963d38365107233f47f081b5241e2d6239dca8d153a294c5238a590bde209205ccc970f2e0ad431486790ba21a1c2e4856b0ad200fc05c919d038e0724183926b03ce08c419183271a7a195c696838b19f2356c6788c35028e1e343cf833105ce02d48228ca481730ad42b58c3f0d0e19c4180803f192e1e5c15a85d10b922c4c32c8d2d1ab63094082903b01721cec6118d948e771e5c33c868702262a74191823706ea31a45688095187502e601f8c970d0e19c418085c9056a174432b8c25020a40ec69e8d2d03ee1c4416d86790172044c191838b19e2037c39d85391c72365205cc03f0bb6172412a80b91711308e1ff86870ce20c040aa8c22986b07dc06f82a0984700fc2ed85c904aa07040788084857315ac01f8205057207125b9c5670ad213241f0497399ee15b468747df8a22144c5b94797945e1e5c2c782b50ace25cc61186790d0e0aec1578c35208e1f7c6cb4c3f840a0adc0e24c3592a6053c64b86790ba21a1c2e482bb055e41ec82383ff06460e2432a4c238f2e30fc2c782b50ba2172432b8711184630d24b9c9730b2625f2611c5d10b92163c15a865907fe308c03984e89847325c6114c35856a163c2e485d10cae1c4464b8c350082308e6e885930ace40f46114dd19446141c81e8c14986b0ad42c785c90ba2196423c8567186a159c69983b71aed30d6a198ba2984b))) (q (q (ReplayFast.packedGroup 6 0x34b465281f723d92c562b392a3163633dc2cd8b14999b333400391dd1909291e52380069ac7358c0034d73871e254a6b4ccd701f6322c65391e519c21d1c8514d63a3ba33aa6a1c20f201534d600391dd1b2d2c6e2b38b1b2545348e2f38d6899ff19e42e8838707261bfa67cc13d22e9338e2f98363218933360038c1b000e030c2e88cbd8bb224f265ac13d28e11d0e3bf8742993313bc259876098bf0e4c6354c3b8ba217642304c0d8ace303260dc3f924cd30363288faa948f15a496a489b8ad20f123eccd911afe12cc65e473d8296458a276c04f021a13b2043c08925ee1cf405540079aee226c0438d77113633e400387398bb217442314007913635dc0038d79010f150c6be400799fe35d460d8087196a426c0268007193230ec666889b0a6a4bec6068ce2810f33fc6ba804d000e32646bb889b0a6a00f4082903b010e025462f8a4701ba02b439c87d925ca35cc687c3f516e533fe6bb889b19f3152c6be4c25984a31fc4fe8c978a1a27c263fc5090a2a2862612c9eb13c2142c4ee4c0d8342226e6bb889b0ace49946b98c0d00a2343c6128d7b0af22202612cc0d184301b403786f0983317642e48671183130362e486710dce30940038c9902aa176413e8b9d08752fe65fc8c2117a2140c6064c1982fa3062612c007193200f481e4c1988861b9c13e4bfb809a44ea5c9c13f020249e25a3c15514eb0ffc2734a538ace3062526c1052075242608292cc9137172433886e70bb2172444d84430d0a13e413e489b9af2226c66684ef0bb21a1427c80071932176c34385c90ce205f46718d4306b61b9c29c8931168e2fec1b0834506c62c0c6b18d7d14ea0e14612489b800e326444d817b18bd226e0038c99053631fc6bc817719c614e497b90951f911e4629c93728537013461d414d8ace15a44844007800e053469a811903ee07cc6918eed19fd001e3c88d75029a34d40a28007196a03f4526811b0536038c4a98d22853703f40238d75029a34d40a280350ace15a43a3874b0ea216041f183e71ae60f84257812c800f1e446ba814d1a6a051401a804f1726294c3a58c1b000e31fc02287230ee20a6c67f82e9259e046c66680fb002206dc2768fc118bd13b62b58569007613b214dc7911aea306c5c9814d000e31fc08c86870ce20c040a681191dda348c0228d35028a00d42b5830724d607246878d7b04620a6a003ca530e96013c0a68d35028a001c67f803f1f7a333407f889b0235001e529874b192e348c3c88d7518362e4c027814d1a6a051401a82e9259e046c666800700223ef4391803b0ee2317c11a81b6992f053469a81191dda33fc9678ccd20324d6260dc0e301c2348c8018ce294a71e446ba877314a6038c06b908b1a4631fc6878be583fe09d48234a538f2235d45c9814d1a6a051401a8581009635cc52983f51aed294e01a87911aea2e4c0a68d35028a16040258a5297270f8c1f38a539f7e35da3c8c14d0f22333407f8d35149a294c8f64a4d829a226c69a4791829a34d43c8889b85ce350a3c8c14d0232176434385c90ad615a4338879118be2e4c67f83031a8633e411c889b1132496c2218a4d149614245244b938f22053408c85db0b9215ac7768b9304aa07225c9c14d0d0e04645c947918f2205e46714791829a34d40a281190f22037c06c80d31a46317c63f8eed007601342288fbd192635e465a909b22e91e460a68d35028a1e440c64a538ace079c0fd81f71af6348c32884010b5d1e460a68d350ed21dac3c7879119fe2f9416d8a5297cb053469a81191dda348c0fb8145006a15ac93581c9060e35ec1188d0f239a0a646b98261089a31fa529c14d1a6a04643c88cff1dda348c0fb87690f3e051419847918ed21e7c14ec14503e60ba4198414d8ace0a745298d23029a338c0a18c970ed21e446bd8fef1af91e465298d2303f2053467180df0286409c01a87550e4e2f948224551811202aa0a6ca531a461e4414e814d211e176434285c90ce205e46a18c5f08861b9c11b80db0156022463f845109f209f42a88d7c94a71e440a687490ad6294c62f803b012e2fb467f8d4305d605e46718143023603ec07e903b009e32d2529c14d211e38e460d8c7f011202ac1188a531f8233fa60dce391836053484e8cff071a338c0a191bb1f8308e46a14e3981b2418a6e8c27921d51e466e88ce3029a423c666879118be38e41c68d229c73036c80492969ba333340a18fc08f2333346e887911a4638e47e0cd4301fe05343a4811b05b60bac9308cfe9c73055c14e80f1007605343b8813d1aee32d41ff8ffd0d6e343c1038cff1a8608cc9504791853a00ec07f814d0e92082c3c8811b027a35dc65a83ff0d6d1e462b58bed0f21374666680ff029a1d2467181430236306e16d92610f2333fc1758d42853b05343b88035053a343c024908b1ba2348c0f58e3919c6050c858825b04c231fc0728c1b1c720a746878dd11a4607ac0248791006a317c8048fc098373744691829d1a1e00d4024814d0ee2422c0f58e3919c6050c6ba87912162098463f825b18361c9c3ea90eb00fa01e42398d770a6a13a2858cd7518361e4486b4e399ba2348c0a68771053a343c845908f0bb217248588c5f02f242a421d906d1c7209f2858c0a92012291c05950098ad608c411a919b19fd37460a68771053a343c845908f1ba2) (ReplayFast.packedGroup 6 0x33c2ed86870ad619c401d8bed00aa24f4681804d012a2f946a58d13034e04cc668835b02420f145e18305193a35941758345136104ce2b58bed1a06001c1d885d90b92497464e92a1046210ec060412181c2015465c8285000e15ac5f68d03026615b46c5820d127a013401d80952076033c3428687022e06e43a8876503220484042840324d906e602a893d009a00ec04a903b01f6016c09541a781c201542b5828517da340c49e804d0076025481d80fb00b61dbc3b9874b034e479465c41a79a9600ec0ea413381c215ac1428bed00aa340c49e8be51a26013401d8095207603ec6a5805b0bb61a1c0998355034e1dbc3b9874b037232e40eac3c5214632720dcc05b23c9069e0d3805d019e19c495c81b904620d941af80c10f5a2d5a099c285070201540708285127a2f946898d4b0ad62fb4681805b00ba34dc172928d2571024e0d3805d258d0156069805501260a142b58bed18ea00ec2e885d908ce04cc96b805501a63212099c0d3190204cc1ff8c848267034c1428b1b190e32140698007050a0174067809118ee4b442bc87cd0efe46b2048c051012102e602d805f1515024e06780d3050a01540a683f30896014c0498b731909024e01d86790d0a134c048d07d12a5015622685c9050a015433886e7000e013492e86850bb2114427c84ed0076025481d80fb17ca2c6c2b58bed01a6016c33c856709b202440498c89194232346478c9b0ada15e42598be68127016c02f8007095604743a3874b0f8a1efc0498bad179214341df4093800e0ec45c492d112e502466608d0914d632946ad8d8309660bac8ba405594ee013401d8095207603ec1428be5163615ac5f6805500b6017c02e80cf000e00e433c85d10aba11442268bb90266360c6608d1919aa342462383a3078a2f0c0d38ca50e0635c405c86eb0dda075408d87470e961f143ae87150ee60f2c04980911fd64ae42588521102215bc0b283470e590756652856b17da34241758d5a826715ac1428bed012a114422680cf02662f9400386790ba2176c3438567198a330c66792d1034e2f0c2bc87cd0e060d7466589d30efe02e41b691e6826715ac1428bed1636025453b8451089a2ee434386710cf21a144758be500ba033c00383b10ba22eec5e187030172033412d813312e62e2496885790f9a1dfc0ea4133889a1144026803b012a40ec33c86851422148428e8a05143a133c0998477177a0a8c8cc4bc384f203325ddc0070ace32a461a856d09de2ffa5dcc28517ca001c2b38d171a0e36046cc856d0af228a258dc401181929de1428095009a00ec81d80fb17ca016c02f800708a2113453b8d171a220e8c2598a8ba41a04b253bc0fb00b604ac142805f0eae1d443e4876514ee360429c819094ef04a400383a307964b4425987d91b320ffc606477d8efa04aa142c0df050a34840708d2714ee013401d8095207603ec54584511a552a2e29c81910eca1d4493a84af096605346924a77809a00ec04a903b196e32b42768cc714ee2a2c04d8aed8e922a363b381909517013401d8095207632dc255800694ef114429c8d2a94d7321c2288d988b030f9c2c0416d87d21602003c00723ba05b20fac56b1a162fb40fa4a4d81d2374244dc0ff0e511bee2b3859b0b2a25721e2c04f14990de634f895082db001c2b492d5000e306c0b6428581be036462b416d8ba2001c65e816d06f249b451183791136062c33c8553050a1bec05c4285a15205b42b38285187a0a140b680070082013481e85671816142c5e7428586f2062c2a9851902da001c44d804d008240f4837884d214a0a141e28c030a162f1a1e2c5ef0d2e15c43888cf6850b42a451f816d86f20a14003889b009a010481e832d24da062c33c85d90ad20f148868a530aa6146453590a915161bec05c906f10961fc40b693b521ca41445f5416d8c1e1aac3498519207a142c3fb8a770bee197c1b1816d16911bee37d93da9517159c5458bff0a1630aa545c18b0aa60cb4546871115152a3634985190b3608f438480b89517159c604856726e2142c61c4a6b94a6159c5358d9517861c445e64a6b865a159c5358711178a2f0c6ca4a6b8d22442c2f985ef0bce29ac3858a6694a72edc4f9489ba4da062c2e885c90ab6288c32a8a531b390a16142889a92ff079c82381f4927b0384641489b8bb2001c2e8893c850b0de400385c907e2499c03e828511364554066897f1b29291e5dd8593177125fe9369019253a36146948c9f1afe03840fc862d006a211a220ca2305ba2bb2142c00724ce020c2ec8569078a44346ba924f234619e434385670ad60794142832486f3001c69a8d63148e33341c883f1009a039c58d815102fa35dc2e486710dce010481e85d10bb2159c2b58d7503920e4c0d0838b1a7a25fc93383f9088219643898a8b151a30bc1bc93e4951b33f46194a8b8342159c5468d7914722a442c88a8a9af352645294d77808217642ed85c90ad2095412b82051fae02126bac6870ad619c46ba82fe9a7b2c6c0be85db0b9215ac1c982551a7a35d60e2808324cd34f61c981a10cf2477433885c916361b9c0be85d10d0e15a417f8d3d07f211441e0870306fa1c4a69ec5d10b92196458a8d949637013402085d10bb21a1c2e4856b0ce2226c933808307f244348aa81c520760c1407d8393072219646498b151a7a)) (q (ReplayFast.packedGroup 6 0x10f42a084e887c30d6c1ae88d506be22b21a3c34722ce005c00a944102e90efe11c889887571aac2ca904086ff163c2cd8357a396256a1a3c03d0076061a160c70f0dc506e646a88cb0a3a23220a6d15906be264200dc1b9010a14641bf92e7029a4ba43668627082e21941a38fd1027221ac28f86b1092a21dc1d5886110f60edc00d91cb0582163c42c902105920d5c8528887065a20cc363401b90f621ac00d80410a320f8443f845d08fe220c2d783be8583157c1a386bd2396078c2c790210ff21cac16082c306560dec42e44658a2a21821e2c6bf01460b2424443bf8b223e542598e76875700ec02084f286bb0a949eb414d829a06e4042887110ca142c446414d8a320dfc0dc808510e20534974851d10ee06e4042916710e214643fa86cf06fe4ba4432887f10ba21ec24b83470ac21abc1ad885905861cac3fc937110c22a04443435b81460b24a2d4355843a180494d43478d26221a0dcc51906fe06e497442a380a2013c344867b06550a16028804d0bc2175414941b980a60144026851908be189c7f1841726ae4354149829506d621d428e887908fe221444491fd10f9053697488710a4221aa091c0e928cd048607482be822f07fc1c38320816b1ae485040a785d23932048c95509720c9202fc055000e1a14343856b0ce2029c02f8ca702fa05e46448117196612ac0908c7101aa02446568cc117da32a47f8856d251d024602f80d701aa32e458d8cac80bf0154053805f02fa02446b98cf28123029c02f817b00aa05f434386850bb213fc33c8cdb01aa038c6398ce70242048c67580910b9219c437385db04a2335c3cb8a7d0a9633ca048d287060e0c9a02fc0a700aa016c02f8007012205e464580fd095604743a387c5016a336c06a80e318e6339c226845119ca4bbc67640b580aa338464580a7000e0ec4343856b0ce22fb40dc8cd7060a0a146394091829a029c01d805500b6033c00383b10d0a1a1c2b58117024202d46458c7301fa035c06a8ce719b60ffc5f68b1b0122335c5ac8cd919c20bac08d91af25710a6e25591b4816b1a143438117029a029c01d805b019e17642b5867102b242a427f80b501aa0d1c2a683ff09c212bc14d8bed163602447f880070762159c5fc827d083e1f7481d8053183e014c00380fd095647444638d4705d6340214dc007198e324408084ab236d02d634385db06b61a142ec84ff000e0564090856b18de12ac05a8bed18f24a4c2a683ff09c212bc8e040b5800e04842558c7d215200ec343856b0ad219c47f88c7505d6231c56a8aeb15ee00c41b1850d016a02dc52d414d8d0e029c0a6829b054619c42b58bed1fe242a400383471636365464f8d051aa215b41759270868f1a142ec84ff000e0ec42e4843b18490a8e02a8cea853701540bc8cea850b0bac06b8aef19ce2c6c5ac41b98ad6029c5f6805500b61a143438121022e05e46b4414d80aa33ac05386850d0e05e408b81211a5203546424121807615ac2b48bfa814f029c06d81211a52254c0908055071a33aa090c0a701ba04846c680dd00aa339c06d83931a4d048614280a701b6034463c844d029a05641ff812103710a160a6838d12a506e633c868508a21364270414d814e036c068805518e6336c228844d00aa2c6c5f28bfd19e233940268ca707fe033c00383b10cf21a142b38ced09b212cc5f3892d0e6241f41028eed02aa2ef2090c0a701b6034406e8055000e0ec42ec85c90ace048414281b90a9a05342a08ca718e6336c6728ced16362f94259842d17fa110c5ba41b981ba01540dc4285837219e4342854d0a8231cc22684d88373339c2a78d8c824319e434281210a52134a090c0a701b6034402a812103720a14003856719d63214694854916362f943ec8d15085a2dd2142c007076207562ec85c9088506e605380dd1b09048605380dd029a3612053c0a700aa3144632854f18d5029e0538c610242319c9328c64834f3f4413e4121814e318402a8c510cf21a1428c812109a6056494141218cf21a1c33f85670ce20eac1fa8c64814f31340538c4b01fa04842598007074602e2090c0a7189a048463180e318ae312c07e805518a201741c68eed18b2324c8f6412198ce04842288c488243029c626812101aa315c625805b18ba45d416d82eb233a314a090c0d718c6319c02a8c510a9212bc632815914e9029e626805518a2054405384af0966319c63285450242312406b8a7518c50486257805518a21764342829b0372318c07184ff18ae33fc29940a7814e318c0718c5700aa317c62840a780aa314401e80070746313402d805f0242312406a8c57163631a40bb8c4f020204b43ab87c9079e15e462a805103fe029c98b8c648243001c1d18c4d0536313c08080b880ab017c00380d901a60a1402a928b18922c6c5f28c6918aa113463083a30af2048462681a7189e04040dc83cf08ca49d20dcc44d18c212cc2288c66834f001c2268c6107460a6c2288c4b18ce12cc099d315103d048606c8055050a4a2c58d8c6901a631245f28c55089a31842bc8133009a3ef40904133800e159c01f81a712b5048602a80d9050a034c6248be518aa4a2c58d8c69089a31842bc804d000e19e43428567026600f40a4936b08a2133c5de82050241069e2b68c5282670154a1c412198a615b451440958f9e4b4202ac28501c2) (ReplayFast.packedGroup 6 0x25dc481859b0b5d00ee00a8903076e248200ac8870442099400a86010d8d00561718075002a01dc2da86a906b60b84309801b00e20afc1a3887b007600fc34885e70b363b749108dbd1e5a0b941df4347802a220a171c01511060a549eb82e1052e2142132c075002a01dc2da86a906b60b8401e803f05c6099414a829727ae229444e88990d22166c1b6835727020b941738e2c85c71aa400a82e1007a00ec46f88d106da0b0ca2a88491f9a3fcc0af818684cb01d400a8077044216d41ad82e10c260994300929b0426175c17188dd06da4964426884b0f121fc4133890f039a0eac4ad86bd0b0d0b8e03a801500ee16d435482e10c2600f434885e70b3647f4318922106da206446087ef014e15ca132c01505c2006c0388075057e099445289391139099603a801500ee16d4170826511ba23341b68ad684cb00fc2cd91fd1dba0db40da88c0802b088400a835500761c3413282e3046a370a171c355002a1c34132803f1dd5099601d803f21b900561aa803f00820b8c110842506be1c3400a85f511ba0bac46d9039068d00561aa82e3084a0884170801b00e200ec00a803f0e1a157421f836f274617d41758edf1b6e0e3474c8143202e1d943a892a51cd20c3c76a8265019a37a22fac03d007600fc71782391b4d157601e803f09530b941738e2e887f00f401f8ee305d6390a212c22129622162110c22111190b8e11082e311190d5e16182de85c70d6c1aa803d007e010438686e11aba3bac7278f730d1a0b8c0da88c5076e40e446142e38d9a23344b1890f05d20b8c35484a923210d5601d803f10362142170c35b0442006c45d82e1225a22da170c01b1166006c457801b116a179c30586290d3e00f401d803f00ea01dc1aa8897049e0a5445c85b505c21aa42cd9221014f0b940534355803622d40da82e1803622d42f386290d3e157c366803d007e010403a8077117216d4354859b240a15cc7168ef30ff212a417042218036215421f835506ae088442c937910f50886212843f0442214221fc55d06ae17a42fa843f06b61984396889c8cc31094301803b007e010486f446586c2119221fc01b087e0d6c457443f80360d5c458933510821ff421285f5112e180c2f4860b007600fc02093d7052a10fc31945f5803621542ae8357217e0d6c460937911b9157634c8697121d088601d803f0442491a232c36d0cc11096232886486ff1ac41bf43578dd60d5c00d88b30dda0d5c45086ed0e560d5c381890f06ae10941b288c4884b0854309855d06ae1b3485d8799108242942fa84251f8e23122fad0bb10821e142ae82150c261b343cc84070bea08fc0da947511911cb684490c28e070d5c381472b86ae1bb41aa8703803622cc450890f19c6236a376c03b007e206a32fc6b10a3e197a2aec3570aba1bae1ab89168d8f088494d4661843225e22edc3630cc1157601d8041232e23921bfc51f0ddd0d5e441803b008214548cb886086ab028c85b4347a1562362129c60b0c6106e60238cb4803706e41ab834700e601c403a807700360d544208839214a3f0c83786eb122506e61ab83470372094c347807300e200ec020807500ee006c1aa87f710723f0c510837f0b1e472c4b491970a2a23ca1bfc3470372094c354835506bb20fc3f8868f0d810d5e1a3807300e201d403b801b06aa20e47e1906f04a60d541ab858f107e1fc4487895b27f61fd4494435583720d542fb82530d1e459c1ad85da86ab0d541ae88a086ab459c0dc835506ba22741ad908886ab0d1c0dc82530d1e1aa4039807100ea01dc00d835506fe0f8630585e90cbd0dfe01d803f06fe087485982a507c223e21bfc1b90a1600ec020889f1146229c20885fb08850d5603a807300e201dc00d83470372094c2fa93330c160d542ae88a686ab0d1c307860b216645ac4b4425384a60d74454425380e601c403a8077003606e42fb891b0d320d1c1ba82530dba210441c90a51f8641bc4b691cb03c61af42c78d6b11a645644b1425386ca0d6c46941b984a606e43638355113e459c1bf803d0076005c00a8175030d094e0dc86c7007600fc47f88ab043a180c1528252837306e4446437f8bfe00ec0208411088506e636381b906b62334477916711ba0d7c9b8896300e601d403b84e91efe1c342da895f1efa16541bf41b9868e1ba439586ed0a320d6c461819326e206e2376c6ed0e561c0c387903906b6230a381c34700e600fc03b84e929f20d6c38188d10e1a3bea395c865036a1bb42f9834700e601c401f807500ee006c1ba916729ba1cac47c88df26e20d7c2748ee88e571a441a386a90e1a429c157858f072e15cc19690a510661b12381c1b5068e01cc01d807709d253e4468870d055e374c11a8f468ddb23ec9f988d3036a4fcc46986ed06be23843d68675221d1bb648d803d007e010477284ab1c4d1b1e36388648dd70dd48e581e30d7a45ac2c78d6b1142456446246c78bde19fe2878bb68bdf00f401d81a10311176e3d386dd06c623022d7c03b008237547d084291f6515be82982d10fea078c35e88308abb42cc42844f38a3a2882276c5ef0bd2257a258ce8f05d63aaa1f0c60304a50d1e03a807300e201dc8b383470036238c1f0803d0076062449084b100e6010403b84ab1ede3db425cc54509d112c6039803d0076010403b8e451b4a392c21689031c92))))) (q (q (q (ReplayFast.packedGroup 6 0x231e4678a8911ad231614184490bc5230e05182c090fb0b340e2441b883621f2406c80d116f0dbc99f480d916e203457c88b7101a51d458388c30e1e140c58548c3901a22dca439475101a22dc2848b0691831a4c36246c38d221fbc3f885730d8606cc19682fe917f27b42358a3c91772a5c5428a609173173c8af48b7a67a22dc406899a916f22dc4068a2e916f203445b88b911761c3c511850317b922ee3728bdd0bfe14245d148b9916e22e4896880d147922e62f9880d0b3645643f7881906de459c7ee870f178222642818ab4916f17cc8969475101a304460a859b22b21fbc40c9475101a44b4608916711322afa45ac52710a122ce0409128916317ac23594a8915f50544b748ad95ea2c443508bc69157183c3058ac8915313fc085812681ff03fc83f427392aa09ca453c6a90a3a1bba24ec49d0a5a133a417c10102c505c60b8882e914b01440d488508efb0b2417f400d83d6475c39f80c7001600343be48a382aa4c1a450c36d22e1227e05194590b921b9a44ec6b92329226e08c832d060121de14b814c8d7702640604643880212421efc6bd0c3e505482483df22ba078410184cf0d02128420c911508ce100407586430141133e8ae9049040607841ef86bd0c3e505443b84cf0d7604dc0a78799002a119a2d6c6230b59226614b93b8912f02fc9ec910c912b00cc01c8dc6911b00cc01b8db4910f03bc15f428d851a4d6a0b0c10102c1220e06f8b928ee74a8417587730e96002200ac015177921fe00a903c90fb0054483487b802a2aca43cc015174d20be00a882e90ef00548bb4871802a525a435c015227d219600a91aa90c3005486d485d802a29c242cc015276d215600a8fe890a300549cb4845802a4e2a247c015091d20de00a93868d6f005435b4835802a4d22418c01520f9206e00a91069023005492d47f7802a3f9a250c01509410aa600a82a88fbb005486c47d9802a41d23e4c015106d1efe00a907a8f3300548264797802a40fa3cac0151ff91e4e00a8ff4806300540184085802a021211acdc3046a3baa3c8c01507fe21123c2c14102551dbe04192da8e8317cca46458180961602363c0d90f210de62f983788bbf177c3634071809601c2396c6d920d1053610b814c8bdf0d7c2f74009827a00222b7c0ff254d09d61f29310824709d4091449b86f615ba204c49b081119961648664893f127c59f472b8a5e24d219cc0a306711ca605193428e07028c96246ff814647fa17fc0a305fd0c1605183048603028c18046a581461a92337c66f0ce219cc33682f28de3028c91d46ed814643b2375c6ab243d103e2fd840e8d8f173c87b469f8d2a4fb234bc619268d19860518ff08c631a7c85a45f58d222b022f7c69f0f2502962ec80a488532e54003411b874e46f200cc01508060834846400981fa046a002c42900121ccc0568005001e00622d7c0a3060d160607085808b0f0cac1918111273d13b6026805308be2254276853310f221b4029804d082e118430c88850c3e2204a6a884b0fe221a41d5888889db013402984251fa213b443a88630a1a224421f86e68abb2884863920289db014c026840d084a10ec011806f078510fe0358053009e01bc3368673165510962e385cd08c1104e25580fd027a47421a5c36106950efe43a850711210ece028804d009e0dd4190838f05110d6e82f90c9041a11e430c840d08ba511c1fb86f0862b0c54345430381460c0a1aac01524fd0d1e25992fa84e303a4875840d04e101c61f4807085e31d043e480c5001e0f2a177c3a307ca0ef2176c20705e249a42da92df0c2a2022171c15526d90b860aa944a84cb056425c425781b203846e64255a28e14ca110c2390161071e1f583ef1f2901de356922e80e72f2c0da869f0be60b6c11889230586085c1af807322b205344a890b50ff2200c0a281f71fc21e1c1a78835047e03fc8dc87290e960f8c39a9303083e0ecc1e38ee5242e3dc2039c073179617cc1188bdf0686248c616807586be085c16181b50d3e17cc420883f107242943c287951fc23f1c11d883505da0bbc1a783ed03ee051444d40738b1e0d7c5e581b505b608c46008d330bf2185438686570576072c7754071806e45ba020c10d0e7a490c04e91671fa205d201fc227051500ee300824f04aa06ac0e34029864a09cc193401b8052104c8aa894d0885006601c842907d643ea00ac35b0029005e2e385d704ad005600a80410036215400c8017052a0a5c9eb8850803301c4441401786ee4c0401d862310b201cc03b86b927b61bfc00b838f09ce4f5c42883651e55005e35c85ad0a32005c039813910b201c400d801900ea0c9419082d103ca13b401f822123f620fc443886b22122192110c51111b500ee01d888c80e3518400a804180e601c403a807725d100ee02091490075029e7978dbf04723b7a020c705007500fe4858956807b1a7c8a2403b802a259c01d897d0d221c344bb859b0bce006c45f860d00ea01dc2da803d06b6235401f88ad27ae0a541c7863110321fbc2b980a71e9e0bac720403f803601c401f807504620a5c0da82bf1db900ee00a803b2072240a01dc015044223544be8967007e010420f826512ee1bb445681b500763bd2132c41f0bde01c403a80770c52166c2da84910b5d088600a897d0bde259c038807500ee52c48a885b50922) (q (ReplayFast.packedGroup 6 0x25464a88992918b23140504b9581b603747a1494583e607b476a419f928a067a5c5c143028e390a560c3ff087925364a68ac0860b20d41824b8981a603646d14b759cde46d471e44a789ea129a5b9c9f3144a14544f14b63938626141b189b092c7258c7a5494d929a38cc1728e24928b037c4a24b59827e051c73849639e0615e479e495792c6255a49ad49120b224d4093494396a22404282894296a323b44ac850d12612cfe09f81471cd92cae0fb9064963738f42558f3896234be46f94b0b96163782561cac322912c361ff84909617397c7ec8e7e960714442818a18801b05040064b01812e03020dcc95703712bf62e485d9087521f6180887d05f92bee41a830095871c2426b494d95820bac1738ed68b3b011c4a641b992d206e42558ebd1d4218b475d45978b3a165c5614af9a4ca30ea57ac40d271d293e2e38a4e959b166c2ca8b8a9593179c348922b245d1e663cc846095833b6479182e91c6909361269328957f18a4a59859b16190a3e14785e108c12ace4c3836113312a864e089d706be265a54fc3ed07d23e4a258c4b11c2e386c1728e1c81372f8c80d809a95032a7c5408e4705d23b9a54fca8105ce0b947154a91a9be4efc6154a5195220a5c4c9859b14a12a4654f859b15412a2e34d862095033b8471f82eb1e9901160258049008a37aa519c0271501071e2d281c71f4a0f947cb494d809625322ccc5990b4a1c9a502ca051d3d28a65198a2b0b2a28a2542c40d08c1071e1f381c68b4b16742d28597185128ce2cd8a32950300ac0ba4a77806a00e472945cb8fba01ec0e543538a0a144c50c41b992d20d4c80685cb0371258e06f896292d325a470f495792ae258a50fc13f143e0632538c2e9023d255e071895694d7405c84b92f6940b36b47508e5f1d4e28146f0803302820fb4535496f94e225ba539ca731e6e0f9479d4a7387da0fa47994a7187d60fbc79b4a1d93ca11ac50e49699c3218b471045cb88d2172c316896894df3a7c3168eae94d71c9c044873325c506e61a981b91cc128160238a0494c701440ff8084896312c417382e91d21289e22d8f3c940b01146ec499181ba0344703497d9d8e3aec76092d11d3525e606e80e11b65259e142935a8b4f03844b3459f87d60ef22ccc5a70b3e166461449779b9a15447034973a55202ac0448e0085ef0bdc060496f9e820fb479a496d840a082c17e419f833e37840688dac92d33a8c7538e5f07de06e24b3c0d31c0d258e8c591871bdd18de0a194c3031917761fc85dc833f03640698da08337066c0cf808489cf100c27346358c6e16dc31a495f8a7a3d0a2eec0f10bb9256ea4d849087a70e7c0ac83d2919f050c467495781aa378a4a9c53d1f5d25462cd8591152125360228dda928b035406d8d9e926b009406048cf827a398a466cb630189218609f8e108bbb0bdc99743038ad61a1c0e2830282db012c0b645d381e2124208fc14523d6047a2e5ce2103723992269c5fb298d055e0ab853909a624d429a8ca31b260fd494a44d382ae24d429a84d30b964a146c945cb8a6a14ec9428d8689a7055c2698d3b0a7634e2269c1570a6a134c2e5853b02321b5c36a86831a9a0c0417384628b97134c29a84d71b25134e0ab8143126a134c6c480e11b26132465f80fd1aae0b9c98544d3895e14ec6c384c9197633e41738d4c82af055c674853719dd118e46788cc82af055c36b86d50a6a1ffc0ab853508c611746c944638dae17742e586d3262511760ac930687a7067404241d985ce21820abc1d902ae0e2c29b8d9a83b317742e9846301ce11741e986810cee2b3434181d9129a2514269815928da02124a6c6d50db2276a0ecc5dd0ba6118c22e83c907a644543408677159a055c29b8d6f129a0db407386830cee366c1c88951039a15fc4d5832503b2052c04249518d0619dc191494d8d0619dc36c89d31b3615fc1c8914e928b13246b6804119a60d146a9493d87160c920abc1571ace0e2c6c741579b1217742e9846301ce11741b586d70daa1a0c33b88c907a624f4192832b02ae1e5249ecd890dae1b5446484c91b0d24e636a86d70a6524d62e985dd08b90c5692780a3062924b612393c883f324b449a81f903d63c1a49ac92d1dfe07bc793492d83da07ec0fb8f0092533c240f58f2892470ca40604921829e21ea48dc1fb2835218609e834d254918c61688860873b166c58c414d85860d7c0a6839d0c610036130800c862b12fc18a4235846a10ac2138dc8846b3e642168dcc800b0fac00240a7814e437411a4917828e1c92489c0ef1289243e3878fdc9217028c2b386bd2425176e10b85da920f141499549038bee298a00ac04d002923fe1fc91da91f706ac0e148f983f600d40a291cc91e7174c2ee846091df009406648eba1c64952472c04705220314000871a91c703f493a410f821e48d2470c6cb28e5237e03f8b508f0706d486987830d3923766f18e9b04c23a8a46dc5c90dbd146e28d851d0a3e29ba28dca7f0a3629ca3ffc8c90ffe289a46cc40d0c3e118246bc36d1341235602780510641234e0288203010923462e685c7009a014c23348cf919e147428f8afa919f2c0c2908afc919b2c2c583851b16011ffea3e8a0e807b00f43ff8fc6919701f404182be80e72be45368073167923264648a1b0a362832464c51f0a3a280245fc8bf144d) (ReplayFast.packedGroup 6 0x144428989dc81f303e40d58c550196075c27b816b094e05bc36b83130c322ec414480a318aa14641ca836b12160b2434586a7037a1bcc3ef41bd8a22144c0de41d7866a186462a84f7176205bc36b81d7055e0a2632485e3059e1b2417f41d78c32315427b816b094e14640b7912d0dae0e541ba836b0efa242c0d986c90bc6075c3338bdf174a310c6208b29186d075e42690a50bca075c144828f26fe450a147cbc90a1e2e42144cbd117321a7461541d7974230cc34e8bda819706ac62a85191762318c07c816b225a317454e81d7071e0e14065898513620d9455940cb865a18640af83510aea41ac32c8225041e2044065828f05120f241ed81cd0afe28d2065d1990196508a2bad25714ba4664065820128450d460ed835083af03e40d58c63149203e40d5816b18aa13dc0b786d703ae0c4e15783750729075e631912d153a315425385191762057c89681db0cce291430c81d710b219241c4936b0bc6401419041d78b1e317430c912d072a1a941e381d728a61af4189868a83af2fbc51a81d7023215d42c98a2c83af21344058a8910961f840c485cb233238a423081d707922f247f28bea835703e40b581ab069711f424087dd0423054c805833f024d06f65b48b6f0de22daa0d5c0f9037a12043ee847d0c32105c31f816b0dae04943df8085073e191c623821103562144408945f168506f60de84170c7e49141b5815f0dae1f7c2f782af073e311c112834b10a117be240847d082e0dac0af86d721d619441a5c519069515d65af8c33164217bc54c41bda48a0dd407c84810fba11f420b863f02de05ac36b90eb037a15d4328d39518a6214461d84f9188e06b433d81148c7f1934328839e8aeb4dac24090eb0896167428c8b0112aa15d20dec3390efa1efc042839f037a08bc6234575a25a049c03f8ad3248a0dac0af912d146a29143338575073e18fc13f8f1e8aeb311c47d888d145a075e2c98b5f164215d454c40f982d61b5c2fe82b703ae2bc462a84a709ee314430c821f0cb22044573845b07ee2b7405d80f895e3075c23e848115bb0cf419d808483af0adc0b586d7072a0dac56e8c5518c6129c27b8c51043e075c4084ae7856e17f430c8659242a0eba0ebc2b70bfa186432c858f225a517c1d783c908b60f6c1fb85b104124f2c0eb8ae7170e1f7a573c9d306c22bc428a8ae683af1464521866722fe21345e88b9903ae30aa1a5cb570696144458f4b578a2614445704b43894e0bea56ec16b082e317c23e821f10a22044253844b295d2b4ea568bde94ab29246314a4583b62914333498783b626144d88365130d26161b0836313090d46333884b06a21fc45ab8b4316be1a4435886c48ccf1bcc8b486b117e50d4642588490fe23f341a88aff0cc6199c36289c0948b212c42487f11f9a2912524c51314922b4c1b28a5494930d841b18a48948b2914331835115ba1a545af4a45948a2bfc5a193f116bd2bfe1618350948b2bfc9f88b2086a33fcc522835084230e5413f821086d30d9c856836898d7312c13e4c67a0ce190a632c9c913a20edc4e34c5d80fa020462cc1270fb91bde9b586f6926708944994c578c32105c36b84790bf610eca1a82871559315662e8c58891731547bd448589161214042463b8c76315a631ceb30a7a3dda5d8cbb11d9d316662c8eca98c327ac28789fc98bf1b5c82b4c5398a63eda62ec5390a6e3b1262cc53d1f59315e32380f10d75315629c8eb298a714e47674c478c76311a628c5fd209d313e4f48c4d8a1e27ea5d9c5cd0baa196a5bfcb7f176614145b74b7f8a06143c5bf4c4b800e0ec405f81d49893483c7e79168979f2f3c1f683e51c05311e32385e2924703c449147218bee085c3904c3d9bba09847354c3b8c32119a560c3fb1581243600383ed07ca360a476c90d12960edc4764c398382021261ac04d00a6117a158c1e100610aae15582b101090b3e16682cf045e21aa617c9d506da26b2616cf911d7214ec7c54bff8d9a1abc877906e96f72dec1db8bfe985317eca2b4b1f8a262c9a351c51d142901d642080750d452c6658f8c3116ba2c6454b427b81a62e4a137c26f04f6178a12fd0cf04be098c6f6413387ce04ca60fca2305ba2d9a471d09311c5307629d818e9837207c09681011c293056a528a3e8e8b1d140624c0d8eca1d9c3a8908f236604b2605c10124e930263ca93ae980f21941924af990fe09f254fc0d3031d001606e8004803702dc00d45878d12161a44cc5ed1131045e19d8116850307a48d6409f813e0a0239ccaf90e7123ae1f78a9e90c3050c430449f841223aa20ac415093d3006348918e8de31aac3784bfb90ea2cfe2858868944b1a0c1924a0f96062894507850b13e52c0e58189f10a0e27f2502c53925f9236e33888da92b30554a25843c926316740cf8a73140a2cfc83243bf877e24344ac850b12611366889930909b12f9e2ff895a97c329fc2818a6c905f02344174bcf9bfe0fa46fe4bcd81fa1cda5e3c53d1fed0a3e313828e971f4fa42b9428185024012566cbe12326301c60e4431959a2e3a143c3b1000e0a1c1418430954740cc81b825294bb171c2e7828a943b297414b8aa2917f18a445f8a1d08d653e44f44bc3840a2eea5e0d1f90c652ef62f385ed13252eee43e81ca972f03ac8754b8f972e2e3a5dccebd085a36c25d3c4ab23d1))) (q (q (ReplayFast.packedGroup 6 0x67e51882a1151225bc39340bd8b560c9c0e680bd062603e64a98ecc817b16ac62a8519094e15fc4248a3113a63f340dc90ad12a62afc58b40958196067c04a8fd50306061425280bd01f2054c093833f08ea021207ccfd5094a061405b84a3006210dc05e81830822512436b80f9073e0e6413788cb11be0a7c09340f99fa61c4a04ac19f0196025422881ce812b067c06586d7012a03dc07c838f0416314c2278475201606244a480bf06520bec112891281f302540cf80f903124dac1398c53222e0e24344933a84e703e40c4809501ee067c065847504e60a3c14fc2cd024a0bfc1028084851f11d4017818902d60f0c093939311be41e49cd4273833e03e404a80cb05f610cc139427f85221d92139c411089e1b5c2258519052a11a49b0827f20720e641b5826f04e64d9c147829f06263ee214fc8ab094e21343fe86350c6617a4548428fa3b228c213fc18926d60e24108c7130f5a06c6336933681f302540b7816b033e206c06586d7129205ec17d802f15f6073c05f8469089e112c1948225035a4d3446f85890272146405f829502be06c481c839906d63dfc54e88ab094e21343fe80f9177a18ca07cca9d094e21247e6830501f208420d8c389064102560cf80cb039e067c23d8475012a104406581b1088617fc389828e84232c7457f8b5a81f3144407c41b1889e067c23d8475012a06240d8816b0822032c36b84330bc609fc108839e84ff06240b58211072a09fc14f4305952a1444533429f83124dac38987ad0cda19d4193428b851636ec11c8eda851708dc1198db4812b067c0658095039f064c0aec71318a5031e72a8e7d1f36104c7d34095833e032c0bd80bd129206c40b78411083e11a440d86d70a3213d4227844b075e11d417d8329044a1b240d681af060a0a2c56e813b00fe06941ca815d063a2024345868d0b660e541b581f91c520ccc04a852514e62f3c1858261039e1ddc3bd878b0e7e0a7c06385a50016395c7ce87371f5114960fc80451c521c8c38d87bb0eee177c0e785750e4a25342be85248bbf3c3c78e8f131da60e8ca10457d852e28c430885970afa33dc1308e0a8b2f0b3c61845258e4e1e344c98299206a18345de895115062e3c7b18b811cad0cce19980df01a637c2199cea501aa379204ac1f9008a0254539830b0bbe073c3bb879b0f160ccc14f85971ec5025680e80671eaa3d8c7ac80951e090c2e78783ed1e390a2e05e828f02d604e4145428f95ba0e7a145cadd064e19b43d68712836305ac7ed9393017e087c1fc8189049e11ec84c81251871067e06584171166067c0c1818509fa22a42e980f1089e020c0d841bd81a623320d8c185036203040138335038a0a220d8c1850dae0934394419f8196105c36b816b02de067c0d88c53073613d4228844f11fe0bec0de830b08365244112860510e106f61cd821f0bc6092c14741b1833e032c459816b0272105c0d8845108a603ac42884f921d61a2433d81bd071e0c920dec22503ba0a2a0d8c19f019622cc0b5813902de06f447f838f05f606c4185841b059a189c11282ff03520a4a0d8c02f082e1b5c10f81b103521df409381890496178c22784f90cf6301a0d8c21f082e1b5c9c681270312091c12581b10bc61a2422784f8837b067c065816b072a06f419a830a85f7105c428881109ea0bea0dec19f072a032c0b58417037a174c29283f310a213e4233867b0b8e4d5488c83070b0d167629c8eb68a4b032c0b5819f072a06f44a484170dae13d4227844b075e204410f85e30c021c4a0dec18923be093a0cfc0cb037a0dd40cf44df8fbe2b4a1a8c0f11601067e0b5830b116604e420b82c9066a1df4180817b06a211440cf435189f2229433d8326833f106c0cf82c901460b6c1b586d70a3213d4225890b0d160c6c63381f906a2137ca21853f112a149229fcacf156a2aa45658b29158d14962ce85750bbe1c940a381411cc5137e1898f1c86a3106c63381f90b3a067c23484a7109a212c42787fd0fc2137c31d83e307f20d4429f8c4f112a149449890650bde04fca1b89a08c77129c42784df0836319c0fc859d033e11a41e3853f189e225429289310bde26844d4899f165226aa2f7c5df0aea098480790648bbf29cc1308bce8aeb37d41308f248a4b3c4c78e83e91e0a245c29f430b9166317409385d3031106f60de830a894f22ac37a41bd882e0cd43be8837037e13d42258811037a52ba185c0cb116605ac09381890ba6105c1858c5309f21c4c339911e861705bc20b86d709ea113c0de824d1022219410f81b10bc60c2c300824b0a49106e46591da86a3281c4d1898d145222621a5cead05ca3a5a189ca2914790b3e5aa8a3918922c3a147ce0d1ba6469c7cf40cb9036032a0dec3f907e60eba065c1bd019617eca1a80bd059e217420886d7051d0b3e06581bd0bf650d405e841108761b5c14782af126630a440883fd18ae2b741ca428fa10e17ec21d83f10bbd06f623c80ca81f30d8c1b28ad48197032c0c181bd01f10a2617f867d0d12106c27f40f99762105c27f936b0cf603e40a98385267222a20ebcf890a7a3ada07cc0f9082e13fc344936b05120bfc52a81d6851313fc33d8689134d075e8968c60837b032c0c280f10dae105c30c84ff094a03e435d863b0c960d2c1cf40f98c32105c2fe87c88197032c19a80f88357) (ReplayFast.packedGroup 6 0x252407880970192314c1c4810d027205d403f911d22be089c15f40c982f6232473e8f9b05363952063c17b02ba315405d803b04160324226845308922aac629838502f631548968949039e107c9f980bf018e48f476581df159a118c0da851a8193314c1c28aab012a23247a28e0901aa098c0648ecb212a2184592420b82f63154896894901e2025c24586d3072a082c875844908a60a0c8a08922841723247a28e0901aa3b2c7b08f9b1caa12ac173863683f3471492740038522239438d873f00064612000c00120c9078653c8a7b29f229fa0efce171d263a5472e88cf1799073e07886d31602174c321911f0c02020c33686750bc61614803832a839719dc51241b9a5f23822063c539018d05be1488b2482bb00ec29940f9827e063205dc0bb007614cc0ae40cb8e260e6a05dc03b017614cc62a40bb88f200ec13e409f86da3fca04ac59d1f1901161fc8442807700ec0c1804502a6105c19a88a8808b00ec0ef8fd3030a060c0228395012a4f24013841d17da13fc14486890cf6513a04ad48f223d011601d81df030a060c04a881b0196011203ec07d298101167e992bd26d619cc344867b223e1b9c8cc84250792011407c9061064d01165d8838912ae4af433d86890926105c1d4936b06d6318c1938113051222a409d80450176027c4c982331e7e2c2a05dcc550a3222fc77b409f8b362a82022c04500e62e7c6188b23076e3bc2022ca3918aa1464354916910961f8425a8a068077025462a8bb11036032c0b784f709ea011455583850076448c38987ad0bfe19b433a943508760fc405d887126b6027c19540bb83ae071c07288d9039500ee065809517620114389803b18aa13dc8a08c6310360cd419d93a70b5603e405d8a39146202f65478cf729660d7c5aa403b97620e140eb8aab1036071c5d88385071e315427b833d066a0cec01d80bb82d631742da80f914521af40dc403ba23e180401d866d0cea039405d832b010a0c1c9aa825108c20f548034045817a011404a8c5509ee032c36b81cf03be17fc138885283bf032c04a87131761073e5d883892246237c8b18210817b0e541ba8095008a206c065839506d6448c62a84f70a322ec438993f30bfe50d421d80e507620fc446c85ab01f2072c51c80bd151e17cc2cb412386c6276a022c095176201141c48c5509ea13dc28c881b01961b5c38981cf054a21649b5812303be242c2d581e101f1077e5d8838918aa072c152862709ee05ac62e935f03be116ca5d41df8c4e4d6c1ed8811044a077c1494123947a0c840e6812303c64d6c5eb8a30839f075c62a84f509ee05ac36b81c7039e471c465935f01f2242c51441cf83ae073c9b5812711be06c488f41cf838e062442c824b0486178c30f81cb8b5628a407c41c7985e28f20cfc0a3242501160228395012a032c1ba8bb10e2605ec62a84f502d61b5c0d2819f0d7a242c62e812700fe16d40dcc1b912a9067e0b5817b17621c4c1ca836b034a315427a84f70b56067c8e282c9113e1a9c0e581c7039e14fc14b8f3f1d49073e2d58c550a32129c42687fd039e43ac03e83c703c2254c5dc8899133d0786218850f24f9073e2e38425261228a44a98bb911322e1c55241cb8bca16ac62a851918c628e4518820b22d2073c455884d10961e240e580c308b6078410a826904d608dc0fc89531b6107e62bc8dca83c3264c54786c2839728e48b4884b0fc2171c2128b870792164c5f48fe51789067e2d5816b02f62ec4389881b072a0dac9b581a518aa13dc28c8c63024e01fc03c81cb21d6067c14581c792a203e20cfc5ab1472067c518820b22d2171c42686e7101619b433a8327039a52141678992834b3f7c12791c7043e426205eca39146202f43fc8fc322d252fc58c40bd947202f42cb869119ee500a05ec993151e43e2022c0951762032c389804505fa471c5dd807b0fb9011604a80cb072a206c02287dd00f2458c1ba87dd00fa31545d88713078e01ec2da85cb031246641b584f70a32069451c819f0b8e187c3738a31041619b433a906f064e21340e6880b104e521405e419f88c2067c35e81b987b64b740f08810833f067c10541a58372254c79f8a510c5a2a020cfca3114722e1c2c980bd859e2a3a022c0951762032c3898189072a0dac62a84f702be318c36b8231223e450405d866d0cea43ac4ab80bd049a0c1c30f8459064e16ac37b808100fe04ec1e392b5034a0114105827314ee3e8c78b92c91f5d01162d581f9008a255c5d887130db6315428c84a710923f340cf81c704de11ac218895314de25a47538ba71d7909be53b80670e4e1f3c3c687b112fa0da41b38f3f04320a620cfcc550a322ec425388491f9a213440585ab008a255c38986db146228e40e7826f033e0da410c8366833f1ecc0cf878f264600d41508e3684df011453b88dd12a63cfc4759272839f2a9c5578b291589067e3d887b30f1e067a05ec3951036315427b8bb10e2645040c480bb21d6255c88f86750cda180411886db06d6057c28c8c6326aa09442308213043e0f24984881107b616ac05e86f7063204ec0fc81cf041609bc139c46b086203e2137ca81182e3eba105ca3114722e7c6188b2917b1073e2d58e29094e2134424880b1f9a0da43d887b30f5e1e3c0cf81cf08d611b42188723170e23d20e7c79f1502231c19885991eb9)) (q (ReplayFast.packedGroup 6 0xa2e0fa805f086211d20fac87f00aa007400383b11831017e854843110fe015400e800707621a1c2b5827d18d62bf40ea85a116261984649844115ee141c57540558342007600383b10ace15ac145805500da01440298c21003a2ff4678894f12ba1cc40e292ad12e2144c62588f6803b0154035806d00de0a2c2b5805f003a312c0e284e91842014c02880070ace341468a856d12b9007602a85670516017c1d783a90a1e007202fc0551842013c660804d190e04fc0288053121a017c02180070072469c63481f520c901561458007076215ac15582b515fa0ffc625929500aa44bc2748c8b0e7607140ad84ab19e20c0c398925f15dd015615a80070762312c1558afd07fe107c145856b00aa44bc27481c502b60c0c64984d31629015602a8007225e13a439d814f194a33042559375082636649328d82856b0a2c15c856705690ae6155828b0ce2135c892912f0e7633c415c8d8b161a3f44370827c8573001c213853d183d0aae1458007076217242b3867105560fcc15c81d5083a1444281843124ba41b4373856718262fe42c98c04883b001c1d882b90556134c22142b98516159c15582b587e60ae42878505056a21fc5d68593175d0ae60038567090a140c15a887f094d0ad643f8b7e8557365400383b10ace16ac269828b08b22be2145c2b505560a2c2e880530bb201342a08466851730840038671083a121c15c8d95003a14541db828b12c9007600f801d108a24742c98910883b308402980510cf217442368d950df6345445742b5856a0aaa1d4c56711fa23dc2c988f08573014c61080510ace345447b42ab85561c3c46d42ab85720aac23d83a90a9617242e8865708c60ffc3df86790d0e159c2b5814f00510ea600383b10b92482c2a585410bb21a1427c84a085730aac2b385ab0b9211ec2a58ad120450aae23d8535000e00e41d885d10b92159c2b48afd088e42bc25194db07ea343c24584dd00be1ce420e8cf119ce329c214842708de011c32c82b905561f54074897f0e4e20c41d4441d800e0ec457e873900be42bc01c85d10b9212d4214865905720aac5f280e912fe107441883a9177d12d600383b1215e362c6608427281d129e5bd859316f1128e94484470ba2172423d85430caa001c1d88afd10fe128621489ba888f11ec568844688f7365c388847a890b159c93d447b9b2e12142a380070762172490585d90d0a13e42b385ab08f5122e3428fca890b001c1d88afd0ace16ac43f847b9b2a10a62b38c15088610a428a850b16f111d62218d9c88db30842b3896112d633dc6ca446381ee0ffc41844598ce2159c37085aa885f0e4449e41c98d0e15ac21781c8888f17442e485670b5630fc32d44438ace49f4221442f885e0c02221c56717a910de5a889431756144c47441cf800e073c47644318862001a219c2331a1110c62558c9e885f15ac8cd441d8092011c655428d8c4e0a3220dc06f00d212421f9ca2305ba291a1efc4d700750f56808877d06421af4a2843af9446252c2c9894e87530ea466e8141194d0ea609f8147195d0e5622b861908a24d1432d4369857612121b3c141028e399a194c93906510d2e39281471d9d0cf636b8ff8844b0894494433381e60afa194d0550a650c4e190924903c900be01783c085d30ba47b4430b8ace1b5c20b9172860b1aa490c86c485fb07bc0b642fb83e607ec77e42e985d23bf2167c6bf180d0b365c482151b650ac62c188248543159c1ef429f843e128211fc1b50be608fa14cc3e721010a4e35e895525ba0f6c158428f873a166c0a6c36b02990a2e2fc870b0dbd0a262cd8ac8850715845ff42738d521ac45a042718b364562137d0bb227a1b72136c68f0c4220fc3f894e684d31a6c470426391423f3c04f400d81aa0032128c4472941093646a8c06844b07b40fb8f02842b2e240688de6840f28644e683611371070e10381c284230874931420b811602346d141158f2a04520fcc13916c5073e0e7891f039e143c48041e18bf21b920efc2c90601073e288851311cd06b60d6826d045d06ae0d58c608373007401080bf045e0ca20d2c2af26b105762e785d70cb1054e4179239231104e6559835f06ca276201dc03b02721ffc2998d90827321fc01d40c78b361bb205dc335037e1df204ac33520ba1df201dca53018e057405d803b030a23240c18c55225a25242458c5302720e241c79361012a1c7c0dc81a527e641e47468153068a27420dcc183223e1804336867503f20c9209cc18318aa44b47a28139034a4fcc9278e8d1d96220c73e41a5885e03c445985d3233203041f98467004a171c8e281268273060c62a912d017e447c8e388b30ba6049c04183f300564ad48e493552282039423340c782ba02ec01d80c70312041c62a848b18a644b409c81b9034a073c0ef41b9820e0e2407b81e1024e4fcc8e391c5267e476c20d85cd037107860408be71165077e6e7848b225a06947a2823713262f840f0850314d253e453341cf8a72146c6d782371d4906e61f994d91fc5054e7cd8fb50ada3be209cc189020e315424583f9078e0f0c9f987ad005e049c3818153213204e429c834b08c504e69f98189020e17fc3698dcf0272107c13881b88273373c0938153091644b47a28237034a264c0f081c50a063be47b080c985ca292a063c15d017644b401d80c718aa) (ReplayFast.packedGroup 6 0x25e04d8e85030205ec71e80e5012e003c13f8f4312be03840a980fb02c909fe04d8e85030205ec00784510ad23d2458d853913e5060604d8e8502f638f46f980d30612003c0c08f49078e14e43b29095018a002c0a9418181363a140bd8df301a63d1c18492d91cde06042b48f4304fe2f1a0c0ce3d01a60c2479c92f30239054e5db92b681370bc404d815f1e8e0c240c5800f1a5e054c6df8181067639bc080830d01164b8c216872f281a1d74281816282a7026c7a3800f02a64164a48903928762c6c9d98025224a03020a9c4a71be60bc40af8f47001e283c02f84a309d647dc25293ad02a639ba253c15f0612003c224841f081a40e450784fd08a23d0c4af856b0ed911268cc905900bd026e04d82f181c2034c7a182f11be5026e7a3809b02aa3d1c00789f3173a257a19dc15526d604149279013097e067a186c2e11e710bc60af800f089211447a484fd1409026e04d8e3c844b04fc8c642119e720b8471e40a7802a39bc08080fd014e3a1200ac0151e8608441ff8f4684233d1c0a5819d801e13a200ac19d002a38f40c587fb1e523cbc1088e850ade1d343d18224833b08447428f2f1e620d141cb814b22da0c3c19d819d05e2003c7a3892126ca258c8d042f1801e135c7a3421182f236fc00a8e3d008237cc797932d0e661e7c1088f29044b05141124211808237cc0bc8dbf265a1cbc84a808901ba0c3c1088fec844b0cb4173839706620c641124211a5a63c0a0b6c24f149e084200acd2f020a052c00a923520260c547a34015872e04140a5830d061e404c6b5924e801f00540d08ea9028e3ca40078e6f028638f4186902b249d00560078e6f1e8e005474292d91e92068475485350aae05b46f98a9f0eca1fa484a87c50ed6034c086814f22c647bc2578f3d05e24bdc13a852307d236fc79c84eb1e9610d461293530dc905b60868449172e02745da902502cb459c0ba40838ebe059200acf47001e39bc0a784a70a6a068475485411e9215b46f9801503ce13bc0af940708ee1134437887313c23cf40418f4b07d22efc0b69059184915b60699320894f06842ab815f1e8e003c737890903050d1e20088d282db03640698dbf233237ca05cc18b0735003e0d0800e814f05dc71e400f801e02e42a08f46801f3aa409f80470a6a3d242aa8557001e0d1c6f980eb02da3ce401c84571c7a05540bd80151b7e079c06c86c7085a2efc3b383ed07ca423c7a58f3d22962ccc0534457827e2bb408e416d868e37cc22b853502da06444718e3c88af12cc2b6416d868e37cc09f815502f600546df81e700660364363876b094e3cf4259816d181a020c7a54347827e0f1c3b29095068e4bdc6df4347827e0f1c3b2875101a605ec71e9375103e2c6c259934f1e7902e6754813f1e86155c5e387650ece1d4484780b91d0a0d1c6f9932d1b7e05ec9528e3c868f15ac09f8bc70ed61f2c07085350a4e115c237841f085636fc0bd80e5233238f48a08c7f25e102e67548f4301c214d4961400f9d523a142a08f490a6a13bc007834702a63cf42268df2801f040409f80d31be6113479e84b31932003c05c457d972a022c2bdc42b0aeb4694056456d889a3cf22b5c3e7144d0c266978147027e050c7a38f291cde38f4082936b06220c2433784bf075115a621a94428acf034c8c4420f841e1e4a1e3c539153d020e20f820d041e3ca41048edf04063c0c0418f39084e10b47a18dbf0ace0f1c3b88a8c8107107c04143c7a33208c479782e522f1020e04183c68acf14e42288f488a8f26444bb899112e505861a281608a7f28b428889f48873188c21c86fd296912d61ff854b09d1047607e84ab023908ee2fb84b5108608ea292c0a30c62457a16ed36b0429053689689e7029a277c4f486b105ba212c3f8922f13c905365b7852516d214fc2cd8b670e1e52ac0d088c320b2173c5708a5b22be2c9c0a68ad68a4b277c292853fa25a2db2292cb6f0a3e53e45b442dda4b22884a6a836b0a320b7438781a128fd0a4e4aa80530525146e34786a9205d141e35480c724b10a9e19a82a7042913fe2af859b0b8913de19a83d489eb1d0c8d444b58bee1b72136c6ab04d9129e23b93088947283c7ea805e8943136c26e87be891719d4191433d88fe14a487e4007800e0cf2194c007065106e600381b8833f001c0cf4489800e4bd2242c00711890c560038314821f001c087447b800e1aea23ac0070e5911b6003942685db001c17643c5800e0f12231c007268911660038878888f001c2444443800e21aa220c00720d510ce003937c8863001c8434429800e1a5a04cc007013110760038b7085e7001c17943f3800e46fa050c007014104260038108875f001c2f143a9800e1a2a1cac0070c32173c2f0839508c10c0e00390ff25e90b3e3d0829c8573282c2908a18856b26ac1b689d2855718242bd428b97ea2902128c6a90d62282210ac33503bd07d646a82ce83ab147c7db41cf84a2117a0e4c0a90429021e068808681ff19ec2c3405f83562dca02ac5f70bb500760f980fe800f172433886e700be015400e80070762073c1df81d502f241b202fc05f2152072202fc01d00be056402a8b9c839321fc02a800707622bf413e405fa152017c43f8055000e0ec4269827c80bf42a40fa843108860a2c02f887f00aa00746358a7d072634b46ad81c90865)))) (q (q (q (ReplayFast.packedGroup 6 0xde0e4820b051a00dc110841f050a138c2978222850b014c02694a10bc2457c42f804d00a65284142806b00d201b403792e906da215a01bc20b0c5207240298023009a01bc0108f8b1f0e0f9c01b8e510532107c21383c11f0900de01b82db041607247c580531f0e0f9c026802101ae013c73a828d0c5200243a587cb08e6144c2384037841607247c5828d0c5200da14cc0d708e21f443e99095211e46249958e8b02f6371201bd0cb1dde014478681e9006e014c7c3804d0042013c73a804305322fdc728429981ae04f4423851305310a36105889100a2013c370866d0cea0caa105c053009a082c28c845e850f2e6c272420b84160ddc13fc06b00d201b403792e8841707241b58b53009a014c0e7858f2942105c13f820b123a250428488fc841745a4354820b245909fe0268053039e1864212805100da01bc2d8858d0cda1b7a119c053009a2a12111c8630423143443a41c98422072461a82230db61c4c37c8053009a14bc230840d086d088e0e4870709d908461088890843b19ac510421183921c1427641c984460724387871112e9072611181c9186a14a403682110aee087403786290b66088c28c906f10961fc442687fd1016150c29a881d2822165413f93c10c6a17ac2f3892b07ce4fec11980d708de1f4c3f2851684ff014c028804d052a0a3411982610e1e22f2119c04d1c15088e61a8211043a1464837884b0fe21abc1118527046608de34794e684672504285891c844730d4111850d0a4e1c4449d4223910a08865a98862843b30d410e852b044108763848c35124a142c2938946842330d410e821084431c3c4c0421d80a6014430f93668423149c49b870f12e2142c48a420b8d1e1a4c48f41c98e1e25ea0e1c18527f206220cec6a9245a4962060c0f10181058620681608303028c41a83a882cb02fc57a41618c060eba06dc603075e088c14f40b98d421aca059c5af075102c610e8440814f105c25b861908c6408a04dc31d062a4daa04bc7f50541000e02380d70005020e1758d5e804337e404d8df7012e379c04181791bbe029c04b8de7010600840bc809b1bee217c1c19136814f0d141c18dfa8043025c6f3808302fa375c0288ded009e377401087730171008604b8de7013637dc0108231038637a411981648107020c5fb8da3012e379c04180a71c0210b40bb8ddf0416026c6fb80511bda0b6c17a82211bd1029e04b8de7010605dc6ef820b1b46026c6fb80511bda008c03780a705b60bd46f483c10472107c05840a797ee020e6d180511bda013c6ee8dd7014e37a404190cb009e37740288ded1bae029c6f480971bce026c6fb8021004601b403782db00121d2c39a81c5078208c420f80b301b60592041cda3012e379c04d8df702c20b6c041823702cb0e340024161809e37740288ded014e02e2041ce01009e37746d180090e8e1d2c3e287350a8e38340298e0507460f94035854d01060f2a053c2390ee5025e05380970173432c6f44097814e013c6ee813f00a638140288ded00d601b401b81e90172380404b8bf71bae1dcc02482310e9617742c08e06812f01446f680a7009e37746d182390ee6025a05cc0511bda07a40278ddd027e014c702925307ca02e46d18b89047210b441e40b98172375c0538bf6817301446f6804f1bba014c702806b00d201b4037877304620bdc20f8412814f026c19a8df68137013c6ee809b0172029c67c8dd6814f02e404d8051009e37b40f68ddd0282029c0be817b1bce377c1a68c0a814f368c01980531c0a008c05381c902c20fa41f28e0f25aa38020b0c0b900a2013c6f681ed1bba05049298724814f02e404d804f1bba05040bb8df91bbe082c080812d0eb21d4c3d1875f1ff6029a05cc0b91bae0b9c6fc40b985b62fda053c161000a0e1c6fd409b9c1a12bc59a409797ee375a041c4af14ea3832024c2eb0011005617a924c801f012487040059e8e025c754800f02b22e7479780050136025c75480151cde029c6df817902fa3a1471e8fed068a020c2578b75012e3aa4007845d1635020e09e8c1b23821d4c2818082814f3d0c21580b91622026c7a185371e92130479e84af0856025c75480a7002a39bc0078fd102ca140c8e08b650421059600280971d520e0c0738f43085602a40ac857d13c23a1456091e11812490a05ccf430856025c75480a7013614dc7a480151cde003c588845b1e7a2b0c29984eb0afa3a140bb8e3d0172104c1fd8f38800b3ca40028f2f012e3aa40ac80151cde003c0b28e3d05ce1dd467c4165812e3aa40538f29000a0054737814101360564007817d02ee36fc742808b02ca13bc2828f4909c212bc0968753211e241c0568df308a22e520b2c00f012e3aa40be8dbf02ee3a140458005002a39bc0a081590eea1d82002c0971d520054737814101360ffc1fd840307ea029c7a18f391e963cf421381fb082638f40be81771b7e3a1400285030af902e604b8ea902b2067204bc00f03163d1c04b8dbf01723d0c4af842b13c625640c44153a9962f8a05cc09b0a723d242288df3012e36fc97c80971b7e3d1c20f842d28763ce204dc00f14a5025e04d8e851e8e06040bd8e3d012e3f445da8e6f017211442b48f491e7214e422b40b99e8e026c7428d2f0302025c7e88bb51cde05ec71e80e5001e3d0c4af80e101724bc458d82870891) (ReplayFast.packedGroup 6 0x2ef4508859b279a094a109ca110d52084c419922e84274cf4508859b0d222ef48af85e10b9e084c30586cd214a1ff44008571293a10841d8846908762872181c5050a1227ca0e3d039038e3f44131c7ad1fa6097c336867507221cf4192421f8ffe135c7db41c7a0723f441c5825e80ef471c03b40b1843e4f1a03bd33d0087010c839830300ee180418680b10a1e098c5c140b1a0e6180488f86750cda4164a5580b0837b143c57440b19fa2105c12f92c1085d01de0e3860113e22cf41868bdd179601dc0588ab480ef166c2f386d10c1a08640de89dd08d618bc40c8fd10fe201dc5d441bd8bce02fc891846903790c0e8398043065627fa131c601003602fc88f86750cda416404b839107160e4ca268322812f18940c240438086025c0c58a17032727ec2818a5283171804a554097a0b2447c33a86730cda1ba430094ab06121804021830d189a014a021c1c70c021aa404b819329560c3410e884d0ffa010c0c589dc808748442c7804324f9064e300830d0a1e1aa404b860129560c34029818b8dd2071c0c991231fa21464234825f03161fca10ed4d50809025e300809713e208741868691038e166c2f3860b114e1474426855d214a1ff41d88573242206cc1da89dc843b27d404bc33706561aa40e38601061a025c51094dd0a1e0874425858f0b2a1fc4460832d068a02fc3d6903922662d2455d866d0cea0b0c131815f06050d16334814c812f2734300830d0a3e146434981c71402025c50983ab0b2a20cc0ce87fd06da48444d2913313c10cde4dc832b8c020c56281830c838f18040e3830da956294a014c6750cda4fd401443018592028c9b5848906220c02185c533099a52820e3d12d038d0bde19b81c10ef90bc635f819e838f14d415582f127e602fc3d69039267a19b433986750d1a28e417b9133038e0c267ea816b1fa2097c91a842e838f071c6088b0516962af435186a90586184c131830502be0cb4181c185030e0e2ca2742f7a9a60bc2029cfd10299010e185861f082e255410f804307b6014a178c9f905d7143c4f342ab8a0627e2075c0eb09090aa619a8d6b06421afc9b542a386da1a3c2ca819c84770d8c10b823a85431aa439481b3051108ae05186d922be45b41b7828d067208ac18184f6853f147c9f8917b20dd06f6691920909fd013e0278fbb06ea2a1c8f884bd07ba19d4341822903790a662948096825f04fc84f812e8303184ca78416f9f764e741ed816e800300040c040db8002036a146c0010a490a1e00084a0850b00041b4427f80021e6212fc00107bd09760008b848077000401d423380022b72111c0011075066e000819a844300041e94171800205c210dc001116908460008790841700045bb4019800200620eac00106a907260008d42837b000422c41b98002110a0b7c00110c902d60008630811f000442e408580022152037c00127b901b6000885080d700042474069800220c2029c0011021014600087f6809f0004154404d80021f62021c0010f9100de00087be806300043cb4023800200c2010c0010109007e3048595055648cc31740038c162f02000c001167e000a000c8750002068400f806b00a2013c2938fcb0d1219ec1518327070a51aa001c891000206843878002800b179c7ff4001800a294c00080210a3e008c48e83bf225a2464a7c89108047294c00080210046140c4a04023800a147c035806900da01bc1df8503225a24eca6e90828043007c4828503124d00060008a531122144443440018002008422786d700d2008c037912d09220f0c2ff94452072256c1d981b88043294c000800500d201bc01b851f004244b40c98490806f007c4364021806e0014374801f14a601ac0008a7500a601447db8f1b1f4e1c4c32680211f6a15e42888914806f007c529806b000229d400286e900a60144497851f03aa3c6c7d387130c9a00847da857912e1007e021804d00a6013c01b84d10002007c448404d9fa22fea021cfd1077e0004034806f009900de2948043006e10fc3d64037806e14a404780050dd21c4a01bc529006e3f441df408f800211e4021c5290002106c04780431121023e3868036809b10fc37087ad0921010e431852d042100de0009039087e1b8420d401f8a96007c46886de8043014c028864d27dd001613f800500a6013438287090e560efa002c005016a09fa00fc06b00de1504143400584fe1874036806f212216c45be805300a247644404001806e0004442400380d601a400f94912072416462c4001841600041ba88568003082c0e48221186a1464026802100d601a4029805100da01bc00080031e2a3c6497480d707ce346c306836b0d9a449c42688490f12202c021800504ba18b43158827101e0e9404787450799010e1b58295070e099c74e821b0445000e00081c9009a00840298261000a0e1c1c080431d863b2475883e703da050400140438392013401085a7027e05ba000c1c9009a008402980510086013c73d8e6b1cf230f406b83e7000a0e1c1c08e671ce22d640f680010379082e105822104fd082e105804d039200dc034805100da182c119825f000a0afc46a832d066a4cf4444885b10be1a541b683048467082c42b4223827e06f2110c0370392014c026845f110a08842988ac314a6188c119886308d63ec2110c52b1869082e029804d12cd)) (q (ReplayFast.packedGroup 6 0x3e0c17e830f1e1501962628f7e80c70bc49274061a3323584121824b0839015e07080d31ef211446fc400d9e36382473e8f45001a3d8200cc41f093d00561ff854d239d004e6a78013002a31ec0328d4500ae32c40318c950ac615842288d5509660f443e7875b103d005600a8c5b00ae32c40318c9501fa0184023801880cb005462d80571962018c64a80fd00c2004c023844d18f60066068808900310056009801526ee3502031cd4f02aa018c0094061802a35040098035192a00cc62d8d4f01e20fe40aa876f0041016603292fa8027352402c8cdf002a350429e80e100262f1c3b587cb00c235141d39309083e506496a8d5880c3352402c8cdf00262f1c3b287c50ac615841f383cc80b300546a08d4f07f6352402b8cb1008e004c2b2856302b20184664810100ce316c01980dd01161c5c38a872f00b231ec073802103ce1c8c1f39303299e351202cc0571962040402c406780ce05f464a4067802a35046a783fb00c233240ac80670972352402b8cb11aaa207c3ad87b52649019e0ac80151a820fec032c4af09c9018600a8d411a9e0fec02b8cb100c212bc8e785451aaa12cc032406180ae32c400a8d4102ee32546a4806100cb0fc46a240618ac61584099405981ae015c6588047003315942b182ac802b353c00a8c9500ae0a6c6584015802a158c2af8155003235641f683bb00c6016200cc1550072100c00c80611a92014468f80651a62019c0468cde80cf07dc02b8cb101be4b82032c0611a92158c2af801500320eec0aa81d501e210b462d4063896a3572030c55f0ac6005400c8427077501662138d48803301941f583e51a923514030815500a2347c2018057196200640e488d31a62003468640198aca15840788c5b0032343413084f503a100662c1848120cd005600a8cdf0f721d4402b8cb100b232540318019044a3322031c01519be1eec3b3805701f232c202cc7c30e9e015c65880130239006606c817b18b500566a787c10efe018c3de87330f861ee401c80571962011c00985650ac603ec6a48059019e03cc07380ed00ce347c63d8c5b003207dc0f880af011234346988cfb04621c5400a80fd1929016607d8d4902b21f043bf80630f721f1401c85630ac201643e187c100ae32c402380130ac20fd443d81e700ce038c68f8a63040a34340498cfa81f705641ff808d8a9a13a2031c56107d60fb41f28d4f1a9235646a2815901ea0d1c5998d0d050233ea030c44d18f5015e02b8d4e80b30f346a24057829e015c02c8d0d061e34c404681fb097e4c346ac405980ae31140f681e903de01646988cfb1ab21afc25f84c908060bb202cc1ed03de34c49878d5880af0164030805700c502ce0708c1c80c72ed40c140598aca158402c8d0d03a61e043e7856300c501862b2856100b234340e987810f9e158c0308063895e13241e88d4480c315942b080591a1a074c3bc874900ae32540a7873d1992018c255936d1a81016602b8c95063e02cc66f805900c20fec8e7854f1ab901866a0873d188a0184339810e80c3332426b854509f6355425584ef13e101660598cdf061e34c402b8c950ac6158425784c91a8a01846a083e5079e1f1c3dd84ab00b101860a783fb00c2356410193652202082ca1d854f081d018601a814f00c203ec3e680cf0f46008414e81fd19f503ee2648d450096004c03083e9263902ce02b830f03be34c464a814f021a02cc6a083fb022a2f8c3b287690f8a1e7c14e8cfb00c203ea08ac14f09c902ce059805709563252086c0e101be352468f81ff042102ce1878d3100ae077c0598c9481f752546ac40b3860e29c467d408d988a07b40f98d0d19f60c5c18f80b280c7004c8dc40618ac6158425784c91a8a0fa41e7401983d607bc68f80191ab101662b1855f077a167c17783e31a9235142a684c9239d015e622833a802715942b080610026337c0a18147027e32546988cb1061e493c68691b10aca157c02b40138026353a02bc2db05ea0232009c063196204f464a805b00b2015c2b2856302ee05f46648c5b0202022c38a80130e5e1d5c97181311a8212bc171408d837633ea031c05900ae01842b285630ac2045463d806301f604340828cc9192a02340a287171a621de418781d31a19018e0318061027631142b285630ac248d48f79013095e12fc6a2819f079e1f343bf81d3041d04560318061027631142b1856101ce045491a91ef202612bc25f8d45033e0f3c3e6877f0606083e686830f1a62493c0a28c94822b018c030813b0aca158c2b0802d026e23bc082825b192a0514698830f062234340e887810f9e0f346a283f5041e0452181c5650ac2074a115d135045508a604580dd0af505be114816e818f179c06342d9844e0c0c9b882d913fd0c0e4ff83030a06142c613430393fe089c2ff831485b3142c521422785b227b2109c40d08e90586406830d02c2084c113818b118627ec35489b5131606d41444227861a084c0b089f1044e0c0c4ee4227901a294c28e85e70c1617fc4fd88a70b36157442683b10ffa5344317421393ea05860b08bb706de243a0b0c30d101a1b4c45b83250a06084c11389b90d522844144850f036a263c4f0862702c1084e186821310190c962818a16861b44b418683250a062852186c8b906190c9689689f886131a4c34a869115dd084e354933d0426) (ReplayFast.packedGroup 6 0x2cec5978fcb0cfd03ce371867301e63f2c52940fba07203b452f40f38dca1734371867309f240e4079852d087205345d140f380ee03b42878a6881db224c00a40eb9326039e1af801481c718e432083ae81c30d0419f802081bf1b640dc822d0045037610081fd05fd036e0aa803a81af0b4c2dc40d185b2304204ec09d172e168c011400181a2055401b83fb0576084415e887b056e00c426b80d70c7a192422f904311e6528420a84c3097611ec20c80010385035e0aa82bb042200dc20182bd10f6073a068c155006e100c15d8211057a21ec38881ce817b0ae452140bb844e286a057d3590309029e389801481431864050408d8dae029a032c6910d69018e34080da80c30c24456405b872e00c41cc400f87da003a018c393229202340308117070e0e3403181b10726005401882a50dc607e2018c0310342294c032808d00c2045c1c3838d00c606c41c9801500b607e40c380bf035500c60468061022e03cc0cc8021070e0e34031832103620e4c00a81a102f21b8c0fc8a0f00be05ac02581a9006101960468199070e0e34030811700c60c840e581b10726005437181270216019416a408d870e01841c681a107260854808922702ee19ec95e8255043d022ea3a816080cb0a940fc406385ae459c1894061871a018c394838703be0aa4030811280c701841c9808a80c3052c02681a100c20e3403186ff0e5202ec91a824700620f1413e4063854a018c1c9801500c2019402280af011a076c2888361139102be1c98015071a0e1c7a980af138602ce28889b4815f0b9c9278e50808b27144ed8361148500c63018031008a4432049c9c5011b26c41b6899c8117005403081f900cb052c079838d070e0b5c8b69167243a0b4439e90ff064607fc53194690b520792030c393071a01940d0838714a640e403b80611fba1b8c37281e10bca1a3400a8059039a51a40f1808b00e6023404981bd06be143c5984093952622ec3758a96811b27045b0835f1535022e83c8295154216ac0458a290d5239647b4825305d20bec40c94a7023d022e51880bd200101960a58393020a5244093406192da522443e405b87264584370833280b319b4245404b817e093c44b837307f20132020c45301d500567bf804b00b23ad40308535008239cc00a8e4f027a533202cc1a10097012c0208e73002a46d4727404b802a393c02583fb0115012e12c804b1ef23ad407080588097012c00a818302b22e72025c04b02f2370c02d84d7095e010473980151c9e03f409e81a7083e04b43a9908f265637e42288b8d141d012e26b84af002a393c0208e731d6a4704032804b1b8610d4045c4ab1ee5012e0208e73002a393c07e804a80cb135c0d3805ba07244940f08b0c80b30104739801502a6393a025d2750ea21d945f8401580b23de402d804b002a3dfa02ccf7f008239cc02c8e89020211a402d804b00ca15140be88a31b863dcc21e823501164c14397875d14a6058c033c50313b901960208e7300b23a24080804b1f0213bc0be82291b85018e0d08a5280b73dfc02d8f7300c60fd47ba83a307fe3de41f1804b02ee3a24257817d1b86022c8f9930480c7012c0bb8e8900b63dcc25780411ce605f46e1842d00c609947c0406381160404277876280b712bc02580411ce63dfc0bb8e890202018c29a854d0a8a3de47c08065098e3dd499287eb0fda1edc3aa87cb25fe04b41d0805b27c2107c972406580963dfc0bb8e8907f6018c2a28f8109de0104739854d1ef2040426c817d083e370c04580dd0ae9018e1708f7e80b305dc025cf7f00ce3dcc1fd80651d6a018429a8155008239cc02580591d11012e0338f7307f601940aa84e5009615047bc817b1b8610ac75a80610a6a12bc0314067809601942a08f791d6a14d421383eb0082503c739406594a6055475a853d00cd012e75a8f810a72012c5294063808239cc09f818f25f63034744817b1b85012e75a80611efe05540208e731f0204fc0c787650ece1d44847804b095e12cc7ba92c302563a24005817b0aae370c971811b1ee5012e0208e731d6a0184097404180823ad40258f810a72294c020804b0aae3dfc0a7806326b9018607080611ef1018e7bf8063029e010475a804b1f02019429d8067973a3de2032ca5300c7010475a80651c9e050c02580630ab213247ba8f790a6a12bc1f380411d6a012c7c080b30eda1d9420f87c5264e4bfc7b983a127c10196031804b008201942ac40638082012c2aa84af0992136c7ba80411d6a358419d8e4f0286053c0308535031e06243b280f10f8a008413a876f1ee5018606f80d901a63cbc6e18df908ee0182020cf7f0342012c7c080411ef214dc52940418096018c25f8f81008203b40bc8167099e3a2427780651c9e13247ba83ff0d6e08cc7a8801d1dd607f41048f0b1f0615e450940419b86019403181871fa2012c7c08a53008214dc6fc8f7925f20ffc20f8353225a4d2a032cd610675018e91a811100963e0439e94d709f61ffa02bc06326d5012e025806500ae15147bf405789ae3dfa025cf7f009614d471d404b80963dd49288f7e8097019c7a88f7f25b23a244848e4f1d6a050c01a814f0096015c0ca818f21721d943b4909511f24b5c7c18f79080608241f3936f00422cac6fc80e91e5d019e7bf89091c9e3ad40a1803500ca015c0c7876b261e))) (q (q (ReplayFast.packedGroup 6 0xc0224023a03e05fa006c215038206fc011861b0c2a07942fe94610bae0ca416482f526d60c9c33d82b726d6175452780e502f614043ff84d70019008e0df81c105ba085419a82a707aa008c0a8838b274a022c2114023856e0854a308023290601ec0ae807909ce00ea03dc1c1090211f419c802080470adc10a9461038217f452980230d7a01f403d865880fb49bc01d40238bfa51841228329056e0cd41cf8215037e028c03d83b902ae038c0cf810901320eb4011407b968e00ea03cc15101b501de169941280c31554108855680a7000c521404398ca17d44e8403d8daa417c218847921920d6c1ca82bd06ee0fdc070805a800b164481092070009000e001804280533d7c2158dc0800701dc461803d005201e4275870f00c2000c0b081a1225a00542ab85190a12014ca7c89f480c300a438790f11186018401e80290e1e06842ab9371029a130c26d84c1000652ac89681c30b8e01fc03d80ef00fa0e6c110858506d60cb41828375115501fe387903900ee03ac3ee407980ee00a4079870f00060684a4885570a32058401e912d142253e45a58b0501ce29e2014c18b01e6058407685490e1e5244369912d26e20b043368673018228cc1a880970312009492793e305e601fc03c802881830b04339866d0e1e4dc4896818b01da1524a4886d30306061492780c101e2009c012893505e601fc014c39f00520afa076c70f292201dc9b881a10aaa070c1a880f1030603ae0aa893480ab163c2ca91cb1379012e28c836b02e1004e0018a3f2222012c009870f147d004e02580eb01ea45344eb805506d6004c4e083350e5203b4a7081b3132e0a5411d401393f6227407a8a4101d645344eb8fd11412125412886cd06c24cd416180132261015644e8a410c1603d48a689d700aa265c02580ed93f6502407640f5a9da27ea04ed16722be45b481482d70bc208b40b4809d00460f6423340eb8d3227ea025c04b01d608ac4e0404b81d62704a488a3f13f653b44eb80eb1382524451f801506c6265c4fd804b01db14544f440eb800628fc07589d706c20052075ca3f002a0d9499e899680df000c51f404b8dae104403793df278611b402540d1866a0b2435e837527ed03260d0839a8177091c44340b18342155a045c40101ea0082042c6bf088d01ce17b93df0c0602fc04280b10445019e20184010aa5010e045912d00e6019c064804315b6294c01e800309e6212c3f880670d5248bc56c4043819244b452980730086140c59c40438192019c0218a53007a01cc28e850301750326001803d14a601cc2818067008644b4064801300c203444da84f310923f34425884d0c161aa436682c31046262c10b84f1069d03465298073225a0aaa064c043007a1474001805309e62134852860b00c203445de859b0e8208f4064857280e744b403989f100e627e4529803d0dd2000c10e884d0ffa27d42cd9211038e277205dc003007a1aa482d884d214a2cdc001827114ad01ce0398a53017644b417540bb80e600f4374912d038e2852039c67f0006019c01e86e9008601cc3d686730176071c50840bb8d5253e491785191066445c85289b904e2263a039c0431366271c4c4807313c9019e52993f30176019c4f8850f27e62782033c50500cd02ee03b8729066a077c01e86e9078a044c12f949107160aa2039c2170b360b0c1af827101da0de4401815f02321e1c0c380a9047d00f6571803d083e02ec03b8ae3101a03ac039803d0a1e294c079c70f0a4e20a2075d4b115c628f446194b115c600f4406800300ee294c07e850309d603ac23580f3080e1b3c2f58b3d14da2f2c10b84ff0c0e041207ec03d1186294c00180772962028c57180fd179627c4348859b0dce171c0828bd3116220643f893f11fa22ea2082c33505961df207ec03d118619fa079cbd30a06303a075c46b0bd615842ca86090dd622c459e8a6d13e2205c368821702e503464c9835f15dd014e59c8af306be299a01ec80d007a014ca6986650e0a01dc57280eb1659014e517803d901a00f45718b31101a014c16c8b4e80a720348968b5d00a63f445a2405380061ab440693f315be0a242fa81b50762059452c403d800601dc01e8ae300a644b49f987ad01a20b642cd8b0714fe0e741af81b510ee0a241b5869f0d560cb4a16805880a72b8c4f6403d807a1c1421c403da25a00f403b800326e20684387949114c22e7c1478ae8807b00f40e3805281db0b0c138821706be3daa029cfd113bd00f603b84af007a52448e285cd04be0e2c9608094807b01dc406807300061ab489686d1092a00f45cf8ae90586300201ec4af04be40e41c58262800700f43828a4100ee265c0768fd10116014c01e870d14721c3c51180f3029a000c28f8a08800717b400182970a1e2ac2001c46b0c16527c00188150d6209cc7e181811571014e079803d0e1a28e4076870f1446014c2c791cb145103ee1e2830080a7014c07d8a2a80a7484402940fb903220543f78fc322b253544e083c5141103ce01e80ed0e1e1c140e340ed942e00f43878192807b27ec079803d064a288a01ec0fd00ee03ec01e80ed14d103ee03b80fb01f900f6079803d0a12300a01ec0f300ee00f42848a7a807b0edc07e93410586068410b88930f064bb401e40fd81e6022c81c8b4d1676142459740f3811640e4371867301e6) (ReplayFast.packedGroup 6 0x241b3800f003a29347408101005241e416d8806805307b40898e9c803b00c41c48cf5001e00241c0801d005207ec0f68ed11d3a06a4926831b056209dc0ef83f304fd00a601883891b660b3400e8ec9008e003c004801503b2388c0148ed1005e0f9c1f58ec31d7e0e9c96a402f80661c9416d9216805300c41c48ec91b66379c04482cd0066003c00483ef12361c943998ecf05b64cac982800126c6107c75f88cb005d0076007820500120e2400a803101ee4d3415f8ed103f6076471180011d9d005e1ba800f002302ec02b8389070200c483c8bc3202a0004013892d278a049452982851761003e1c4800f002a0dbc394811a801f08c40048389002a00c400e800f1cce3a640a082e503e60cc43cd879d0ea21dc40db80110f09003e00e800f149a0adc1188009071200541bb8031028e00a4083872902f6049c9d993d9002e2e240408035032e1d9c3b4908f0f3e00e417292be807337a42a88db6806b14d46298bb10076476c22586bf00c61352014c01d001e29341188009071200540a3802905ca07cc198879b0f3a1d443b881b7002247b43c28e12805339a46f48e2f01a6054a00ec389001e29349298231001200541c080310e520c649278945003a051c0148de91c5e034c01a82e70e4a0f8c026814f1df500a617283310f3a1d243b88028803b3a6474e8e2309620b3c8bc400f8e520a94118800907120054018801d001e03940c2401da49e0c6400e814709522514198879d0e921dc40148e2f0ade3a0a014c1b722f200449538e30803b388c740801d1d31003e00782e503e6022c4da80291cce3a040a08101100d00a60f9814706621e7c3b485110321003e74c8e691bd209ec741400987020e240148dc100623ac400a813100ae37dc069818d0eca1d9c84a8749001e39c400482471dc60124721817b020500261c08389001e39c40188eb1026200a46e080571bee034c0c687670e921d9484a80ef002a159c743817b1602390c004804905b604147718371242e417c05d400f87020e240188eb1026200a46e080571bee034c0c687670e9234fc00a80a9001e4b3496c836f01361bfc74380831c85003e0548381071200c475881310052370402b8df701a606343b290950ed61da47b3800f0a72294a007c3810712053c0188eb100ae37dc069813100ce048405b80b100c24cbc02881ff1eae3da47848039001d019e0a780ef07120e0401882b3048e01344908ee300ce3d6c0388f68824303bc58081038ace3a1a054c38107123d92041c0830236091c771405784f20392014c381071200c4758813101b234fc00a90170ece423c0ad8231005239c41b7811b042a0cec7b2402987120e0400a80311d62036409890170ece423c0ad82391dc608143b2875100ae14d4054837702a604ac50f8e43001612bc056803b025a00a202bc381071200c4758813101b202a400a836b032e1d943b38751211e056c11882391dc6081402b8e7114a60dd41b7812b0242046c0058103067202b409c8029091a00da02bc389070200c475880d90262065c3b3908f015206245298381071200540188eb101b2056c11c8ee3040a4dac69f814900c2132c02b41319a7e2e2c5ac809b1ec904861188389070200c431481210261056e94b80ab1d0e02245268df68177081405d415994a627fc28880538216014a0aac71122b602320a8c3630e410236046814b027f520409f414ba902038a046c14b00fe0234071414ba902278444e941f1436134c1d88a0102961aa4347905f0b1e0ff40a893690a321b044f88833105642947e187d720de1bbc4098a130b6e184c1e490f91f7626a20a8d0c920be08340cd414d86c645344e3408d8bf602320a5d481142d042e085889d14a5042e35c83772256042a0a2c50301c1050ea0b80c081fb13ac08740dd878a004c14680fd021e006e1e285e905921afc084801b06d604f4283850b1421006e16481a10e5235ac00d81a901ba071207ec3c5142a142c4fc40bf8d521b044158fc3028a412a027c0130132038434986bf017e039c027808b0592050c07e80c1033a0516800836b039a35aa027c0bf01ce004c070869301b61aa426e84db0586013c07e80c10d82158441688211fa2038a0a1d1cb150e163c1b5819c817f004c07086930132036c1b6819d0532043204bc9ad13aa0cbc4df401b8c0602fc00d8096827f145464b40fb8dae0ce407d413d93ea0a844fd413b8e520cd437f807302260b247e882dd064e19ec17c4139813226544fc834913a900360068728826f1a442c9829e803f1aac00f4133a76a125444d84ac807f202c3fe94112782073414a803e82633ac46fb8dc116b229aa057c0e5015d02d6294809c80f31ae49984013802628e2016c079016900960168025026e0932097c25d056e1f72096c15504210086201815b004102f634c826e8007000c05e40a78006029a08fc0030a7d047600182068237000c0fc41178006076a08ac003130d044600184de8197000c065410f8006283a086c0031829042e0018b0280bf000c02f410980063092082c003027103f600194a481eb000c13e40f380064342078c003111d03b6001888a81d7000c50540e7800626ba071c0031431038600189fc81b7000c4ec40c1800628d204cc0031475022e00189c280ff000c4f5407d8006266203dc003145901e600186a4808b)) (q (ReplayFast.packedGroup 6 0x212c075806f01c21fc43f093b5286e0cb4094924880c7014c03786a900c6036c034906f0dde0304309849b01cd01a602980eb0216004e009800280c701ac034807100c60382038c05300de1aa4a3c80e7068641bc03880810181018e035805300de1aa4a3c80e7068603ac290806300f202068b5811a80f30344031406b8586022c035807180a601bc354947901ce41bc06880c080d7014c075810b0a42000c28f8a5300a601bc161808b0cc61aa4a3c80e701a2030402c803d017e19ec7e54059804a0162034c06900a601bc354947901ce03ac3d4834f0b7e085c3d2807d22d6018c070406981d6014c03786a905be019e07380e10fe201bc02986cd0d2612549fd91530285018e24a806f0d26014c36680c10ac20a0c4e7851f007a0176529802500b900ee0168212802f000401780250075003e00b800e800f18a40034061a9e6003a02ec14b001d016e09f800e809f18a402740018002003a02cc08d001d0036006800e80af18a40534051900a003a026d0cd001d01262f8800e808f24fc00740459766003a020cc29001d00f6314810c807752e40074039811e003a01bc37d001d00d6219800e806710a40074031a046003a017c619001d00b62fd800e805311fc00740258e22003a011c65d001d00864c1829913ed005e00087110191004e28f914d14a5004600b8012801f27e404c8511001d00260d0839f0012016a007ca530132142c28a8a1513ce51d491489d5140e28e444e813b147a26fc1b082c3012e44cc007883f0179003e3f880990d9602e49fd94171461002e1b780b4800f0dd4152816d02f2032a000c00b0e22294c329838f0022003c2fd82af057a0024018825f22aa03340038b8d18aa00040c186bf004a05d400ac02d22bd001e15782bd001e17ec005865322aa033400880310e22097c31e838f0012001c20691c309a60c2c55681f4800f003c2fd800b0ca6455400880310e22097c31e838f056e0abc00491f728ea001c0d6822f035e0164042400b801e00c400a8a53001611e45d8400b801e002c82f40158042003c15e80090062016c00a84870ab64eec03440158066004600782b700121c0400884d70e0e3dfc3838079007a046a007c0230012005416b86d9005200bc52982b7055e0af40188359001e18f4324847b030a05a406f83d904fd008e01780230dd200ce018825e802b00a40178a5300461ba415b82af057a0024018801516024d64019818904be00040eb8c63022a1afc0518095078a02941854033855e00549ac8029005e294c15b803110b2000462a4015805200bc5298023056e0abc0048031006600d400a8c2c806b00bc018803314a600a40ab82b7057a00d2019c02f01ea0adc15e80310dae00cc01ac63d0c9211ec0c24033805e008c15b82af001200c400a8f8f0a5a135a014c02908fa00da00ad02b022a0052014c0090062491415e8081025d008e0148023001200440888a52801f00c415b8859176200048cc800e804700a415d80310e220a1c011806b0ab500a6014802f88fe1c4415b82af006221642ad80af000100a626b802900a627b428a89fe8053294c15e800900621c1c02d8bb108fa04ba011c00903450086143833c802f055403740118e0e185a007c1a50309002e15d82bd00120084327805a80130e240188015001e002c1b7800905ba4dac08d8247031100261ba800f0012091c0084009801604d418e836f06ea0c641c4801506ee0dac01882950012046c02282b7009a005c00986a9004626fc4d8899d0bd20a8c55189bd0b1e0f5c2c5402386c227548fe89d0802f022c06d806f01ce02643548219206621247e690ad02be008a004c377071200541b7801700520e040ef8119078a0b6c005813506ea003c18c820500120dac0188295005e01f407680f101b601bc07380e301c21aa430984970d2651e4426884b0f121ff43ed902d22fa07b406182cd00660afc04c80f71132163c08684ad227204241d88444806700c401b800107c60d2a017c3c5005e262c285898e805f0d8c4e6850b139100a64cd812300a5005e1e2837706d60a5415b8017003b0b6450d40198a1627fa00bc01301ba01ec8fe8098801700640078017048e08c4018838900120d9c00e82cd001636cc0438de68017091c11880f90eca002c1488da2803b003c00b8249048e0e2400e802901b2095c636804080530e240078017048e00c400e89790482092467a841d1d9100765268019001e005c123823100120e24018801d1b663a040809297210a1e1200ec01d172636aa00ec0f900171d9c84787650ea202ac00587848033003c00b8247046200c41c4800906ce399c6d480d9031a1d9c84780ab2532022472d8a4d1bb9005e1c4801906ea003c00b8ddd01d203340139014802f0e2401880191cce005c6d4800906ce29aa00cc00f0226002401481ed03f6017400e8375002e003c1c48f211b724d3478c802f1bda03e40448767211e4c1405680191e2100be1c48009005207b41ba81fb1e423474007820501d20afc32280a0805300741ba8031071200241b3800f040a005401482bf019e03e43b4879f005e0cc2014c01d06ea005c018838900120d9c01482cd0066308c198403387120054017c36f020900a615e800f00120e24526802906620b6c95d936280531e6c3cf87510ed2089480b8daa803b0dd400b80310712) (ReplayFast.packedGroup 6 0x2889d000a000c00b80050006016400380250002016c4ee4003800600242af8a2e8013002c0048003138a27fc00085e9000a00440068299141a1ab424a800e801b002c00284eb0012000c4e28011000228dc14586ab001a0d74545400f84d2120a005c0031436000400c8003800217a4004800500221aa4005800f001a2a2c41f87e10fe2004c4f88015139a119416189a50006280414c82371425000e3f884af27f6505c001401593e2000428d836b0d520b4400a8a0104da12549fd93b51426163c19686bd0121004ea3a841700022a2c41f87f110821ff4405868f0d520f8428c851b06d6182c2f480131392235c313801f13ee05bc838401380021aa428d836b0026105c002821b1f96409407f81dd0045004e0008a8b107e1fc428d836b000a09b49fd93b50b1e0cb410d8fcb004e00ac33d829301ae0ad2006c00500020d841b2800d28ea046c9bd8042801f00040058005001226d44dc800f28ea046c9bd85151365003e004800b137226d4000800500221a3c310851b107e1fc4a3a809300aa3f449fd89b6801b273499e898e80170014008800909d61aa4000868f000a142c08489b526f6262c1b287a707c220fc3f894e900410026002801100160cd4002800d001e0094004400f8e5206cc4fa86a90511003639481b304560cd435480050002142c28a805900361bfc16e800d00e60a244f2400d85921aa4000868f000a0034424871d0c42003c09d80c71421003e0028001021205344c4400da0660dac04a400b800a004400e84eb1fa2016450686ad0e5206cc1448a2e800f142c0004005800e00140ac400786ee16b4297810e800b294c0008511000e04f40024007800e043c0028a5300020f14005800d13f6262c4f7868f0bee240c1b1865f1342183c06889f6801b294c28880008017001408783c50019001e529800129fa08ac002c007000a000400583610025002e0008a530a26002c0038005001e004c014916b133e0cbc4f44029800e003c0098a5300021444002913313420cbc4fd401394a653f4000400f94a6000428880071392294c00280010a22262c43387a700ea047a005c10f14a60004002800b0d5e004c003811b0a2200a401682c30d36003c017815f02a2262a017c03900bd00b616182df134100a652980010a22001c4e4402393960d5c4d1401380161abc07e8007000a004c08e89cd05860b7c4d2913301e9004e00586af000e00040028a530a22144c4e4836105860b7c00786d7082e014401a899e801f00041b086af0ac21a6c2f483e104d2146490d400b800253d45294007a67a51d40028a53000203f44c7836f22ce17dc1b287a7134a20e43098fc306fe280404e85191406285a002ca5301660002001d42500030004003800b00050006003805300de1aa4009800f20621bbc28c8003022e000402787f5018203840d0855320a211a403f800500f50006029806f0d52004c0079031022e001c1b586ef0a32000401280290062008c0228a5d20c2011a003c05300de1aa4009800f20621bbc00180f30dae0f140458fc5093a105c0af80c1005e036c08b8007006a01f410b802d0f56429455b807a800f014c03786a90026003c818802f022e000c37780f31f8a0f1408580070236015a017c053002601bc354800f0dde03cc0259030801f00bc06d836f006651d4007803701c500ce01780db05a2212c3f8884d1016000c35f806f00660dec24d80c128220734191832d0456502c34a808a806700bc06d884d0ffa000c073933d00fa22642c7915d007900be01780e3006600de0a28a52806700cc017800300a60d0c02780e301c2000c28494a300fd00ce01780e301c21424281807f002e294a017cfd10005004e00180530c26183c07387f50181000e07080530006183c060861301ce472c2c7801302be414c06d85bb01d601bc36693fb139e20ac7e1806a8007000c017805f287a004a017c0e1000601fc28480e2800701ec075806f0216014c070802f01c6000c3d294f910961fc40248065018100be070807b0026057c075805300de1aa436b802f10962c24377402f80de014c35487f127f60194917858f0182010402485190065004e075806f0216018c426884b10921e243f18013005e038c00192410812170c2de85c1080e102c01b869301c100de02986cd00de1aa406d80e309321fc407880ed10460b1c16287190e7e1f9c01b86bd0d82163c8e592dd01ce045c0e6826704d60354062403780fe014c03780c1006e4fec14f8516806f163c01e8001008100be36b801301b6018c42587f10fc21f6c426878901d6014c03786a901e203b401786bd006e022c164890b0926038434993b527f60cb42c781fb2396039c08b8613043203ec17f8133064e01dc1f681cd00da099c135851901aa41dc392403781d6018c00980db10923f3442580530586027c033402f90961fc403780c1005e00f49fd80e0805f13ac02e805300de04dc03d402d858604141a74013a8ea03ac0318013005e212c3f8806110921f8c08580e32482101c016807e805f213401f933d00f900b601d802d009a00dc017853308aa0394532403f81821ff4037803d0bda2264073837b0c4e00fa030c0eb00de042c02980030a3e294c0708061007a4fea009c0eb00a6042c009836f00c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28559 : (runProg 6 (evenMask 217) (s28559,get4 s28559 0) p28559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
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
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4495 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h15 h44 h46 h64 h78 h79 h91 h94 h96 h103 h106 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28559 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3782,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1004 68),(R (R Z5021 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1863 68),(R Z5824 u114 114),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2788 117),(R Z7015 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4104 u15 15) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1167,Z5174,Z1167,Z1167⟩,⟨(R u103 Z2066 103),Z6074,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u121 Z2940 121),(R Z7306 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4508,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1337 u94 94),Z5389,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2347,Z6374,Z2347,Z2347⟩,⟨Z3261,Z7576,Z3261,Z3261⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4732,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u96 Z1637 96),Z5685,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2646,Z6642,Z2646,Z2646⟩,⟨Z3506,(R (R Z7767 u64 64) u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3835,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1058 117),(R (R Z5038 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1925,Z5845,Z1925,Z1925⟩,⟨(R u117 Z2845 117),Z7080,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4150 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1208 u32 32),(R Z5205 u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2125 121),Z6158,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2956 57),Z7426,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4586 u106 106),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u91 Z1388 91),(R Z5415 u124 124),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2413,(R Z6454 u94 94),Z2413,Z2413⟩,⟨Z3341,(R Z7632 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1659,(R Z5705 u124 124),Z1659,Z1659⟩,⟨Z2680,Z6719,Z2680,Z2680⟩,⟨Z3585,(R Z7817 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3877,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1103,(R (R (R Z5055 u15 15) u79 79) u124 124),Z1103,Z1103⟩,⟨(R Z1974 u110 110),Z5868,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2896,Z7126,Z2896,Z2896⟩⟩,⟨⟨Z277,Z4258,Z277,Z277⟩,⟨Z1235,Z5294,Z1235,Z1235⟩,⟨Z2220,Z6226,Z2220,Z2220⟩,⟨(R (R Z3073 u44 44) u64 64),Z7468,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4640 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1432 96),(R Z5556 u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2485,(R Z6537 u94 94),Z2485,Z2485⟩,⟨Z3386,Z7676,Z3386,Z3386⟩⟩,⟨⟨Z901,(R (R (R Z4949 u15 15) u79 79) u124 124),Z901,Z901⟩,⟨(R Z1760 u106 106),(R Z5773 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2731 53),(R Z6838 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3639⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4074 u15 15) u79 79),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1135,Z5137,Z1135,Z1135⟩,⟨(R u103 Z2026 103),Z6002,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u57 Z2914 57),Z7196,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4410 u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1291,(R Z5353 u106 106),Z1291,Z1291⟩,⟨(R Z2290 u106 106),(R Z6310 u94 94),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3206 u94 94),Z7516,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4680 u114 114),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1507,(R Z5585 u124 124),Z1507,Z1507⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6568 u64 64) u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3445,(R Z7724 u44 44),Z3445,Z3445⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z4994 u15 15) u79 79),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1815,(R Z5790 u114 114),Z1815,Z1815⟩,⟨(R u117 Z2751 117),Z6934,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3787,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1012 68),(R (R (R Z5026 u15 15) u79 79) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1888 53),Z5828,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2807 53),(R Z7028 u44 44),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4112 u15 15) u79 79) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1176,(R Z5179 u114 114),Z1176,Z1176⟩,⟨Z2071,Z6102,Z2071,Z2071⟩,⟨(R u121 Z2944 121),(R (R Z7361 u64 64) u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4560 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1370 91),Z5399,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u46 Z2353 46),Z6394,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u96 Z3300 96),(R Z7587 u64 64),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R (R Z4909 u15 15) u79 79),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R u96 Z1641 96),Z5692,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2662,Z6664,Z2662,Z2662⟩,⟨Z3540,(R Z7782 u44 44),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1065 117),(R (R (R Z5042 u15 15) u79 79) u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1937,(R (R Z5854 u114 114) u124 124),Z1937,Z1937⟩,⟨Z2859,Z7087,Z2859,Z2859⟩⟩,⟨⟨Z228,(R Z4178 u124 124),Z228,Z228⟩,⟨(R u96 Z1213 96),Z5257,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2145,Z6178,Z2145,Z2145⟩,⟨(R u57 Z3000 57),(R Z7433 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z493,(R Z4598 u114 114),Z493,Z493⟩,⟨(R u91 Z1392 91),Z5524,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u103 Z2432 103),(R Z6474 u44 44),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3355,(R Z7642 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4931 u15 15) u79 79) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R Z5760 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2698,(R Z6763 u64 64),Z2698,Z2698⟩,⟨Z3593,(R Z7825 u44 44),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3882,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1115,Z5076,Z1115,Z1115⟩,⟨(R u103 Z2007 103),Z5954,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2900,(R (R Z7132 u44 44) u94 94),Z2900,Z2900⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z4282,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5303,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2224,(R Z6253 u94 94),Z2224,Z2224⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z7478 u64 64),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4650 u114 114),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1469,(R Z5560 u114 114),Z1469,Z1469⟩,⟨Z2489,(R Z6545 u94 94),Z2489,Z2489⟩,⟨Z3413,(R Z7686 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R Z915 u114 114),(R (R (R Z4969 u15 15) u79 79) u106 106),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1765,(R (R Z5777 u106 106) u114 114),Z1765,Z1765⟩,⟨(R u117 Z2738 117),(R Z6862 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1153,(R (R Z5154 u106 106) u124 124),Z1153,Z1153⟩,⟨Z2030,Z6022,Z2030,Z2030⟩,⟨(R u57 Z2926 57),(R Z7214 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4484,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1302,Z5362,Z1302,Z1302⟩,⟨(R (R Z2294 u106 106) u124 124),Z6328,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3211,(R (R Z7526 u44 44) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z631 78),Z4694,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5666 u106 106) u114 114),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6581 u44 44),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3471,(R Z7732 u64 64),Z3471,Z3471⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4999 u15 15) u79 79) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1828 4),(R Z5803 u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2755 53),(R Z6958 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1018,(R (R (R Z5030 u15 15) u79 79) u114 114),Z1018,Z1018⟩,⟨(R u117 Z1905 117),Z5834,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2819 53),(R Z7048 u44 44),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z4116 u15 15) u79 79),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1180,(R Z5184 u124 124),Z1180,Z1180⟩,⟨Z2082,Z6122,Z2082,Z2082⟩,⟨(R u57 Z2948 57),(R Z7401 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4568 u106 106) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1377 91),(R (R Z5405 u114 114) u124 124),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u46 Z2360 46),Z6422,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u96 Z3310 96),(R Z7611 u64 64),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z4914 u15 15) u79 79),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1651 96),(R Z5696 u114 114),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2667,(R Z6678 u44 44),Z2667,Z2667⟩,⟨Z3550,(R Z7795 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R (R Z5047 u15 15) u79 79),Z1076,Z1076⟩,⟨Z1957,(R Z5859 u114 114),Z1957,Z1957⟩,⟨(R Z2881 u64 64),(R Z7106 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z253 u14 14),Z4198,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1218,(R (R Z5274 u106 106) u124 124),Z1218,Z1218⟩,⟨Z2200,(R Z6193 u94 94),Z2200,Z2200⟩,⟨(R u57 Z3011 57),(R Z7443 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4624,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5531,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u103 Z2444 103),(R Z6493 u94 94),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3373,(R Z7659 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z859,(R (R Z4938 u15 15) u79 79),Z859,Z859⟩,⟨Z1712,(R Z5764 u106 106),Z1712,Z1712⟩,⟨(R (R Z2716 u114 114) u124 124),Z6791,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3601,(R (R Z7836 u44 44) u64 64),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4050 u15 15) u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1124 u94 94),(R Z5085 u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u103 Z2012 103),Z5970,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2904,(R Z7144 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z335 4),Z4298,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5312,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2237,Z6270,Z2237,Z2237⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7488 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4657,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1473,(R Z5566 u114 114),Z1473,Z1473⟩,⟨Z2500,(R (R Z6550 u44 44) u94 94),Z2500,Z2500⟩,⟨Z3422,(R (R Z7696 u64 64) u94 94),Z3422,Z3422⟩⟩,⟨⟨Z940,(R (R (R Z4973 u15 15) u79 79) u114 114),Z940,Z940⟩,⟨(R Z1791 u39 39),(R Z5781 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u117 Z2742 117),(R Z6876 u44 44),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4090 u15 15) u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1158,Z5158,Z1158,Z1158⟩,⟨(R Z2053 u39 39),Z6034,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u121 Z2932 121),(R Z7247 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4492 u114 114),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1316,(R Z5377 u106 106),Z1316,Z1316⟩,⟨Z2313,Z6342,Z2313,Z2313⟩,⟨(R Z3233 u64 64),(R Z7541 u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4704,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1581 96),(R Z5670 u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2581,Z6594,Z2581,Z2581⟩,⟨Z3489,(R Z7746 u94 94),Z3489,Z3489⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1848 68),Z5813,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2759 53),(R Z6977 u44 44),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),(R (R Z5034 u15 15) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5838 u114 114),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7070,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4126,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1203 u32 32),(R Z5190 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2095 57),Z6138,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2952 57),(R Z7410 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z440,(R Z4576 u106 106),Z440,Z440⟩,⟨(R u91 Z1384 91),Z5411,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2401,Z6442,Z2401,Z2401⟩,⟨Z3321,(R Z7622 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z4919 u15 15) u79 79),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5700,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2673,Z6702,Z2673,Z2673⟩,⟨Z3570,(R Z7807 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3873,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1093,(R (R (R Z5051 u15 15) u79 79) u124 124),Z1093,Z1093⟩,⟨Z1969,Z5864,Z1969,Z1969⟩,⟨Z2890,(R Z7113 u44 44),Z2890,Z2890⟩⟩,⟨⟨Z264,(R Z4242 u124 124),Z264,Z264⟩,⟨Z1224,(R Z5282 u124 124),Z1224,Z1224⟩,⟨(R Z2213 u44 44),Z6210,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7460 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4634,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1423 91),(R Z5547 u106 106),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 Z2458 46),Z6512,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3380,(R Z7666 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z887,(R (R Z4944 u15 15) u79 79),Z887,Z887⟩,⟨Z1734,(R (R Z5768 u106 106) u114 114),Z1734,Z1734⟩,⟨(R u53 Z2725 53),(R Z6817 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3632,(R (R Z7848 u44 44) u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z4058 u15 15) u79 79),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R Z1128 u94 94),Z5114,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2020 103),Z5986,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2908,(R Z7172 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z345 4),Z4374,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R Z5334 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2241,Z6298,Z2241,Z2241⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7502 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4668,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1497 u94 94),(R Z5576 u114 114),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2505,(R Z6561 u94 94),Z2505,Z2505⟩,⟨Z3428,(R Z7713 u44 44),Z3428,Z3428⟩⟩,⟨⟨(R u91 Z948 91),(R (R Z4977 u15 15) u79 79),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u103 Z1802 103),(R Z5785 u106 106),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u117 Z2747 117),Z6902,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4096 u15 15) u79 79),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1163,Z5168,Z1163,Z1163⟩,⟨(R u103 Z2059 103),Z6054,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u121 Z2936 121),(R Z7277 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z384,Z4498,Z384,Z384⟩,⟨Z1330,(R Z5381 u106 106),Z1330,Z1330⟩,⟨(R Z2342 u110 110),Z6358,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3245,(R Z7558 u44 44),Z3245,Z3245⟩⟩,⟨⟨(R u78 Z680 78),Z4720,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1588 96),(R Z5681 u114 114),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2623,Z6618,Z2623,Z2623⟩,⟨Z3500,(R (R Z7758 u64 64) u94 94),Z3500,Z3500⟩⟩,⟨⟨(R u4 Z989 4),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1857 68),Z5818,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2781 117),(R (R Z7000 u64 64) u94 94),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3783,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1006 68),(R (R Z5022 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1864 68),(R (R Z5825 u114 114) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2789 117),Z7020,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4106 u15 15) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1169,Z5176,Z1169,Z1169⟩,⟨Z2067,Z6078,Z2067,Z2067⟩,⟨(R u121 Z2941 121),(R Z7319 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4510,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1338,Z5390,Z1338,Z1338⟩,⟨(R u46 Z2349 46),Z6378,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3263,(R Z7577 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R (R Z4904 u15 15) u79 79),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R u96 Z1638 96),Z5686,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2649,Z6646,Z2649,Z2649⟩,⟨Z3530,(R (R Z7768 u64 64) u94 94),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3837,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1059 117),(R (R (R Z5039 u15 15) u79 79) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u46 Z1929 46),Z5846,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7081 u64 64),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4158,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1209,Z5250,Z1209,Z1209⟩,⟨(R u121 Z2126 121),Z6160,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2979 121),Z7428,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4587 u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 Z1389 91),(R Z5416 u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2423 u15 15) u39 39),Z6462,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3351,(R Z7633 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4928 u15 15) u79 79),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u1 Z1663 1),(R Z5706 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2681,(R Z6730 u64 64),Z2681,Z2681⟩,⟨Z3586,(R Z7818 u44 44),Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,⟨Z1105,(R (R Z5056 u15 15) u79 79),Z1105,Z1105⟩,⟨(R Z1975 u110 110),(R Z5872 u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2897,(R Z7127 u64 64),Z2897,Z2897⟩⟩,⟨⟨Z281,Z4266,Z281,Z281⟩,⟨(R u57 Z1242 57),(R Z5298 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2221,Z6238,Z2221,Z2221⟩,⟨(R Z3074 u64 64),(R Z7473 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4644,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1447,Z5557,Z1447,Z1447⟩,⟨Z2486,(R Z6538 u94 94),Z2486,Z2486⟩,⟨Z3388,(R Z7677 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z911,(R (R Z4950 u15 15) u79 79),Z911,Z911⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5774 u106 106) u114 114),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u53 Z2735 53),(R (R Z6847 u64 64) u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4076 u15 15) u79 79),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1137,(R Z5149 u106 106),Z1137,Z1137⟩,⟨(R u103 Z2027 103),Z6006,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u57 Z2918 57),(R Z7197 u44 44),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4418,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1296,Z5356,Z1296,Z1296⟩,⟨(R (R Z2291 u106 106) u124 124),Z6318,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R (R Z3207 u94 94) u110 110),(R Z7521 u64 64),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4682 u114 114) u124 124),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1509,Z5586,Z1509,Z1509⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6570,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3446,(R Z7725 u44 44),Z3446,Z3446⟩⟩,⟨⟨(R u91 Z961 91),(R (R Z4995 u15 15) u79 79),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1818,Z5795,Z1818,Z1818⟩,⟨(R u117 Z2752 117),Z6940,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3789,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1013 68),(R (R Z5027 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1891 53),(R Z5829 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2808 53),(R Z7029 u44 44),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4113 u15 15) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1177,(R (R Z5180 u114 114) u124 124),Z1177,Z1177⟩,⟨Z2072,Z6110,Z2072,Z2072⟩,⟨(R u121 Z2945 121),(R Z7369 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4562 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1372 91),Z5402,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u46 Z2354 46),Z6402,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3304,(R (R Z7596 u64 64) u94 94),Z3304,Z3304⟩⟩,⟨⟨Z758,(R (R (R Z4911 u15 15) u79 79) u106 106),Z758,Z758⟩,⟨(R u96 Z1642 96),(R Z5693 u114 114),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2663,Z6666,Z2663,Z2663⟩,⟨Z3545,(R Z7786 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),(R (R (R (R Z5044 u15 15) u79 79) u114 114) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u46 Z1939 46),(R Z5855 u114 114),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2875,Z7089,Z2875,Z2875⟩⟩,⟨⟨(R Z249 u14 14),Z4182,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1215,(R Z5269 u106 106),Z1215,Z1215⟩,⟨(R u46 Z2154 46),Z6182,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3001 57),(R Z7434 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4600 u114 114),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1393 91),Z5525,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u103 Z2435 103),Z6482,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3357,(R (R Z7647 u44 44) u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4932 u15 15) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R Z5761 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z6778 u64 64),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,⟨Z3594,(R (R Z7826 u44 44) u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3883,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1118,(R Z5078 u106 106),Z1118,Z1118⟩,⟨(R u103 Z2008 103),Z5958,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2901,(R Z7134 u94 94),Z2901,Z2901⟩⟩,⟨⟨(R u103 Z317 103),Z4286,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u121 Z1268 121),Z5306,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2228,Z6258,Z2228,Z2228⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7480 u44 44),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4652 u114 114),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1470,Z5562,Z1470,Z1470⟩,⟨Z2497,(R Z6546 u94 94),Z2497,Z2497⟩,⟨Z3417,(R Z7687 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R Z916 u114 114),(R (R Z4970 u15 15) u79 79),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1787 u39 39),(R (R Z5778 u106 106) u114 114),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u117 Z2739 117),(R Z6864 u44 44),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4086 u15 15) u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1155,(R Z5155 u106 106),Z1155,Z1155⟩,⟨Z2044,(R Z6026 u64 64),Z2044,Z2044⟩,⟨(R u57 Z2929 57),(R Z7226 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4486,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1305,(R Z5374 u106 106),Z1305,Z1305⟩,⟨Z2295,(R Z6330 u44 44),Z2295,Z2295⟩,⟨Z3230,(R (R Z7530 u64 64) u94 94),Z3230,Z3230⟩⟩,⟨⟨(R u78 Z632 78),Z4696,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1553,(R Z5667 u106 106),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6582 u44 44),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3472,(R (R Z7736 u44 44) u94 94),Z3472,Z3472⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5000 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1831 4),(R Z5805 u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2756 53),Z6964,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R (R Z5031 u15 15) u79 79),Z1023,Z1023⟩,⟨(R u117 Z1907 117),(R Z5835 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2821 53),(R Z7052 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4118 u15 15) u79 79),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1181,Z5186,Z1181,Z1181⟩,⟨Z2083,Z6126,Z2083,Z2083⟩,⟨(R u57 Z2949 57),Z7403,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4570 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1378 91),(R Z5407 u114 114),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u46 Z2362 46),Z6426,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R Z3311 u124 124),(R Z7613 u44 44),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z4915 u15 15) u79 79) u114 114),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1652 96),(R Z5697 u114 114),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2668,(R Z6680 u44 44),Z2668,Z2668⟩,⟨Z3563,Z7797,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3862,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1087,(R (R (R Z5048 u15 15) u79 79) u124 124),Z1087,Z1087⟩,⟨Z1962,(R (R Z5860 u114 114) u124 124),Z1962,Z1962⟩,⟨(R Z2883 u64 64),Z7107,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4214 u106 106),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u96 Z1219 96),(R Z5275 u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2207,(R Z6194 u94 94),Z2207,Z2207⟩,⟨(R u57 Z3013 57),(R (R Z7448 u44 44) u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z523,(R Z4626 u114 114),Z523,Z523⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5543 u106 106),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2450 u79 79),(R Z6494 u94 94),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3375,Z7660,Z3375,Z3375⟩⟩,⟨⟨Z864,(R (R Z4940 u15 15) u79 79),Z864,Z864⟩,⟨Z1724,(R (R Z5765 u106 106) u124 124),Z1724,Z1724⟩,⟨(R Z2717 u124 124),(R Z6792 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3602,(R Z7842 u64 64),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4052 u15 15) u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1125,Z5087,Z1125,Z1125⟩,⟨(R u103 Z2013 103),Z5974,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2905,Z7146,Z2905,Z2905⟩⟩,⟨⟨(R u4 Z339 4),(R Z4302 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5328,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2238,(R Z6276 u44 44),Z2238,Z2238⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7496 u44 44),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4658,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1487,(R Z5572 u114 114),Z1487,Z1487⟩,⟨(R Z2502 u110 110),(R (R Z6552 u44 44) u94 94),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3424,(R Z7704 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4974 u15 15) u79 79),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u103 Z1796 103),(R Z5782 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u117 Z2743 117),(R (R Z6877 u44 44) u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4091 u15 15) u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1160,Z5164,Z1160,Z1160⟩,⟨(R Z2055 u39 39),Z6042,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u121 Z2933 121),(R (R Z7256 u64 64) u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4494,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1317,(R Z5378 u106 106),Z1317,Z1317⟩,⟨Z2321,(R Z6346 u64 64),Z2321,Z2321⟩,⟨(R Z3234 u64 64),Z7544,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z645,Z4706,Z645,Z645⟩,⟨(R u96 Z1583 96),(R Z5671 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2582,Z6602,Z2582,Z2582⟩,⟨Z3493,(R (R Z7747 u64 64) u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1851 68),(R Z5814 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2760 53),(R Z6981 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1039 53),(R (R Z5035 u15 15) u79 79),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 Z1914 117),(R Z5839 u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2836 117),Z7071,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4128,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1205,(R Z5191 u124 124),Z1205,Z1205⟩,⟨(R u57 Z2100 57),Z6142,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2953 57),Z7417,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4578 u106 106) u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1385 91),(R Z5412 u124 124),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2402,(R Z6445 u64 64),Z2402,Z2402⟩,⟨Z3323,(R Z7624 u44 44),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4920 u15 15) u79 79),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5701,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2677,(R Z6708 u64 64),Z2677,Z2677⟩,⟨Z3581,(R Z7809 u44 44),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3874,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1098,(R (R Z5052 u15 15) u79 79),Z1098,Z1098⟩,⟨(R Z1971 u110 110),Z5865,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2893,Z7116,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z268 78),Z4246,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u96 Z1226 96),(R Z5286 u114 114),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2216,Z6212,Z2216,Z2216⟩,⟨(R u121 Z3039 121),Z7462,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z546,Z4636,Z546,Z546⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z5548 u106 106) u124 124),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2463,Z6524,Z2463,Z2463⟩,⟨Z3382,Z7671,Z3382,Z3382⟩⟩,⟨⟨Z888,(R (R Z4945 u15 15) u79 79),Z888,Z888⟩,⟨Z1735,(R Z5769 u106 106),Z1735,Z1735⟩,⟨(R u53 Z2726 53),(R Z6824 u44 44),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4060 u15 15) u79 79),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1129,(R Z5128 u106 106),Z1129,Z1129⟩,⟨(R u103 Z2021 103),(R Z5989 u94 94),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2909,(R Z7187 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u4 Z346 4),(R Z4382 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1288,Z5336,Z1288,Z1288⟩,⟨Z2273,Z6302,Z2273,Z2273⟩,⟨Z3158,(R Z7507 u44 44),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z592 68),(R Z4674 u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1498 u94 94),Z5582,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2506 u110 110),(R Z6562 u94 94),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3430,(R Z7717 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u91 Z952 91),(R (R Z4978 u15 15) u79 79),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u103 Z1803 103),(R (R Z5786 u106 106) u124 124),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2748 117),Z6910,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4098 u15 15) u79 79) u114 114),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1164,(R Z5169 u124 124),Z1164,Z1164⟩,⟨(R u103 Z2060 103),(R Z6061 u94 94),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 Z2937 121),(R Z7282 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z387,(R Z4502 u124 124),Z387,Z387⟩,⟨Z1334,Z5382,Z1334,Z1334⟩,⟨(R Z2344 u110 110),(R Z6361 u94 94),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3247,(R (R Z7560 u44 44) u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u78 Z683 78),(R Z4724 u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u91 Z1590 91),Z5682,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2634,Z6622,Z2634,Z2634⟩,⟨Z3501,(R (R Z7760 u44 44) u94 94),Z3501,Z3501⟩⟩,⟨⟨(R u4 Z990 4),(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1859 68),Z5821,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2782 117),(R Z7008 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3784,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z5023 u15 15) u79 79) u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1871,(R Z5826 u114 114),Z1871,Z1871⟩,⟨(R Z2805 u114 114),(R Z7021 u64 64),(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4108 u15 15) u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1172,Z5177,Z1172,Z1172⟩,⟨Z2068,(R Z6082 u44 44),Z2068,Z2068⟩,⟨(R u121 Z2942 121),(R Z7342 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4556 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1339 u94 94),Z5393,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u46 Z2350 46),(R Z6382 u44 44),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u96 Z3294 96),(R Z7583 u44 44),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R (R Z4905 u15 15) u79 79),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u96 Z1639 96),Z5689,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2660,(R Z6654 u44 44),Z2660,Z2660⟩,⟨Z3531,(R Z7775 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3839,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1062 117),(R (R Z5040 u15 15) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1931,Z5849,Z1931,Z1931⟩,⟨(R u117 Z2847 117),Z7083,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4166 u114 114),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1210 96),Z5253,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2128 121),Z6162,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z2998 u106 106) u114 114) u124 124),(R Z7429 u44 44),(R (R (R Z2998 u106 106) u114 114) u124 124),(R (R (R Z2998 u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4588 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u91 Z1390 91),Z5417,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2428,Z6466,Z2428,Z2428⟩,⟨Z3352,(R Z7638 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z811,(R (R Z4929 u15 15) u79 79),Z811,Z811⟩,⟨(R u1 Z1672 1),Z5707,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2683,(R Z6738 u94 94),Z2683,Z2683⟩,⟨Z3589,Z7821,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3880,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1108,Z5071,Z1108,Z1108⟩,⟨(R Z1976 u110 110),(R Z5914 u94 94),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2898,(R Z7129 u94 94),Z2898,Z2898⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R Z4274 u106 106),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u57 Z1253 57),(R Z5299 u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2222,Z6242,Z2222,Z2222⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z7474 u44 44),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4646,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1450,Z5558,Z1450,Z1450⟩,⟨Z2487,(R Z6541 u94 94),Z2487,Z2487⟩,⟨Z3390,(R Z7679 u44 44),Z3390,Z3390⟩⟩,⟨⟨(R Z913 u114 114),(R (R Z4951 u15 15) u79 79),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z5775 u106 106) u114 114),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u53 Z2736 53),(R Z6855 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1146,(R Z5150 u106 106),Z1146,Z1146⟩,⟨(R u103 Z2028 103),(R Z6010 u44 44),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u57 Z2921 57),Z7200,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4474 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1299,(R Z5357 u114 114),Z1299,Z1299⟩,⟨(R (R Z2292 u106 106) u124 124),Z6322,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R Z3208 u94 94) u110 110),(R Z7523 u94 94),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4688 u114 114),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1518,(R Z5664 u106 106),Z1518,Z1518⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6578,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3469,(R (R Z7726 u44 44) u64 64),Z3469,Z3469⟩⟩,⟨⟨Z966,(R (R (R Z4996 u15 15) u79 79) u114 114),Z966,Z966⟩,⟨(R u4 Z1822 4),(R Z5796 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2753,(R Z6941 u44 44),Z2753,Z2753⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3801,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1015 68),(R (R Z5028 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5830,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2810 53),(R (R Z7030 u44 44) u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4114 u15 15) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1178,(R Z5182 u114 114),Z1178,Z1178⟩,⟨Z2073,Z6114,Z2073,Z2073⟩,⟨Z2946,(R Z7389 u44 44),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z424 65),(R Z4564 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1373 91),(R Z5403 u114 114),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u46 Z2356 46),(R Z6409 u94 94),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u96 Z3305 96),(R Z7604 u64 64),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4912 u15 15) u79 79),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1649 96),(R Z5694 u114 114),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2665,(R Z6670 u64 64),Z2665,Z2665⟩,⟨Z3547,(R Z7788 u44 44),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z5045 u15 15) u79 79) u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u46 Z1942 46),(R Z5856 u114 114),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2878,Z7093,Z2878,Z2878⟩⟩,⟨⟨(R Z250 u14 14),Z4186,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u96 Z1216 96),(R Z5270 u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2160 u44 44),Z6186,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u57 Z3002 57),(R Z7439 u44 44),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4602,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1394,(R Z5526 u114 114),Z1394,Z1394⟩,⟨(R u103 Z2438 103),Z6486,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3359,(R Z7650 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4933 u15 15) u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),(R (R Z5762 u106 106) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2714 u114 114) u124 124),Z6781,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,⟨Z3596,(R Z7834 u44 44),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3884,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1121,Z5080,Z1121,Z1121⟩,⟨(R u103 Z2010 103),Z5962,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2902,(R Z7135 u94 94),Z2902,Z2902⟩⟩,⟨⟨(R Z328 u79 79),(R Z4290 u114 114),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1270 121),Z5309,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2233,Z6262,Z2233,Z2233⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7481 u44 44),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4654,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1471,(R Z5563 u124 124),Z1471,Z1471⟩,⟨Z2498,(R Z6548 u94 94),Z2498,Z2498⟩,⟨Z3418,(R Z7691 u94 94),Z3418,Z3418⟩⟩,⟨⟨Z917,(R (R Z4971 u15 15) u79 79),Z917,Z917⟩,⟨(R Z1788 u39 39),(R Z5779 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u117 Z2740 117),(R Z6873 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4088 u15 15) u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1156,(R Z5156 u106 106),Z1156,Z1156⟩,⟨Z2047,(R Z6028 u64 64),Z2047,Z2047⟩,⟨(R u121 Z2930 121),Z7227,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4488,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1310,(R Z5375 u106 106),Z1310,Z1310⟩,⟨(R u46 Z2297 46),Z6338,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3231,(R Z7534 u44 44),Z3231,Z3231⟩⟩,⟨⟨(R u78 Z633 78),(R Z4698 u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1568,(R Z5668 u106 106),Z1568,Z1568⟩,⟨Z2576,(R Z6584 u44 44),Z2576,Z2576⟩,⟨Z3475,(R (R Z7743 u44 44) u94 94),Z3475,Z3475⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5001 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1834 4),(R Z5806 u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2757 53),(R Z6970 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),(R (R Z5032 u15 15) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5836 u124 124),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2833 117),Z7056,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4120 u15 15) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1182,Z5188,Z1182,Z1182⟩,⟨(R u57 Z2086 57),(R Z6129 u94 94),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2950 57),Z7404,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4572 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1379 91),Z5408,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 Z2365 46),(R Z6430 u44 44),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3317,(R Z7617 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4917 u15 15) u79 79),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5698,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2671,(R Z6682 u44 44),Z2671,Z2671⟩,⟨Z3566,Z7801,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3866,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,(R (R Z5049 u15 15) u79 79),Z1088,Z1088⟩,⟨Z1963,(R (R Z5861 u114 114) u124 124),Z1963,Z1963⟩,⟨(R Z2884 u64 64),(R Z7108 u94 94),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4230 u114 114),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u96 Z1222 96),(R Z5276 u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2210 u44 44),Z6202,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z3036 121),(R (R Z7452 u64 64) u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4628 u114 114),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5544 u106 106),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2454,Z6502,Z2454,Z2454⟩,⟨Z3376,Z7661,Z3376,Z3376⟩⟩,⟨⟨Z882,(R (R (R Z4942 u15 15) u79 79) u106 106),Z882,Z882⟩,⟨Z1726,(R Z5766 u106 106),Z1726,Z1726⟩,⟨(R (R Z2718 u114 114) u124 124),(R Z6801 u44 44),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,⟨Z3613,(R Z7846 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4054 u15 15) u79 79),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1126 u94 94),Z5103,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u103 Z2014 103),Z5978,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2906,(R Z7164 u44 44),Z2906,Z2906⟩⟩,⟨⟨(R u4 Z340 4),Z4310,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5330 u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2239,Z6286,Z2239,Z2239⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7500 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4659,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1495 u94 94),(R Z5573 u114 114),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2503 u110 110),(R Z6557 u94 94),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3425,(R Z7707 u44 44),Z3425,Z3425⟩⟩,⟨⟨(R Z942 u27 27),(R (R Z4975 u15 15) u79 79),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u103 Z1797 103),(R (R Z5783 u106 106) u124 124),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u117 Z2744 117),(R Z6883 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4092 u15 15) u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1161,Z5165,Z1161,Z1161⟩,⟨(R u103 Z2057 103),Z6046,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u121 Z2934 121),(R Z7264 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4495,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1328,(R (R Z5379 u106 106) u124 124),Z1328,Z1328⟩,⟨Z2334,(R Z6348 u64 64),Z2334,Z2334⟩,⟨(R Z3235 u64 64),(R Z7545 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z651 u79 79),Z4716,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5675,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2585,Z6606,Z2585,Z2585⟩,⟨Z3495,(R (R Z7753 u64 64) u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u4 Z986 4),(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1853 68),Z5816,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2761 53),(R Z6987 u44 44),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z5036 u15 15) u79 79) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1917 117),(R Z5842 u114 114),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2843 117),(R Z7072 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4134,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1206 u32 32),Z5192,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2121 121),Z6146,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2954 57),(R Z7422 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4580 u106 106) u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u91 Z1386 91),Z5413,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2404,(R Z6448 u64 64),Z2404,Z2404⟩,⟨Z3331,(R Z7625 u44 44),Z3331,Z3331⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4921 u15 15) u79 79),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 Z1657 96),(R Z5702 u124 124),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2678,(R Z6710 u64 64),Z2678,Z2678⟩,⟨Z3582,(R Z7810 u44 44),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3875,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1100,(R (R Z5053 u15 15) u79 79),Z1100,Z1100⟩,⟨(R Z1972 u110 110),(R Z5866 u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2894,(R Z7117 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u78 Z269 78),Z4248,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u96 Z1228 96),Z5288,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2217,(R Z6214 u44 44),Z2217,Z2217⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7466,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4638 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5550 u106 106),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u46 Z2469 46),Z6526,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3384,(R Z7672 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z892,(R (R Z4947 u15 15) u79 79),Z892,Z892⟩,⟨Z1736,(R Z5770 u106 106),Z1736,Z1736⟩,⟨(R u53 Z2728 53),Z6827,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4066 u15 15) u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1132,Z5130,Z1132,Z1132⟩,⟨(R u103 Z2024 103),(R Z5990 u94 94),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2910,Z7188,Z2910,Z2910⟩⟩,⟨⟨(R u4 Z347 4),(R Z4398 u114 114),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1289,Z5338,Z1289,Z1289⟩,⟨Z2275,Z6306,Z2275,Z2275⟩,⟨(R Z3180 u64 64),Z7510,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z595,(R Z4676 u114 114),Z595,Z595⟩,⟨Z1499,Z5583,Z1499,Z1499⟩,⟨Z2507,(R (R Z6565 u64 64) u94 94),Z2507,Z2507⟩,⟨Z3441,Z7721,Z3441,Z3441⟩⟩,⟨⟨(R u91 Z954 91),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1805,(R (R Z5787 u106 106) u124 124),Z1805,Z1805⟩,⟨(R u117 Z2749 117),(R Z6916 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4100 u15 15) u79 79) u114 114),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1165,Z5170,Z1165,Z1165⟩,⟨(R u103 Z2062 103),(R Z6062 u94 94),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u121 Z2938 121),(R Z7284 u44 44),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4504 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1335 u94 94),Z5383,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2345 u110 110),(R Z6362 u94 94),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3258,(R Z7566 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u78 Z689 78),(R Z4726 u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1594,Z5683,Z1594,Z1594⟩,⟨Z2635,(R Z6626 u64 64),Z2635,Z2635⟩,⟨Z3503,(R (R Z7761 u44 44) u94 94),Z3503,Z3503⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1860 68),Z5822,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2783 117),Z7009,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3786,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1010 68),(R (R Z5025 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),(R Z5827 u114 114),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2806,(R Z7026 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z175,(R (R (R Z4110 u15 15) u79 79) u124 124),Z175,Z175⟩,⟨Z1175,(R Z5178 u114 114),Z1175,Z1175⟩,⟨Z2070,Z6094,Z2070,Z2070⟩,⟨(R u121 Z2943 121),(R Z7352 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4558 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1340 u94 94),Z5396,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u46 Z2351 46),Z6390,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u96 Z3299 96),Z7586,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R (R Z4907 u15 15) u79 79),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u96 Z1640 96),Z5691,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2661,(R Z6656 u44 44),Z2661,Z2661⟩,⟨Z3534,(R Z7781 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3841,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1064 117),(R (R Z5041 u15 15) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u46 Z1935 46),Z5852,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7085 u94 94),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z225,Z4174,Z225,Z225⟩,⟨Z1212,Z5254,Z1212,Z1212⟩,⟨(R Z2131 u106 106),Z6174,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2999,Z7432,Z2999,Z2999⟩⟩,⟨⟨(R Z490 u106 106),Z4592,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1391 91),(R Z5522 u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u103 Z2429 103),Z6470,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3353,Z7641,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4930 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R Z5759 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2684,(R Z6747 u64 64),Z2684,Z2684⟩,⟨Z3591,(R Z7824 u44 44),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3881,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1114,Z5072,Z1114,Z1114⟩,⟨(R u103 Z2005 103),Z5947,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2899,(R Z7131 u94 94),Z2899,Z2899⟩⟩,⟨⟨(R Z304 u39 39),(R Z4276 u106 106),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u57 Z1254 57),(R Z5302 u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2223,Z6246,Z2223,Z2223⟩,⟨(R Z3076 u44 44),Z7477,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u4 Z563 4),Z4648,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1459,Z5559,Z1459,Z1459⟩,⟨Z2488,(R Z6542 u94 94),Z2488,Z2488⟩,⟨Z3412,(R (R Z7681 u44 44) u64 64),Z3412,Z3412⟩⟩,⟨⟨(R Z914 u114 114),(R (R Z4967 u15 15) u79 79),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R (R Z5776 u106 106) u114 114) u124 124),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u117 Z2737 117),(R Z6858 u44 44),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4083 u15 15) u79 79) u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1151,(R Z5153 u106 106),Z1151,Z1151⟩,⟨(R u103 Z2029 103),Z6018,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u57 Z2922 57),(R Z7201 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4476 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1300,Z5358,Z1300,Z1300⟩,⟨(R Z2293 u124 124),Z6326,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z7525 u94 94),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4690 u114 114),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5665 u106 106),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6580,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3470,(R Z7731 u64 64),Z3470,Z3470⟩⟩,⟨⟨Z970,(R (R Z4998 u15 15) u79 79),Z970,Z970⟩,⟨(R u4 Z1825 4),(R Z5802 u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2754 53),(R Z6945 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3803,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1016 68),(R (R Z5029 u15 15) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1903 117),Z5831,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2817 53),(R Z7036 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z188 1),(R (R Z4115 u15 15) u79 79),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1179,Z5183,Z1179,Z1179⟩,⟨Z2076,Z6118,Z2076,Z2076⟩,⟨(R u57 Z2947 57),Z7400,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4566 u106 106) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1375 91),(R Z5404 u114 114),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u46 Z2359 46),Z6418,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u96 Z3306 96),(R Z7607 u44 44),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4913 u15 15) u79 79),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u96 Z1650 96),(R (R Z5695 u114 114) u124 124),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2666,(R Z6672 u64 64),Z2666,Z2666⟩,⟨Z3548,(R (R Z7790 u44 44) u64 64),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1070,(R (R (R Z5046 u15 15) u79 79) u114 114),Z1070,Z1070⟩,⟨Z1954,(R Z5858 u114 114),Z1954,Z1954⟩,⟨(R Z2880 u64 64),(R Z7094 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z251,Z4190,Z251,Z251⟩,⟨(R u96 Z1217 96),(R Z5273 u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2189,Z6190,Z2189,Z2189⟩,⟨(R u57 Z3010 57),Z7442,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4616,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1410,(R Z5529 u124 124),Z1410,Z1410⟩,⟨(R u103 Z2441 103),(R Z6492 u64 64),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3372,(R (R Z7651 u64 64) u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4935 u15 15) u79 79),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,(R Z5763 u106 106),Z1706,Z1706⟩,⟨(R Z2715 u114 114),(R Z6788 u44 44),(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3599,(R Z7835 u44 44),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3885,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1123 u94 94),Z5081,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u103 Z2011 103),Z5966,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2903,(R (R Z7136 u64 64) u94 94),Z2903,Z2903⟩⟩,⟨⟨Z334,Z4295,Z334,Z334⟩,⟨(R u121 Z1271 121),(R Z5311 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2236,Z6266,Z2236,Z2236⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7482 u44 44) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4656,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1472,Z5565,Z1472,Z1472⟩,⟨Z2499,(R (R Z6549 u44 44) u94 94),Z2499,Z2499⟩,⟨Z3420,(R Z7695 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4972 u15 15) u79 79),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1789,(R (R Z5780 u106 106) u124 124),Z1789,Z1789⟩,⟨(R u117 Z2741 117),(R Z6875 u44 44),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4089 u15 15) u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1157,Z5157,Z1157,Z1157⟩,⟨(R Z2052 u39 39),Z6030,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 Z2931 121),(R Z7237 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4490 u114 114),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1313,(R (R Z5376 u106 106) u114 114),Z1313,Z1313⟩,⟨(R u46 Z2299 46),Z6340,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R Z3232 u64 64),(R Z7538 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4700 u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R Z5669 u106 106) u124 124),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2580,Z6592,Z2580,Z2580⟩,⟨Z3488,(R Z7745 u94 94),Z3488,Z3488⟩⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1837 4),Z5809,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2758 53),Z6976,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z5033 u15 15) u79 79) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5837,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2834 117),Z7068,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4122,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1186,Z5189,Z1186,Z1186⟩,⟨(R u57 Z2089 57),(R Z6130 u94 94),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2951 57),(R Z7406 u44 44),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z436,(R Z4574 u106 106),Z436,Z436⟩,⟨(R u91 Z1381 91),(R Z5409 u124 124),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 (R Z2374 u14 14) 46),Z6438,(R u46 (R Z2374 u14 14) 46),(R u46 (R Z2374 u14 14) 46)⟩,⟨Z3319,(R Z7618 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R (R Z4918 u15 15) u79 79) u124 124),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z5699 u124 124),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2672,(R (R Z6686 u44 44) u64 64),Z2672,Z2672⟩,⟨Z3568,Z7806,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3868,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1090,(R (R Z5050 u15 15) u79 79),Z1090,Z1090⟩,⟨Z1966,(R Z5862 u114 114),Z1966,Z1966⟩,⟨(R Z2885 u64 64),Z7110,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z263 78),Z4238,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u96 Z1223 96),Z5278,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2212 u44 44),Z6206,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z3037 121),(R Z7456 u44 44),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4632,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1422 91),(R (R Z5545 u106 106) u114 114),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 Z2456 46),Z6510,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3378,Z7665,Z3378,Z3378⟩⟩,⟨⟨Z885,(R (R Z4943 u15 15) u79 79),Z885,Z885⟩,⟨Z1729,(R Z5767 u106 106),Z1729,Z1729⟩,⟨(R u53 Z2721 53),(R Z6805 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3620,(R (R Z7847 u44 44) u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4056 u15 15) u79 79),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1127 u94 94),(R Z5105 u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2018 103),Z5982,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2907,(R Z7165 u44 44),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z341 4),Z4311,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),Z5333,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2240,Z6294,Z2240,Z2240⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7501,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4662 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1496 u94 94),(R Z5575 u114 114),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2504 u110 110),(R Z6560 u94 94),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3427,(R Z7711 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z947,(R (R (R Z4976 u15 15) u79 79) u124 124),Z947,Z947⟩,⟨Z1799,(R Z5784 u106 106),Z1799,Z1799⟩,⟨(R u117 Z2745 117),(R Z6900 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4094 u15 15) u79 79),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1162,(R Z5166 u114 114),Z1162,Z1162⟩,⟨(R u103 Z2058 103),Z6050,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u121 Z2935 121),Z7270,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4496,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1329,(R Z5380 u106 106),Z1329,Z1329⟩,⟨Z2336,Z6350,Z2336,Z2336⟩,⟨Z3237,(R Z7552 u44 44),Z3237,Z3237⟩⟩,⟨⟨(R u78 Z679 78),Z4718,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5680,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2613,(R Z6610 u44 44),Z2613,Z2613⟩,⟨Z3498,(R (R Z7754 u44 44) u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1854 68),(R Z5817 u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2762 53),(R Z6991 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3833,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1056 117),(R (R Z5037 u15 15) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1924,Z5843,Z1924,Z1924⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7076,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4142,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1207 u32 32),(R Z5202 u114 114),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2123 121),(R Z6150 u44 44),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2955 57),Z7423,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4584 u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u91 Z1387 91),Z5414,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2407,(R Z6453 u94 94),Z2407,Z2407⟩,⟨Z3337,(R (R Z7626 u44 44) u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4925 u15 15) u79 79),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5704,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2679,Z6716,Z2679,Z2679⟩,⟨Z3583,(R (R Z7811 u44 44) u64 64),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3876,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1101,(R (R (R Z5054 u15 15) u79 79) u124 124),Z1101,Z1101⟩,⟨Z1973,(R Z5867 u124 124),Z1973,Z1973⟩,⟨Z2895,Z7122,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z274 78),Z4250,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1231,Z5291,Z1231,Z1231⟩,⟨Z2219,Z6224,Z2219,Z2219⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7467 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4639 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1431 96),Z5552,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6532 u64 64),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3385,(R Z7673 u44 44),Z3385,Z3385⟩⟩,⟨⟨Z895,(R (R Z4948 u15 15) u79 79),Z895,Z895⟩,⟨Z1738,(R Z5772 u106 106),Z1738,Z1738⟩,⟨(R u53 Z2729 53),(R Z6828 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4068 u15 15) u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1134,(R Z5135 u124 124),Z1134,Z1134⟩,⟨(R u103 Z2025 103),Z5998,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2911,Z7190,Z2911,Z2911⟩⟩,⟨⟨(R u4 Z351 4),Z4406,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1290,Z5339,Z1290,Z1290⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6309 u94 94),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3205 u110 110),(R Z7511 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z599,(R Z4678 u114 114),Z599,Z599⟩,⟨Z1505,(R Z5584 u124 124),Z1505,Z1505⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6566 u64 64) u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3443,(R Z7722 u64 64),Z3443,Z3443⟩⟩,⟨⟨Z956,(R (R Z4993 u15 15) u79 79),Z956,Z956⟩,⟨(R u103 Z1808 103),(R Z5788 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2750 117),(R Z6931 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4102 u15 15) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1166,Z5171,Z1166,Z1166⟩,⟨(R u103 Z2064 103),Z6070,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u121 Z2939 121),Z7295,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4506,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1336 u94 94),Z5388,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2346 u110 110),Z6370,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3259,Z7567,Z3259,Z3259⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4730,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u91 Z1597 91),(R Z5684 u124 124),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2639,(R Z6634 u44 44),Z2639,Z2639⟩,⟨Z3505,(R (R (R Z7762 u44 44) u64 64) u94 94),Z3505,Z3505⟩⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1862 68),(R Z5823 u114 114),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2787 117),Z7014,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28559 ok28559)
