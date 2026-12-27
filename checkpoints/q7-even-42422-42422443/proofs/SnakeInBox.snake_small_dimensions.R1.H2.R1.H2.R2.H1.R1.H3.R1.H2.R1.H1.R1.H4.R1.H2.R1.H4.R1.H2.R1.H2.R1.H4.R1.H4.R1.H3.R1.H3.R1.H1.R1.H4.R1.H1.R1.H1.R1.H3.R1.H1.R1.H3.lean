import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s20019 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131953475846196) (lf 155653) (lf 155653)) (node (lf 33538393350181) (lf 999883789738131478) (lf 33538393350181) (lf 33538393350181)) (lf 8265082710607389065360) (lf 3457325)) (node (node (lf 10403045515) (lf 138546787582038) (lf 10403045515) (lf 10403045515)) (node (lf 1515671) (lf 999917874867535898) (lf 1515671) (lf 1515671)) (lf 14967062734) (lf 3457381)) (node (node (lf 810731505810817156) (lf 6936714439023520940044) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 104466222547104) (lf 990896383437815856) (lf 104466222547104) (lf 104466222547104)) (lf 1941675) (lf 13690830853)) (node (node (lf 4228079639) (lf 103363622961166) (lf 4228079639) (lf 4228079639)) (node (lf 12248998395249496195084) (lf 15571058792) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 8389566549) (lf 131948912361500))) (node (node (node (lf 1335443) (lf 9298239979323086733370) (lf 1335443) (lf 1335443)) (node (lf 97318524510351) (lf 7010555464011580047382) (lf 97318524510351) (lf 97318524510351)) (lf 1540279456911474710) (lf 3473723)) (node (node (lf 5301985295) (lf 15301804132) (lf 5301985295) (lf 5301985295)) (node (lf 94905178124558541550665770) (lf 999902482107170848) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1013431976714764496) (lf 3482023)) (node (node (lf 5972959257) (lf 7969930265536739541004) (lf 5972959257) (lf 5972959257)) (node (lf 1026930679425286276) (lf 999903583497863228) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16980517101) (lf 14630821978)) (node (node (lf 11208532131) (lf 14899331086) (lf 11208532131) (lf 11208532131)) (lf 8707854109071898132676) (lf 1711436586065756220) (lf 12482723884))) (node (node (node (lf 1171591) (lf 131955086458956) (lf 1171591) (lf 1171591)) (node (lf 62125695672337) (lf 999917874599100438) (lf 62125695672337) (lf 62125695672337)) (lf 15034163352) (lf 3457357)) (node (node (lf 3288604689) (lf 999877191997177868) (lf 3288604689) (lf 3288604689)) (node (lf 68723570860085) (lf 990906277968871456) (lf 68723570860085) (lf 68723570860085)) (lf 129757741613220) (lf 3391869)) (node (node (lf 3959660571) (lf 6493929531958414721038) (lf 3959660571) (lf 3959660571)) (node (lf 7047028807) (lf 114361960628286) (lf 7047028807) (lf 7047028807)) (lf 1974385) (lf 131948911886364)) (node (node (lf 10847144907794660253702) (lf 6936714443421567451156) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 122609439694991) (lf 3227913) (lf 835628))) (node (node (node (lf 1253521) (lf 1080989262411497556) (lf 1253521) (lf 1253521)) (node (lf 33538930286629) (lf 6936804518712649908250) (lf 33538930286629) (lf 33538930286629)) (lf 122060489179290) (lf 3359067)) (node (node (lf 1812111379) (lf 5903651734897633214476) (lf 1812111379) (lf 1812111379)) (node (lf 12819325103) (lf 104464611000356) (lf 12819325103) (lf 12819325103)) (lf 132506789388457) (lf 138547525812268)) (node (node (lf 33537051025421) (lf 6493974567954688507918) (lf 33537051025421) (lf 33537051025421)) (node (lf 15638143177) (lf 999917877820325958) (lf 15638143177) (lf 15638143177)) (lf 8892402629997261095088) (lf 13825064988)) (node (node (lf 15637749927) (lf 103364025614356) (lf 15637749927) (lf 15637749927)) (lf 101553901283135817486237712) (lf 3293463) (lf 102266661453876)))) (node (node (node (node (lf 548875) (lf 112162668904506) (lf 548875) (lf 548875)) (node (lf 90671650296583557193433100) (lf 6936696430122569564182) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 8855446076609772716176) (lf 3244337)) (node (node (lf 13624369291) (lf 1026940569861783642) (lf 13624369291) (lf 13624369291)) (node (lf 1368215) (lf 14765211674) (lf 1368215) (lf 1368215)) (lf 193520556769312) (lf 3408231)) (node (node (lf 10256777027746147745798) (lf 7969786150348663422988) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4765294659) (lf 999913478297354288) (lf 4765294659) (lf 4765294659)) (lf 130857723052202) (lf 1008919575289135182)) (node (node (lf 1318945) (lf 8560145012202737745934) (lf 1318945) (lf 1318945)) (lf 114912724082885) (lf 7852433461) (lf 1135039055815114780))) (node (node (node (lf 106501) (lf 113263388508236) (lf 106501) (lf 106501)) (node (lf 131403519221903) (lf 103364159832086) (lf 131403519221903) (lf 131403519221903)) (lf 66526426882133) (lf 3547567)) (node (node (lf 927820697673220230) (lf 16912449638) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 94905178124557991190806554) (lf 990896382364074016) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1013431976446263456) (lf 3473779)) (node (node (lf 12416393367) (lf 118756651761676) (lf 12416393367) (lf 12416393367)) (node (lf 56630687948871) (lf 108864268189756) (lf 56630687948871) (lf 56630687948871)) (lf 16980484301) (lf 15301910628)) (node (node (lf 29140078338083) (lf 5903651739295679725588) (lf 29140078338083) (lf 29140078338083)) (lf 8707854107422429315212) (lf 16980476124) (lf 13825065004))) (node (node (node (lf 335879) (lf 125358150811726) (lf 335879) (lf 335879)) (node (lf 11879702697) (lf 14899396630) (lf 11879702697) (lf 11879702697)) (lf 1794139) (lf 3375445)) (node (node (lf 10805715087) (lf 6051198665889813790732) (lf 10805715087) (lf 10805715087)) (node (lf 33538661785629) (lf 118757993938976) (lf 33538661785629) (lf 33538661785629)) (lf 1908841) (lf 3506557)) (node (node (lf 120409073868947) (lf 990874390923231246) (lf 120409073868947) (lf 120409073868947)) (node (lf 5973352521) (lf 14765506622) (lf 5973352521) (lf 5973352521)) (lf 62129454063665) (lf 11677319196)) (node (node (lf 1384489) (lf 8560027921910960783380) (lf 1384489) (lf 1384489)) (lf 8781650092566125297862) (lf 3195149) (lf 16912449580))) (node (node (node (lf 1646745) (lf 131949449314388) (lf 1646745) (lf 1646745)) (node (lf 93091568025196665124454420) (lf 7305757414586021543962) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 139103322218701) (lf 3490139)) (node (node (lf 1220629) (lf 7969687071156861091852) (lf 1220629) (lf 1220629)) (node (lf 12819341489) (lf 127554355527716) (lf 12819341489) (lf 12819341489)) (lf 128108407095464) (lf 1135002772669693998)) (node (node (lf 33537050976269) (lf 999887087736193038) (lf 33537050976269) (lf 33537050976269)) (node (lf 6107553867) (lf 14765572166) (lf 6107553867) (lf 6107553867)) (lf 958563) (lf 688156)) (node (node (lf 12416589993) (lf 990906277163565076) (lf 12416589993) (lf 12416589993)) (lf 132505178595533) (lf 3473693) (lf 113261777895476)))) (node (node (node (node (lf 1204357) (lf 102262635151418) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307602444) (lf 7674566193072293806102) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 48933972254741) (lf 3473717)) (node (node (lf 80999653353768227677749252) (lf 14630715482) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1405154423310975000) (lf 7010555469509138186272) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 123710025212065) (lf 3309929)) (node (node (lf 1677910037) (lf 990893082486964236) (lf 1677910037) (lf 1677910037)) (node (lf 1613893) (lf 14899609648) (lf 1613893) (lf 1613893)) (lf 7584194605) (lf 688133)) (node (node (lf 6509830169) (lf 999907978457432078) (lf 6509830169) (lf 6509830169)) (lf 130306155323589) (lf 1693419988130136120) (lf 11677319212))) (node (node (node (lf 1155205) (lf 13690912844) (lf 1155205) (lf 1155205)) (node (lf 131404458745999) (lf 999903580947726358) (lf 131404458745999) (lf 131404458745999)) (lf 66526963769429) (lf 3260741)) (node (node (lf 1187857) (lf 16912449656) (lf 1187857) (lf 1187857)) (node (lf 104466222637226) (lf 7305793446681575456800) (lf 104466222637226) (lf 104466222637226)) (lf 1876069) (lf 3408249)) (node (node (lf 14563877013) (lf 127552744914956) (lf 14563877013) (lf 14563877013)) (node (lf 927851487757353094) (lf 990910677894496316) (lf 927851487757353094) (lf 927851487757353094)) (lf 7584211023) (lf 16107044871)) (node (node (lf 125906229436579) (lf 999883789603913748) (lf 125906229436579) (lf 125906229436579)) (lf 12322920481182758551622) (lf 139104060407996) (lf 123151745466412))) (node (node (node (lf 1187975) (lf 131948912230484) (lf 1187975) (lf 1187975)) (node (lf 16174686353) (lf 7969714100451206758426) (lf 16174686353) (lf 16174686353)) (lf 12765696388194831515674) (lf 3539285)) (node (node (lf 11879456909) (lf 990873291277369356) (lf 11879456909) (lf 11879456909)) (node (lf 12685107381) (lf 127554087092256) (lf 12685107381) (lf 12685107381)) (lf 66528037642343) (lf 95666571690012)) (node (node (lf 119859250946194) (lf 5903651735997144842254) (lf 119859250946194) (lf 119859250946194)) (node (lf 14027399367) (lf 108864805060676) (lf 14027399367) (lf 14027399367)) (lf 132507192074449) (lf 12080021532)) (node (node (lf 3288670245) (lf 6936804515414115024916) (lf 3288670245) (lf 3288670245)) (lf 8781650092566125265038) (lf 3162383) (lf 112161863598126))) (node (node (node (lf 1006739467) (lf 983124) (lf 1006739467) (lf 1006739467)) (node (lf 103915996881045) (lf 103364428267546) (lf 103915996881045) (lf 103915996881045)) (lf 1135030266232520908) (lf 3408225)) (node (node (lf 46732801187861) (lf 84671790792716) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819243169) (lf 990895283255083046) (lf 12819243169) (lf 12819243169)) (lf 892971) (lf 12080685108)) (node (node (lf 10478020867438799912972) (lf 990883187016384526) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 13893198019) (lf 118761215164496) (lf 13893198019) (lf 13893198019)) (lf 811059) (lf 119854821228572)) (node (node (lf 3959791659) (lf 14765162516) (lf 3959791659) (lf 3959791659)) (lf 132505178595473) (lf 3211553) (lf 8855419039062914973748)))) (node (node (node (node (lf 1597575) (lf 123157785346106) (lf 1597575) (lf 1597575)) (node (lf 34637904994319) (lf 8560009908611962896406) (lf 34637904994319) (lf 34637904994319)) (lf 12544308436063486509076) (lf 3309881)) (node (node (lf 918813498284261508) (lf 131956428636256) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1515689) (lf 990893083829141536) (lf 1515689) (lf 1515689)) (lf 123709890961617) (lf 3285391)) (node (node (lf 2214797333) (lf 999902480764993548) (lf 2214797333) (lf 2214797333)) (node (lf 97926090784102505085681668) (lf 104465953177656) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 8389501005) (lf 123154362794070)) (node (node (lf 15100813457) (lf 999917874062229518) (lf 15100813457) (lf 15100813457)) (lf 130306155323533) (lf 1007675) (lf 1080962874132037676))) (node (node (node (lf 122887) (lf 1026932872072429644) (lf 122887) (lf 122887)) (node (lf 8781505959783715618958) (lf 107762206408726) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 103972048106303450790821912) (lf 3260743)) (node (node (lf 5435957263) (lf 122060287008856) (lf 5435957263) (lf 5435957263)) (node (lf 104466155389082) (lf 7674737335355692335136) (lf 104466155389082) (lf 104466155389082)) (lf 130307766132933) (lf 3506553)) (node (node (lf 7969822190145161576596) (lf 999880490666328078) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1646665) (lf 14899707964) (lf 1646665) (lf 1646665)) (lf 7449731119) (lf 16912539772)) (node (node (lf 1026919682161262724) (lf 7969714097152671875092) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 122609573945543) (lf 3514795) (lf 14630469676))) (node (node (node (lf 1187973) (lf 1135026961187029076) (lf 1187973) (lf 1187973)) (node (lf 3959840787) (lf 6936714446720102334490) (lf 3959840787) (lf 3959840787)) (lf 121510733373595) (lf 3490135)) (node (node (lf 14027202705) (lf 5682272791614206427148) (lf 14027202705) (lf 14027202705)) (node (lf 138551150198964) (lf 7010609514903689986084) (lf 138551150198964) (lf 138551150198964)) (lf 66528037642313) (lf 229383)) (node (node (lf 18143888236557) (lf 7969687072256372719630) (lf 18143888236557) (lf 18143888236557)) (node (lf 14564270277) (lf 14765555780) (lf 14564270277) (lf 14564270277)) (lf 132507057660081) (lf 12482723868)) (node (node (lf 7046832169) (lf 7010609506107596963860) (lf 7046832169) (lf 7046832169)) (lf 62127843434573) (lf 3326229) (lf 131953073193006))) (node (node (node (lf 9597722763) (lf 1080989262411497558) (lf 9597722763) (lf 9597722763)) (node (lf 103366241058964) (lf 999907979262738458) (lf 103366241058964) (lf 103366241058964)) (lf 123160269373646) (lf 3514795)) (node (node (lf 83418980840616371656237060) (lf 7969714092754625363980) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12416589985) (lf 127554489745446) (lf 12416589985) (lf 12416589985)) (lf 614443) (lf 12483338298)) (node (node (lf 2214780943) (lf 990888684574605326) (lf 2214780943) (lf 2214780943)) (node (lf 8043708269824413548682) (lf 122060556402776) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8121131109) (lf 125351171489820)) (node (node (lf 12550758563) (lf 6936669408524805292054) (lf 12550758563) (lf 12550758563)) (lf 132505178579089) (lf 3162407) (lf 123157382692916))))) (node (node (node (node (node (lf 548869) (lf 12080578612) (lf 548869) (lf 548869)) (node (lf 26941055082509) (lf 84672461881366) (lf 26941055082509) (lf 26941055082509)) (lf 8855378520966094717072) (lf 3522861)) (node (node (lf 11476787339) (lf 983126) (lf 11476787339) (lf 11476787339)) (node (lf 12819161239) (lf 118757591285786) (lf 12819161239) (lf 12819161239)) (lf 1843297) (lf 3506533)) (node (node (lf 98966046916740) (lf 7231862344203410636812) (lf 98966046916740) (lf 98966046916740)) (node (lf 104465954111648) (lf 104465416306736) (lf 104465954111648) (lf 104465954111648)) (lf 1958091) (lf 13691297868)) (node (node (lf 4228079631) (lf 7674701296663068655630) (lf 4228079631) (lf 4228079631)) (node (lf 12249124497688531386380) (lf 15571075176) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 8389566517) (lf 8053899292))) (node (node (node (lf 1597587) (lf 131953878499386) (lf 1597587) (lf 1597587)) (node (lf 105015240155303) (lf 96767089967126) (lf 105015240155303) (lf 105015240155303)) (lf 1540278906820018198) (lf 3506491)) (node (node (lf 81605370723237347941498886) (lf 138553766936676) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 94905178124558541550665754) (lf 103364830920736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8302034753247350751392) (lf 3539313)) (node (node (lf 5973155865) (lf 990906276626694156) (lf 5973155865) (lf 5973155865)) (node (lf 1026932878448541828) (lf 104466221613116) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16175177933) (lf 14630838362)) (node (node (lf 11476967587) (lf 127552879132686) (lf 11476967587) (lf 11476967587)) (lf 8117504253868195217548) (lf 1711436586065690684) (lf 112158239719468))) (node (node (node (lf 1237127) (lf 13691191372) (lf 1237127) (lf 1237127)) (node (lf 11215841098488869093392) (lf 118757322850326) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14564262040) (lf 3440975)) (node (node (lf 5436088337) (lf 78074720927756) (lf 5436088337) (lf 5436088337)) (node (lf 33539064438813) (lf 999913477223612448) (lf 33539064438813) (lf 33539064438813)) (lf 57731273252903) (lf 3416479)) (node (node (lf 6107144219) (lf 7010438366023221690382) (lf 6107144219) (lf 6107144219)) (node (lf 5436416069) (lf 999917877283455038) (lf 5436416069) (lf 5436416069)) (lf 62129856913489) (lf 8053424156)) (node (node (lf 11745435815) (lf 7010501419716539875348) (lf 11745435815) (lf 11745435815)) (lf 131406606491847) (lf 3260681) (lf 1135039055815114796))) (node (node (node (lf 1384593) (lf 125352379449428) (lf 1384593) (lf 1384593)) (node (lf 33538930286613) (lf 999900282681229338) (lf 33538930286613) (lf 33538930286613)) (lf 123709890977997) (lf 3391835)) (node (node (lf 10134659219) (lf 6125012663782550487052) (lf 10134659219) (lf 10134659219)) (node (lf 1564847) (lf 990899681167441956) (lf 1564847) (lf 1564847)) (lf 131957033566408) (lf 1089580)) (node (node (lf 18143888187405) (lf 7010483402019495477262) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663051) (lf 8560262136579375169606) (lf 1663051) (lf 1663051)) (lf 1085498367919390896) (lf 5772050460)) (node (node (lf 11879653541) (lf 990896381558767636) (lf 11879653541) (lf 11879653541)) (lf 101553901350691461298454544) (lf 3375389) (lf 8855355988668131672116)))) (node (node (node (node (lf 548883) (lf 113262180548666) (lf 548883) (lf 548883)) (node (lf 90673421238059478307651620) (lf 7010483406417541988374) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5839167571) (lf 3309873)) (node (node (lf 1155085) (lf 125358956118106) (lf 1155085) (lf 1155085)) (node (lf 104465954029718) (lf 14899429402) (lf 104465954029718) (lf 104465954029718)) (lf 1585320401054597152) (lf 3424615)) (node (node (lf 10268893331) (lf 990888684440387596) (lf 10268893331) (lf 10268893331)) (node (lf 13356277955) (lf 114361021104176) (lf 13356277955) (lf 13356277955)) (lf 7584194661) (lf 1135020364855738446)) (node (node (lf 2214830105) (lf 104463134605326) (lf 2214830105) (lf 2214830105)) (lf 121510062301387) (lf 66527500640313) (lf 16107044892))) (node (node (node (lf 172037) (lf 112158239785036) (lf 172037) (lf 172037)) (node (lf 96218744414351) (lf 7674701301061115166742) (lf 96218744414351) (lf 96218744414351)) (lf 66526963769431) (lf 3178821)) (node (node (lf 7600842263877932630150) (lf 1135039055815180400) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105016045559963) (lf 999903581618815008) (lf 105016045559963) (lf 105016045559963)) (lf 1013430876934635680) (lf 3506547)) (node (node (lf 14563877015) (lf 122060555780108) (lf 14563877015) (lf 14563877015)) (node (lf 98530627489893313900199942) (lf 990906279847919676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1135039063399366860) (lf 15301927012)) (node (node (lf 29140078370853) (lf 6789095454835348815892) (lf 29140078370853) (lf 29140078370853)) (lf 8707854109071898083468) (lf 16980476092) (lf 131948912214060))) (node (node (node (lf 598041) (lf 13825261646) (lf 598041) (lf 598041)) (node (lf 11879702673) (lf 127553416003606) (lf 11879702673) (lf 11879702673)) (lf 1558312547387064394) (lf 3424597)) (node (node (lf 11879456911) (lf 6789068428839538032652) (lf 11879456911) (lf 11879456911)) (node (lf 68723570810925) (lf 122060555943968) (lf 68723570810925) (lf 68723570810925)) (lf 62129454243941) (lf 3539325)) (node (node (lf 120409073868939) (lf 999881590177972238) (lf 120409073868939) (lf 120409073868939)) (node (lf 7047094345) (lf 14899724350) (lf 7047094345) (lf 7047094345)) (lf 13577312605488510992464) (lf 837768490630152220)) (node (node (lf 3288670247) (lf 7969786154746709934100) (lf 3288670247) (lf 3288670247)) (lf 8191291231262545068174) (lf 3244301) (lf 98967723868206))) (node (node (node (lf 1646761) (lf 1135039055815114836) (lf 1646761) (lf 1646761)) (node (lf 93091568025198314593222676) (lf 7969840201240773361690) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1135030266232520908) (lf 3539291)) (node (node (lf 29139004497941) (lf 990876589812301836) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819341473) (lf 990888686185218086) (lf 12819341473) (lf 12819341473)) (lf 131957033337000) (lf 11678048302)) (node (node (lf 10478020867438799962132) (lf 8560009904213916385294) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 6107521035) (lf 14899789894) (lf 6107521035) (lf 6107521035)) (lf 958547) (lf 123151745466396)) (node (node (lf 15637815465) (lf 114359142055956) (lf 15637815465) (lf 15637815465)) (lf 123709085573321) (lf 3490077) (lf 1080962874132299828)))) (node (node (node (node (lf 1138823) (lf 12482953274) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 7969714098252183502870) (lf 1433647) (lf 1433647)) (lf 12544308436063486623812) (lf 3178809)) (node (node (lf 81000833945388945089052676) (lf 138553095848026) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11511308765289616048152) (lf 7674638256163890004000) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 123710025179345) (lf 3441003)) (node (node (lf 2214797335) (lf 101164465455116) (lf 2214797335) (lf 2214797335)) (node (lf 46734412128323) (lf 127555160834096) (lf 46734412128323) (lf 46734412128323)) (lf 8389501029) (lf 1089620)) (node (node (lf 6509830161) (lf 108861181181966) (lf 6509830161) (lf 6509830161)) (lf 114912724033677) (lf 13872496542763149099064) (lf 918833285130780716))) (node (node (node (lf 1220741) (lf 981896877006602316) (lf 1220741) (lf 1220741)) (node (lf 7010555477762724118670) (lf 8560145016600784257046) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 53332287332377) (lf 3342661)) (node (node (lf 1140973581) (lf 972862188551864346) (lf 1140973581) (lf 1140973581)) (node (lf 104466222637210) (lf 7674728328156437577760) (lf 104466222637210) (lf 104466222637210)) (lf 107598678076773038304280644) (lf 3424633)) (node (node (lf 12416458905) (lf 5682263785514463297550) (lf 12416458905) (lf 12416458905)) (node (lf 109964519030918) (lf 999917877149237308) (lf 109964519030918) (lf 109964519030918)) (lf 7584210991) (lf 1089656)) (node (node (lf 810740302977712260) (lf 8559982885914686996500) (lf 810740302977712260) (lf 810740302977712260)) (lf 12322920480632667160590) (lf 3195139) (lf 131948912230444))) (node (node (node (lf 1253511) (lf 138546787303508) (lf 1253511) (lf 1253511)) (node (lf 1080961229026295952) (lf 990879889286758426) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 12765696388194831515674) (lf 3408215)) (node (node (lf 14026940557) (lf 999880490532110348) (lf 14026940557) (lf 14026940557)) (node (lf 16980091067) (lf 7969786163542802956324) (lf 16980091067) (lf 16980091067)) (lf 66527500754985) (lf 98965106622492)) (node (node (lf 119859250946186) (lf 6051225688587089690638) (lf 119859250946186) (lf 119859250946186)) (node (lf 14564270279) (lf 999917877686108228) (lf 14564270279) (lf 14564270279)) (lf 132507191877809) (lf 1026922976333217820)) (node (node (lf 3825541157) (lf 7010591491709087449108) (lf 3825541157) (lf 3825541157)) (lf 8781650092016033906830) (lf 3195157) (lf 11677630510))) (node (node (node (lf 1812045835) (lf 16912449620) (lf 1812045835) (lf 1812045835)) (node (lf 103366442524836) (lf 7969849208440028119066) (lf 103366442524836) (lf 103366442524836)) (lf 138553297944780) (lf 3440993)) (node (node (lf 83417800140907063963435012) (lf 6493974566855176880140) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685090993) (lf 103365233573926) (lf 12685090993) (lf 12685090993)) (lf 909387) (lf 12080021511)) (node (node (lf 2214813719) (lf 91268994875406) (lf 2214813719) (lf 2214813719)) (node (lf 14698537163) (lf 122060556337232) (lf 14698537163) (lf 14698537163)) (lf 679987) (lf 14630469660)) (node (node (lf 3959808043) (lf 14899380244) (lf 3959808043) (lf 3959808043)) (lf 132505178579145) (lf 3244321) (lf 981883682867068980)))) (node (node (node (node (lf 1204363) (lf 1026922977675739194) (lf 1204363) (lf 1204363)) (node (lf 34637770711055) (lf 87970996813846) (lf 34637770711055) (lf 34637770711055)) (lf 48934106587207) (lf 3359035)) (node (node (lf 112159649513604) (lf 15033368672) (lf 112159649513604) (lf 112159649513604)) (node (lf 1515673) (lf 101165807632416) (lf 1515673) (lf 1515673)) (lf 123709890961569) (lf 3408241)) (node (node (lf 3825410069) (lf 103363488743436) (lf 3825410069) (lf 3825410069)) (node (lf 97926681115941660810297348) (lf 14765457464) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8389500973) (lf 131950455947350)) (node (node (lf 123156108083344) (lf 118756785979406) (lf 123156108083344) (lf 123156108083344)) (lf 130306960629957) (lf 2072701) (lf 12080021548))) (node (node (node (lf 188423) (lf 1026932873280389196) (lf 188423) (lf 188423)) (node (lf 8781505959233624260750) (lf 999907978994302998) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 103972048137830297449857048) (lf 3342663)) (node (node (lf 2214731789) (lf 5682236762817187397644) (lf 2214731789) (lf 2214731789)) (node (lf 1548349) (lf 999907979665391648) (lf 1548349) (lf 1548349)) (lf 128108474179749) (lf 3187075)) (node (node (lf 1269787) (lf 81373390077966) (lf 1269787) (lf 1269787)) (node (lf 4899528773) (lf 127555966140476) (lf 4899528773) (lf 4899528773)) (lf 16175194319) (lf 102258474057756)) (node (node (lf 1026919682362613892) (lf 990879888884105236) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 114912858267791) (lf 3383707) (lf 1135030259721961516))) (node (node (node (lf 1253509) (lf 14630469716) (lf 1253509) (lf 1253509)) (node (lf 1482805) (lf 8560027925209495666714) (lf 1482805) (lf 1482805)) (lf 122610245001371) (lf 3178841)) (node (node (lf 7674638256168252850316) (lf 5903633720499123699724) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1564735) (lf 7969840206738331500580) (lf 1564735) (lf 1564735)) (lf 66528037642281) (lf 1105948)) (node (node (lf 33537319477275) (lf 990876589946519566) (lf 33537319477275) (lf 33537319477275)) (node (lf 15638012101) (lf 14899773508) (lf 15638012101) (lf 15638012101)) (lf 132506789224625) (lf 1080976068271767580)) (node (node (lf 7046897705) (lf 7969840197942238478356) (lf 7046897705) (lf 7046897705)) (lf 62128917192783) (lf 3162391) (lf 11677925422))) (node (node (node (lf 10403029131) (lf 131949449314390) (lf 10403029131) (lf 10403029131)) (node (lf 12819308711) (lf 7969930273233320935450) (lf 12819308711) (lf 12819308711)) (lf 15034212570) (lf 3375461)) (node (node (lf 99516071190675) (lf 990879888347234316) (lf 99516071190675) (lf 99516071190675)) (node (lf 855787295642878112) (lf 101166881374256) (lf 855787295642878112) (lf 855787295642878112)) (lf 109412288176133264657432618) (lf 12483354682)) (node (node (lf 4228128791) (lf 96766553096206) (lf 4228128791) (lf 4228128791)) (node (lf 1679437) (lf 14765719640) (lf 1679437) (lf 1679437)) (lf 8121131093) (lf 1080989262411497500)) (node (node (lf 12550758539) (lf 7010456384819777716246) (lf 12550758539) (lf 12550758539)) (lf 132506252353737) (lf 3309863) (lf 8855464075059188760628))))) (node (node (node (node (node (lf 90119) (lf 138550545711156) (lf 90119) (lf 90119)) (node (lf 33538393350157) (lf 6125039690877872898070) (lf 33538393350157) (lf 33538393350157)) (lf 8855446076609906966672) (lf 3457327)) (node (node (lf 13624270987) (lf 16912449622) (lf 13624270987) (lf 13624270987)) (node (lf 1564839) (lf 122060555894810) (lf 1564839) (lf 1564839)) (lf 53332287299617) (lf 3539301)) (node (node (lf 98966248267908) (lf 7969732107153134878732) (lf 98966248267908) (lf 98966248267908)) (node (lf 103366442483872) (lf 107763951239216) (lf 103366442483872) (lf 103366442483872)) (lf 1958059) (lf 13690830855)) (node (node (lf 4228046863) (lf 990896381156114446) (lf 4228046863) (lf 4228046863)) (lf 12249124496039062568972) (lf 7852564565) (lf 835612))) (node (node (node (lf 1597603) (lf 12483231802) (lf 1597603) (lf 1597603)) (node (lf 97318524477583) (lf 101165136543766) (lf 97318524477583) (lf 97318524477583)) (lf 1777753) (lf 3522875)) (node (node (lf 113811198713999) (lf 16107044966) (lf 113811198713999) (lf 113811198713999)) (node (lf 94905178124558541550600218) (lf 7674701306558673305632) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1013431976714764448) (lf 3359091)) (node (node (lf 10268893333) (lf 114358605185036) (lf 10268893333) (lf 10268893333)) (node (lf 1026932878649892996) (lf 990899682778054716) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16980484325) (lf 15033171973)) (node (node (lf 11476983971) (lf 999881590580625428) (lf 11476983971) (lf 11476983971)) (lf 8707800064226900869260) (lf 14020088513050675347516) (lf 13690830892))) (node (node (node (lf 1368199) (lf 138552156323916) (lf 1368199) (lf 1368199)) (node (lf 11216124826914795094032) (lf 122060555862038) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 123159866572952) (lf 3490127)) (node (node (lf 5436219409) (lf 5682263784414951669772) (lf 5436219409) (lf 5436219409)) (node (lf 68723570860077) (lf 114359947362336) (lf 68723570860077) (lf 68723570860077)) (lf 13208364209916567371846) (lf 3441021)) (node (node (lf 50031738724379) (lf 7305586271203111387150) (lf 50031738724379) (lf 50031738724379)) (node (lf 5973286981) (lf 118760007204926) (lf 5973286981) (lf 5973286981)) (lf 62129856716849) (lf 138546786959388)) (node (node (lf 11745419427) (lf 7969732111551181389844) (lf 11745419427) (lf 11745419427)) (lf 122609439662223) (lf 3293449) (lf 16107044908))) (node (node (node (lf 1646737) (lf 15301640276) (lf 1646737) (lf 1646737)) (node (lf 31339638464533) (lf 101165404979226) (lf 31339638464533) (lf 31339638464533)) (lf 139103322218715) (lf 3440987)) (node (node (lf 10403094675) (lf 6789095450437302304780) (lf 10403094675) (lf 10403094675)) (node (lf 12819325103) (lf 14765293604) (lf 12819325103) (lf 12819325103)) (lf 131957033566376) (lf 1105964)) (node (node (lf 33537319477269) (lf 7674566188674247294990) (lf 33537319477269) (lf 33537319477269)) (node (lf 5302231115) (lf 118760544075846) (lf 5302231115) (lf 5302231115)) (lf 1085498367650955440) (lf 123151745450012)) (node (node (lf 12416524453) (lf 104463537258516) (lf 12416524453) (lf 12416524453)) (lf 114912858317001) (lf 3391773) (lf 112162266251316)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102262635135034) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651596) (lf 7231844335302459260950) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 6107603027) (lf 3375413)) (node (node (lf 24740957921293) (lf 14630568026) (lf 24740957921293) (lf 24740957921293)) (node (lf 1515577) (lf 127553684439066) (lf 1515577) (lf 1515577)) (lf 123710025212121) (lf 3457383)) (node (node (lf 83573018345606) (lf 96766418878476) (lf 83573018345606) (lf 83573018345606)) (node (lf 13624713411) (lf 118759067680816) (lf 13624713411) (lf 13624713411)) (lf 8389533805) (lf 13825531982)) (node (node (lf 2214830097) (lf 7305793436785970806798) (lf 2214830097) (lf 2214830097)) (lf 114912724082829) (lf 1693419988130267224) (lf 983068))) (node (node (node (lf 303109) (lf 13690896460) (lf 303109) (lf 303109)) (node (lf 105015105904783) (lf 7969849206241004863510) (lf 105015105904783) (lf 105015105904783)) (lf 66526426882121) (lf 3195205)) (node (node (lf 927837190414786694) (lf 16107110512) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 103916399583387) (lf 8560145022098342395936) (lf 103916399583387) (lf 103916399583387)) (lf 827491) (lf 3252619)) (node (node (lf 10805780629) (lf 14765096972) (lf 10805780629) (lf 10805780629)) (node (lf 98531217821732469624815622) (lf 999913479102660668) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1957999) (lf 1106022)) (node (node (lf 55528894341157) (lf 6936669407425293664276) (lf 55528894341157) (lf 55528894341157)) (lf 1695823) (lf 16980345020) (lf 8053751852))) (node (node (node (lf 598057) (lf 131955220676686) (lf 598057) (lf 598057)) (node (lf 16174686383) (lf 6936696432321592819738) (lf 16174686383) (lf 16174686383)) (lf 1558312547387064346) (lf 3473749)) (node (node (lf 14026940559) (lf 6936642381429482881036) (lf 14026940559) (lf 14026940559)) (node (lf 68723570810909) (lf 14765260832) (lf 68723570810909) (lf 68723570810909)) (lf 66527500755045) (lf 3383707)) (node (node (lf 102264984453258) (lf 8559964868217642598414) (lf 102264984453258) (lf 102264984453258)) (node (lf 7047159881) (lf 7674737355146901635140) (lf 7047159881) (lf 7047159881)) (lf 13577312605488510992432) (lf 1008905279020367900)) (node (node (lf 3825541159) (lf 990888684977258516) (lf 3825541159) (lf 3825541159)) (lf 8781587041621250719886) (lf 3260685) (lf 102266258800686))) (node (node (node (lf 7379454317793767374980) (lf 16107044948) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103916265447573) (lf 990895282449776666) (lf 103916265447573) (lf 103916265447573)) (lf 123160135155916) (lf 3318163)) (node (node (lf 46731190542357) (lf 999883789067042828) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819308721) (lf 96768163708966) (lf 12819308721) (lf 12819308721)) (lf 1080992018976014504) (lf 1135006071204577332)) (node (node (lf 10478020867438799962124) (lf 87970459942926) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 13893214411) (lf 999917878491414608) (lf 13893214411) (lf 13893214411)) (lf 958515) (lf 8053768220)) (node (node (lf 15637881001) (lf 118757188632596) (lf 15637881001) (lf 15637881001)) (lf 132506252353743) (lf 3522845) (lf 12080283700)))) (node (node (node (node (lf 1204359) (lf 981886981401952314) (lf 1204359) (lf 1204359)) (node (lf 34637904994343) (lf 990879889018322966) (lf 34637904994343) (lf 34637904994343)) (lf 12544308436063486623764) (lf 3227961)) (node (node (lf 81000834017453136398098436) (lf 125359358771296) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1405189058262794264) (lf 990888685782564896) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 123710025179297) (lf 3457387)) (node (node (lf 3825410071) (lf 7969840193544191967244) (lf 3825410071) (lf 3825410071)) (node (lf 46734412161093) (lf 7010609525898806263864) (lf 46734412161093) (lf 46734412161093)) (lf 7315693645) (lf 688135)) (node (node (lf 10625756950164750401552) (lf 999913476015652878) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 130306960662733) (lf 1024123) (lf 927840484519739436))) (node (node (node (lf 1351813) (lf 119860458373196) (lf 1351813) (lf 1351813)) (node (lf 8781505959783715651750) (lf 104463671476246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 66526426865737) (lf 3162439)) (node (node (lf 2214731791) (lf 11811971120) (lf 2214731791) (lf 2214731791)) (node (lf 855787295844155546) (lf 7969876233336327274528) (lf 855787295844155546) (lf 855787295844155546)) (lf 107598678076773038304280612) (lf 3449251)) (node (node (lf 14563942553) (lf 7969660050658608447502) (lf 14563942553) (lf 14563942553)) (node (lf 113263121064070) (lf 118759872987196) (lf 113263121064070) (lf 113263121064070)) (lf 7449927759) (lf 1106040)) (node (node (lf 1026913085091496068) (lf 84672327663636) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 122609573945547) (lf 3416479) (lf 704556))) (node (node (node (lf 1384583) (lf 704596) (lf 1384583) (lf 1384583)) (node (lf 3959857203) (lf 999887088541499418) (lf 3959857203) (lf 3959857203)) (lf 122610379350219) (lf 3424599)) (node (node (lf 11879587985) (lf 8559955859918876213260) (lf 11879587985) (lf 11879587985)) (node (lf 139100906021045) (lf 96768029491236) (lf 139100906021045) (lf 139100906021045)) (lf 66528037642341) (lf 229381)) (node (node (lf 981886983751221386) (lf 6936669404126758780942) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15638012103) (lf 118760409858116) (lf 15638012103) (lf 15638012103)) (lf 132507057856721) (lf 1080966172666970140)) (node (node (lf 7046766629) (lf 990893083023835156) (lf 7046766629) (lf 7046766629)) (lf 1712209) (lf 3277077) (lf 119858445107246))) (node (node (node (lf 2885787659) (lf 14630469718) (lf 2885787659) (lf 2885787659)) (node (lf 103366442524820) (lf 999903581216161818) (lf 103366442524820) (lf 103366442524820)) (lf 138553499295948) (lf 3473761)) (node (node (lf 83418980732527781374738436) (lf 6936696424625011425292) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685090977) (lf 990896382766727206) (lf 12685090977) (lf 12685090977)) (lf 811083) (lf 12080701492)) (node (node (lf 2214813711) (lf 7010555459613533536270) (lf 2214813711) (lf 2214813711)) (node (lf 13893197963) (lf 14765654096) (lf 13893197963) (lf 13893197963)) (lf 13651140117477859147826) (lf 1135030259721961500)) (node (node (lf 11745452195) (lf 127553281785876) (lf 11745452195) (lf 11745452195)) (lf 132506252353741) (lf 3277089) (lf 119858847760436)))) (node (node (node (node (lf 1335435) (lf 125356808634426) (lf 1335435) (lf 1335435)) (node (lf 91277957943850287122169870) (lf 7305658333195195957270) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 48934106488855) (lf 3391803)) (node (node (lf 112159850864772) (lf 138553498501216) (lf 112159850864772) (lf 112159850864772)) (node (lf 12416622761) (lf 7010609512704666730528) (lf 12416622761) (lf 12416622761)) (lf 123709890896033) (lf 3441009)) (node (node (lf 5972893717) (lf 990896381021896716) (lf 5972893717) (lf 5972893717)) (node (lf 918844288368394372) (lf 14899675192) (lf 918844288368394372) (lf 918844288368394372)) (lf 7315497005) (lf 1089622)) (node (node (lf 1335331) (lf 122060555796494) (lf 1335331) (lf 1335331)) (lf 121509793800333) (lf 1711436586065756268) (lf 1080966172666970156))) (node (node (node (lf 319495) (lf 125358016593996) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 999913476552523798) (lf 1450033) (lf 1450033)) (lf 15034163400) (lf 3375437)) (node (node (lf 3288473613) (lf 7969633027961332547596) (lf 3288473613) (lf 3288473613)) (node (lf 33539064504365) (lf 108862389141536) (lf 33539064504365) (lf 33539064504365)) (lf 129757943210180) (lf 3219847)) (node (node (lf 1946378259) (lf 5682272792713718054926) (lf 1946378259) (lf 1946378259)) (node (lf 5436416071) (lf 999907981678657598) (lf 5436416071) (lf 5436416071)) (lf 16175194287) (lf 5637505052)) (node (node (lf 1368103) (lf 999887088138846228) (lf 1368103) (lf 1368103)) (lf 131406606508239) (lf 3178761) (lf 15033172012))) (node (node (node (lf 1384581) (lf 1080987063388209236) (lf 1384581) (lf 1384581)) (node (lf 31339638579237) (lf 7969786158045244817434) (lf 31339638579237) (lf 31339638579237)) (lf 122060556427466) (lf 3227993)) (node (node (lf 1204243) (lf 999881590043754508) (lf 1204243) (lf 1204243)) (node (lf 4228341807) (lf 999902482375606308) (lf 4228341807) (lf 4228341807)) (lf 108807751456828358694338600) (lf 95666571690028)) (node (node (lf 15944730714125) (lf 999883789201260558) (lf 15944730714125) (lf 15944730714125)) (node (lf 14564335817) (lf 7969930297422576746566) (lf 14564335817) (lf 14564335817)) (lf 1085498367919587536) (lf 112158239719452)) (node (node (lf 11342766245) (lf 990895282047123476) (lf 11342766245) (lf 11342766245)) (lf 62128917192781) (lf 3211543) (lf 138550143057966))) (node (node (node (lf 11476770955) (lf 1135039055815114838) (lf 11476770955) (lf 11476770955)) (node (lf 12819308695) (lf 999913476820959258) (lf 12819308695) (lf 12819308695)) (lf 123160269373646) (lf 3391845)) (node (node (lf 810731505810817156) (lf 999887087601975308) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 104466222612656) (lf 7969840213335401267248) (lf 104466222612656) (lf 104466222612656)) (lf 1958125) (lf 112159246434380)) (node (node (lf 4228128783) (lf 101164599672846) (lf 4228128783) (lf 4228128783)) (node (lf 44535388872717) (lf 14899937368) (lf 44535388872717) (lf 44535388872717)) (lf 8121131061) (lf 125352379449372)) (node (node (lf 837765199679471754) (lf 7969687076654419230742) (lf 837765199679471754) (lf 837765199679471754)) (lf 132506252353681) (lf 3375405) (lf 125356405981236))))) (node (node (node (node (node (lf 548871) (lf 918836586618650682) (lf 548871) (lf 548871)) (node (lf 33538124849165) (lf 6493974572352735019030) (lf 33538124849165) (lf 33538124849165)) (lf 8855446076609906933904) (lf 3211569)) (node (node (lf 11476885643) (lf 123159932829786) (lf 11476885643) (lf 11476885643)) (node (lf 1564823) (lf 1044956070164627482) (lf 1564823) (lf 1564823)) (lf 193520556769360) (lf 3359079)) (node (node (lf 1237015) (lf 7674638245168773726220) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 108863462883376) (lf 1597507) (lf 1597507)) (lf 1663147) (lf 113258758062158)) (node (node (lf 1288063580436119566) (lf 999903580410855438) (lf 1288063580436119566) (lf 1288063580436119566)) (lf 12249124497688531337228) (lf 7852564533) (lf 131949449314332))) (node (node (node (lf 7158066364012550996100) (lf 138550948364346) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015240155279) (lf 7010609507207108591638) (lf 105015240155279) (lf 105015240155279)) (lf 53332287348821) (lf 3350935)) (node (node (lf 783705509597364358) (lf 983142) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 94905178115550791936065562) (lf 7969849211738563002400) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1013431976714698912) (lf 3424627)) (node (node (lf 10805780631) (lf 999917873928011788) (lf 10805780631) (lf 10805780631)) (node (lf 1630279) (lf 107764756545596) (lf 1630279) (lf 1630279)) (lf 15906676941) (lf 15033171975)) (node (node (lf 1351717) (lf 82473304375316) (lf 1351717) (lf 1351717)) (lf 8707854109071898132620) (lf 139104127525053) (lf 1135020364117164076))) (node (node (node (lf 1630343) (lf 13825114190) (lf 1630343) (lf 1630343)) (node (lf 11216124826914660876304) (lf 14765178902) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 123159866572952) (lf 3244369)) (node (node (lf 9731956877) (lf 5903624713299868942348) (lf 9731956877) (lf 9731956877)) (node (lf 68723570860061) (lf 999917875270189088) (lf 68723570860061) (lf 68723570860061)) (lf 13208364209916567371814) (lf 3473789)) (node (node (lf 6107389979) (lf 7674521152677973508110) (lf 6107389979) (lf 6107389979)) (node (lf 7047028805) (lf 122060556189758) (lf 7047028805) (lf 7047028805)) (lf 62129722695761) (lf 360476)) (node (node (lf 783718705347707014) (lf 990882087907393556) (lf 783718705347707014) (lf 783718705347707014)) (lf 131406606491791) (lf 3326217) (lf 983084))) (node (node (node (lf 1384601) (lf 835668) (lf 1384601) (lf 1384601)) (node (lf 33538661720085) (lf 7010609509406131847194) (lf 33538661720085) (lf 33538661720085)) (lf 139103053766861) (lf 3473755)) (node (node (lf 10403111059) (lf 6936669403027247153164) (lf 10403111059) (lf 10403111059)) (node (lf 12819341497) (lf 14899511332) (lf 12819341497) (lf 12819341497)) (lf 1080992018976014504) (lf 95666572017710)) (node (node (lf 33537319477261) (lf 990879888481452046) (lf 33537319477261) (lf 33537319477261)) (node (lf 6107537483) (lf 122060556255302) (lf 6107537483) (lf 6107537483)) (lf 1085497268139327664) (lf 8053751836)) (node (node (lf 15637749925) (lf 999906879348441108) (lf 15637749925) (lf 15637749925)) (lf 123709085573325) (lf 3440925) (lf 9298086853637220974644)))) (node (node (node (node (lf 1138821) (lf 12482936890) (lf 1138821) (lf 1138821)) (node (lf 90673421238057828838834188) (lf 7305631311597431685142) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 6107619411) (lf 3424565)) (node (node (lf 42334217805837) (lf 131956025983066) (lf 42334217805837) (lf 42334217805837)) (node (lf 66524279119913) (lf 91270202834976) (lf 66524279119913) (lf 66524279119913)) (lf 123710025212113) (lf 3506535)) (node (node (lf 1253401) (lf 6936804511016068513804) (lf 1253401) (lf 1253401)) (node (lf 111063963566275) (lf 14765391920) (lf 111063963566275) (lf 111063963566275)) (lf 7584194637) (lf 9060401236)) (node (node (lf 6509830173) (lf 107761669537806) (lf 6509830173) (lf 6509830173)) (lf 121510062301381) (lf 1693419988130267192) (lf 16912449564))) (node (node (node (lf 565253) (lf 1080976068271849548) (lf 565253) (lf 565253)) (node (lf 105015105872015) (lf 990896381692985366) (lf 105015105872015) (lf 105015105872015)) (lf 66526426882073) (lf 3227973)) (node (node (lf 927837190347636870) (lf 138554572243056) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 105015911211163) (lf 104464342564896) (lf 105015911211163) (lf 105015911211163)) (lf 843875) (lf 3375481)) (node (node (lf 12416393365) (lf 14899314700) (lf 12416393365) (lf 12416393365)) (node (lf 927851487757353094) (lf 114361826410556) (lf 927851487757353094) (lf 927851487757353094)) (lf 7584211047) (lf 16107044869)) (node (node (lf 88253503491431971867082756) (lf 990876590349172756) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 44535523106831) (lf 139104060407996) (lf 688172))) (node (node (node (lf 79791760605869320014184452) (lf 138552290541646) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 16174686377) (lf 7010483408616565243930) (lf 16174686377) (lf 16174686377)) (lf 1558312547386998810) (lf 3490133)) (node (node (lf 10805715085) (lf 7231790286609372577804) (lf 10805715085) (lf 10805715085)) (node (lf 68723570745373) (lf 14899478560) (lf 68723570745373) (lf 68723570745373)) (lf 57731273498665) (lf 138547525812229)) (node (node (lf 119857170497674) (lf 82472901722126) (lf 119857170497674) (lf 119857170497674)) (node (lf 13490512069) (lf 7969885260326791331908) (lf 13490512069) (lf 13490512069)) (lf 13577312605488510795824) (lf 1080962874132037660)) (node (node (lf 7046766631) (lf 96766955749396) (lf 7046766631) (lf 7046766631)) (lf 8781650092566125297806) (lf 3326221) (lf 7600977388355065577518))) (node (node (node (lf 1138699) (lf 138546787582036) (lf 1138699) (lf 1138699)) (node (lf 101716973625493) (lf 999902481704517658) (lf 101716973625493) (lf 101716973625493)) (lf 138553499295962) (lf 3375457)) (node (node (lf 46732801155093) (lf 8559982881516640485388) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819308705) (lf 101166210285606) (lf 12819308705) (lf 12819308705)) (lf 893003) (lf 12080021509)) (node (node (lf 10478020865789331144716) (lf 90169483231246) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14698520779) (lf 8560262142076933308496) (lf 14698520779) (lf 14698520779)) (lf 811091) (lf 704540)) (node (node (lf 3154485291) (lf 122060555845652) (lf 3154485291) (lf 3154485291)) (lf 123709085573265) (lf 3408159) (lf 1080962874132316212)))) (node (node (node (node (lf 1335431) (lf 119859250413626) (lf 1335431) (lf 1335431)) (node (lf 26941189316623) (lf 999887088273063958) (lf 26941189316623) (lf 26941189316623)) (lf 12544308434414017740820) (lf 3277113)) (node (node (lf 79174300680324) (lf 15033221216) (lf 79174300680324) (lf 79174300680324)) (node (lf 1515701) (lf 96767761055776) (lf 1515701) (lf 1515701)) (lf 123710025113761) (lf 3539307)) (node (node (lf 5972893719) (lf 990895281510252556) (lf 5972893719) (lf 5972893719)) (node (lf 55531042086981) (lf 103366441533496) (lf 55531042086981) (lf 55531042086981)) (lf 7315693613) (lf 1106004)) (node (node (lf 15100813465) (lf 114358739402766) (lf 15100813465) (lf 15100813465)) (lf 121510062301325) (lf 1007707) (lf 1008905279020367916))) (node (node (node (lf 1613957) (lf 123158993305676) (lf 1613957) (lf 1613957)) (node (lf 8781505959783715651726) (lf 7305793441184017317910) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 103971162662587912732344344) (lf 3211591)) (node (node (lf 3288473615) (lf 11812167728) (lf 3288473615) (lf 3288473615)) (node (lf 103366643761306) (lf 107762877497376) (lf 103366643761306) (lf 103366643761306)) (lf 107598678076771388835266596) (lf 3473785)) (node (node (lf 14564139161) (lf 990873291411587086) (lf 14564139161) (lf 14564139161)) (node (lf 113263053914246) (lf 14765490236) (lf 113263053914246) (lf 113263053914246)) (lf 7449927727) (lf 16912523388)) (node (node (lf 8412526037914533249156) (lf 6936696429023057936404) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 114912858300559) (lf 3449251) (lf 119854821228588))) (node (node (node (lf 1646727) (lf 119854821228628) (lf 1646727) (lf 1646727)) (node (lf 3557187619) (lf 87971265249306) (lf 3557187619) (lf 3557187619)) (lf 122610379350171) (lf 3473751)) (node (node (lf 14027071633) (lf 81373255860236) (lf 14027071633) (lf 14027071633)) (node (lf 16980091061) (lf 7010591500505180471332) (lf 16980091061) (lf 16980091061)) (lf 66527500738601) (lf 1089564)) (node (node (lf 18143888236565) (lf 7010456380421731205134) (lf 18143888236565) (lf 18143888236565)) (node (lf 14027399365) (lf 122060556238916) (lf 14027399365) (lf 14027399365)) (lf 132507057856689) (lf 102262634922012)) (node (node (lf 3825606697) (lf 101165002326036) (lf 3825606697) (lf 3825606697)) (lf 53331750412365) (lf 3293461) (lf 123156980039726))) (node (node (node (lf 5033271307) (lf 15033172054) (lf 5033271307) (lf 5033271307)) (node (lf 101167217803412) (lf 104463939911706) (lf 101167217803412) (lf 101167217803412)) (lf 123710025195727) (lf 3490145)) (node (node (lf 83418980840614172431630340) (lf 7674566187574735667212) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12685025441) (lf 104464745218086) (lf 12685025441) (lf 12685025441)) (lf 811051) (lf 1135009369739460666)) (node (node (lf 4228128795) (lf 7674638246268285353998) (lf 4228128795) (lf 4228128795)) (node (lf 14698504387) (lf 14899871824) (lf 14698504387) (lf 14698504387)) (lf 8389599349) (lf 15033171996)) (node (node (lf 12550791339) (lf 5903651740395191353366) (lf 12550791339) (lf 12550791339)) (lf 123709085556881) (lf 3195173) (lf 9298167918430513791028)))) (node (node (node (node (lf 1597579) (lf 12483084346) (lf 1597579) (lf 1597579)) (node (lf 97318524510375) (lf 91269531746326) (lf 97318524510375) (lf 97318524510375)) (lf 1540279456911474758) (lf 3440955)) (node (node (lf 1171471) (lf 131956697071716) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 990895282852429856) (lf 1531963) (lf 1531963)) (lf 123709622460577) (lf 3457393)) (node (node (lf 3825475609) (lf 104463000387596) (lf 3825475609) (lf 3825475609)) (node (lf 8412634141899923931268) (lf 990896384243122236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16175177957) (lf 1106006)) (node (node (lf 2885984291) (lf 14765113358) (lf 2885984291) (lf 2885984291)) (lf 130306960629901) (lf 14020088513050675347516) (lf 102262634922028))) (node (node (node (lf 581639) (lf 112158239932492) (lf 581639) (lf 581639)) (node (lf 62125695688749) (lf 114359276273686) (lf 62125695688749) (lf 62125695688749)) (lf 123159866572952) (lf 3440973)) (node (node (lf 5435957261) (lf 990869992742436876) (lf 5435957261) (lf 5435957261)) (node (lf 33539064504349) (lf 7969930276531855818784) (lf 33539064504349) (lf 33539064504349)) (lf 129757943210148) (lf 3375485)) (node (node (lf 1946378251) (lf 5903633721598635327502) (lf 1946378251) (lf 1946378251)) (node (lf 5973286983) (lf 999913479236878398) (lf 5973286983) (lf 5973286983)) (lf 16040714415) (lf 123151745122332)) (node (node (lf 10846892702916925472774) (lf 87970862596116) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 122609573945487) (lf 3211529) (lf 15301640236))) (node (node (node (lf 1646725) (lf 15033172052) (lf 1646725) (lf 1646725)) (node (lf 31339638579221) (lf 96767358402586) (lf 31339638579221) (lf 31339638579221)) (lf 120960977551514) (lf 3277145)) (node (node (lf 1543675923) (lf 82472767504396) (lf 1543675923) (lf 1543675923)) (node (lf 1564859) (lf 103365099356196) (lf 1564859) (lf 1564859)) (lf 132506789388489) (lf 9060401196)) (node (node (lf 33537051025429) (lf 84671925010446) (lf 33537051025429) (lf 33537051025429)) (node (lf 15638077641) (lf 8560226107782356140102) (lf 15638077641) (lf 15638077641)) (lf 1085498367919587504) (lf 13690830876)) (node (node (lf 11879653543) (lf 999902481301864468) (lf 11879653543) (lf 11879653543)) (lf 62127843418129) (lf 3277079) (lf 8855274923874838855732))) (node (node (node (lf 13624254603) (lf 16107044950) (lf 13624254603) (lf 13624254603)) (node (lf 12416508055) (lf 114359544709146) (lf 12416508055) (lf 12416508055)) (lf 15034212558) (lf 3424613)) (node (node (lf 83572884127876) (lf 87970325725196) (lf 83572884127876) (lf 83572884127876)) (node (lf 104466222612640) (lf 103365904662576) (lf 104466222612640) (lf 104466222612640)) (lf 1941707) (lf 1135019265344110668)) (node (node (lf 1812127759) (lf 990895281644470286) (lf 1812127759) (lf 1812127759)) (node (lf 12249124497688531386436) (lf 1818844) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 8389566565) (lf 15301640220)) (node (node (lf 24741897609229) (lf 990876590483390486) (lf 24741897609229) (lf 24741897609229)) (lf 8855446076609906966728) (lf 3440941) (lf 9298239976024551850036))))))
set_option maxRecDepth 524288 in
private def p20019 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e5a1d8c535076119f60b28c28876b0d741da461d85de1872152c599054912ce25684b281e700ac07944c5895e13120d7c02d035d0c660178318863700bc18d409180520242049c0290125042601d810881ef00ac07b40a38072028a0dfc03d037d03e601580f8838300f40e040f5805603d2196c03f06590cae01f832a898f12bc26345e58d86179233cc6c30cf9171e36685c68c731b3434346318d3218c22e6c6990b9918be34c86388c531ab431746038c52180a2f6c6290bd9196633c86588c9f19e432745eb8cf217aa34ac6a10d291a46350869e8cff1ad4359460f8d6a183a325c6b50c9518ce35a867e8c4f189c319463b8c4e18ea336c66d0d21182e336860a8bf719b42fd400d8d7a0032316c6bd0c5917e635d85f88aeb1aac2ba46938d5215d22e3c6a50ae913ee34b84fa8b8b1a4c27d404f8b8e013a2dfc5c5009d16f62df804e8b6716f4027400d8b660032150c59905410aa62cc82a88547166415142a78b320a9a227c597089d112e2cb844a889b165c22644518b2e114225ac4ad096912de25684b6975314745d44c478082311a5fec04117f930ee1f48c3a8d83148c3604c5181a2025a198c04706612ae60ee8ab8976300cc5d840fd806603f22d8c07b012d071e02281c68667011c1994337808e0cda197c047065d0cd60238334836b00d40da409b88ce16c2018c0310135040e019810281ff00cc07f40ab808202aa057c041015d2e860198ba0821b010c08640ad808202b2053c041014d02a602080a8813300c404c409d80620272080c033020104160198104836700d40d941bb806a06ea0dbc035036d06e601a81b8863f00dc18f431d806e0c72191c03706450c8601b8320864b00dc1924b918b2a2e42624c04118910f8e19e83e2810b029c04180850a11313e02780f30ba616fa626c45702a1312e5518b2f090a2cd2624c0cd076e311e04280a8988b07dc17282369887145c0d6820a95ef262c10b8af69883297c0ac890c987f275c0ab8a64861f0d4c1ac830e987b055c0b188ea987714ec1b683ce987327bc0b1892a986f261c59f83af167930d65298a1502fe259a5ffc013002a053a360c53b07d2158a1f8c53b07e2158a30dcbff0d8116ee2dd861a8b3f16542cf46118c221806350860098672b7c4f08265162d30c61b48b86985f14ec1f683d08b4316542d04c2d937e23fc0ae8a56985714ec1f6856291eb30a447a815d149930a60ab816311cd1a0634086a10c21309e1058c258cfe1ad42ff4c238a0a158a5d1cba30ae9305660a804e812b013c60a809498430fa42ae4c1f8a7a09342af4c0b8d421a022e0c6ad0b82013a1f1c3e31816013a60ec67f0d6a1b122edc6bb0bb5306e20e87068ba71af42e94c198f360b043d04c17809e024460ac5c90b7d304e2f9819498230ff403646a78b0e197635a86a70ae9195e356865c8ba31aec2e8441f883e195c26245c98d7a1722607c0d700d93036324841498171704356864698131ca4395806c82a70334036415182a6006c0a8466184a2093c036459d970e1604277859c88a70a9422986258c4a18a43354405880a198232ac6b50ca9191633c8644980f03640364bab8b3205145d54c058c521892346c6a10d19300e33786be980316640a3844e97ff1b0c3384bfd819602a25fdc1f717a92fe619484c497ef14842d54b9d8a3a023c5ce4bf5811e0c5c1c24bf387d20f325f8c35b00d92fbe5f682b68b87170c0274bed8a0e117a5f5c5f30c2b1ab430a46198cda18625f4c40f084116ee2dd85fc97cf14f42b146958d2a13ea1bac37306e92f9623285ac8b4716542d145b58b6a1b025f1c1f70a112f86366866097bf07ec0a582b68cef0194034819a8b7316e433b4441884e108221ec43d00d211021bac53b0a110dc61ba8371004d2f760f081dd097d2f6e0cb829b05fd19a62dc86688cc71b0c3314bd9811205241bb802697af008c0a74bd585be0ae2320c6a10c812f4e23485b097a315345e7c6c10d861a6a5e6c525097d2f2e55789e502c6247a5e4c1f7046d1a2e35a868a8caf1a343508656978f13ec33386a10d292f162828b949787102c20f4bc18a1a2efe2ca859c977b112c1c1863d8cc21b3431e4bbb8cc21b3435f46058d42181214ac295009e185c2e1c6990b850cc61858330977300cc097806c957306840da43b5876a124c2004ab195620cf419d8ab295632ae41a18ab0976f06940fe40fd81ca03f25dac1d705212ece0a6814f055e116c2844bb181ca04bc07e4baf86de14225d6c04706aa01b231acad10a922b1230ec2ed152d025e01880968bef1af42fb45ef8d7618d22d2c61d0d8617ba2b5c5950c36188c2dd85b90d7e19a4226844f0ad613bc2d2418785ba02840c34bab854e15cc2284ba9835a0b242db4ba78a4a16aa5d2c35f00d92e8e35386b50c3d2e860718102972711dc5c945b7862e161404784ad096e19fc2db85ff0c7e2e3c27c8384973f14fc1e9466f8d9a186a202c6cd0cdd0ffe1ff806508092e761eb836507052e3e28e8b8e971712b42c3851717152e6e1b7845e8b6314a42d84b99859206b407889c0972f051c1544b9585be0ac25c9c37308b92e462c1851b0596167a5c7c08f041d2e360fb82b0971706b425b4b8986b613aa5c3c597081a112a5c2c597028e0a92272c08f02d90ec61b283290761138e271806b09c9) (ReplayFast.packedGroup 6 0x3fa33cc6790d35346e26a84b29a3319e435846a38c061a8a68bc3ff081203341e94d1580f2031c04b4d13829a32bc0534d1182560432687c0df01ed0eae27e850307490e8e1d584ff0745343607982910c32175a2ecc33b061203d42ec83188bf304b407f41bf8bf206fc10980a69a17008400e814c9a1315542a8850889730d6c29184b89a0f13ac1e8c51f09d10f2e1e583d09a0b12145be45cf8632189c2e74d03872e102219ac3550669340627e8503074d176631385d899ff04d42224b838a922e0a5e8c50d17a133f60e9802d007604542e144b989720c7a67dc0df01e933e625d84ec99ef039407f4cf589760c82679c0e102ba03d21dcc3b9065d33c603d809899df021c0a740a380e2028a646c079018e02a25f8c0d301312f465e88bbe90f307940da4859806e2fc2005c5c3009e177c31d810900160caa3d9c4bb06491e26207840b10b11abe2e386ae8d4b02dc05a8a928c1f030c05c89608b4b15ec2be87ec862b160c6464313869e1a92135c3210741061e16e81f3030e1694152400d8f12115c670800c84af04c408241a990f22ea43d9413f826a10fc032819a801b1e2422b8cef08c611dc006413d811e05c2006c8af0e5e1cc43c5886d1082213443f8581081614641b28cdd05760b442cf88010f8a1b1c36286c901e2323404786410c02192c30785eb02de0c4c18a8383082a05c409f813d018604840d4800d0b7a06ac10881d704d506a612b81a904d133be3c48457115e1e2c44c887f19ba0b4440087c50b062e44362864b10da33b621380f108161052675c0cf013933a606480ac99cf01ec0a74ce58102053a671c0c701391e263c4888e92c705fc4b142d585aa16ac28082b699c30b4c66e4cdf8aee168266ec2df0565336e1678cd98b0231ca66bc427091132f628a8cbc99ab0d9c1c24cc381e2105a5c2c5c3170932ae5f085e2970b197c21c487b90d22144218887a90d310ac213886890fb07cc5c247ff834e0c4426047898f1232ac3ff849108d221f433386650cd619043258c051985334e03080fe998711240a8886d10821e2c206836719860aec16b8cd299872e9c44f85850a2a0c5c20b8385011605a447a47ff8ffe32ac3358c05089211b42948cc919860aec669c82310021f14667c25503e23312661c4491973315c2364cab997211a46678cab1985333e1698ba70cca192c3338c0b10da227c420878b081a161428a8317082e12dc07480f1034e09e44004cc3889a112c0a183670eb532e6224847a996703c43c548ab835a161c25a47898f121ffa43eccab19711ffe3c58cab028611323c4c7891986123424888af0cd21b243358c050cca195422481511966208c656878b058e167c43688ad10fe13c42148b8517d205ec52847898cd21b24332864b19861244667887d081e22ac4358cd10ffe15f4214841501e21e22668c2df052e0b4417f4ccf995a168416f82bb05fe0a5c3e1878a999b16042d04ccb81aa066a664c2d70b551a1e16e81f30d0d331e27882a6998b051c1534cc3889211ba660c143197f10342264cbd862e12da1b8c3710a1132ee28d8bbe997332cc2264caf85c232ba641c583190510862148420996f10a42094cb58a3231d2659c14702861d52355c5390d5532c60fd82b4995f07dc649421d814214e410e4a2d82e605dc5164cad8aee1604434444188161102655c40f081a2142410ccab0ffe0afc4104cab859a0b1c3ef4ca980c6019c0cd47c399520b3416487c299531ffc167879896cf10745b34ca780c21022652c2ab02a1290652081791331328e2e985bc994309541534c9f83e20a9264ec53f0a11186e2c084270b42186c244425f8c9619fc32e841504be16422dac5b5177d326e289857f177d326604180ae992f01f404b4b5b86462d6a5d5c36f1755325636485eb02d9324e16882b099230b845c64c8f8b121972646c0f1059a105c2cf864f0d9114ae295850898a7314c3644c038282300a645c579081e10a43314c6f88d231ba644c1731469321e0e88244990b039c0864c83859a167a640c58118c131fe0c78ace8d870c64313804e8d1f14942d446898a4a12f2331c3170d85196604080a68c8b16d4358442387762daa1d9c369081e1a2434786630c8a196422883b302fe108a305c60b0b7d31f6097810098f731d42274c79810202ba63bcad11592162c54d42458b7e182c12246b58a2a1ad2361c6c30d3d1aa63548b8298eb2eec2cf4c738a36167a632c18f028631922cec6630b6a1672638c1090bb616ca637c5290b5131b604080a898d70f9c1b683c898d3092c124806c98cf05440a38a8289cb063c2724c65889a1016202848898c7104c341c64f0d05318628c8bbe98bf14a41ebc4670b510ec61eb83b0980707cc6014c5d97762efa62dc37308ca1172601c2c70b3e300c1524c59819a02b262bc5290b55315606b819a98a716e42434c29881e0d9c2254bbd89920c9c2624bab88c611725cbc96d02f6253a5c3c1e303751b361b4844a8d87104c32586648d7b15ec218858c8d7716fc30582468d6b0c5c25946b382f22b3a356c0cb01591aae0f786948797140c1e546a9963a162c5be46a586160cca350c4290b191a7e1b38b8687c700fc1f1409580520252229c59908a51a662cb8bbc810b0104042441f895e107a34bc367175516762ca859c8b6f14742db46878b32)) (q (ReplayFast.packedGroup 6 0xf22655ce0d195605ba70fc3d90a9519e633c854a9bc7340c4ee4bc79bc638322e2c6330b890aa6206853303e616642878e0d178e15c41544bf988521052154c5990cca19ac32e8c0509ee0aa21d9c32907662fe25e3c367178d114e0a3836708a5387600f80230299386e1b683a69c3315c434a4baf8a462eba106c08f0a3a08325e3cbc71c19385e4ee891702c62a7a70ac4291109384e0b48a9e9c2310341b484509c1f13442a642b798520ada703c585062e381c706c40d1c170d9c228409980fe0262704c5c70cf5381e69384b69c0b034404e44b38b0a142c26a840d062e0d9c2598d2708a1380e299854c9bdb357c6f6831c97af007c5eb4e0180fe31426ffc4290b2137f65e384509bf7034c2d84df9846a08cc29f8c6c9bef10342284a599b1a12f41aa8a58996732cc4004df5846a2ff411d4df39a560ae252cca5909d612f26f8c443025604dc1454ded9abe01ac1ad8dec97bb2f740e34def838e0a2a6f6c1b3097d2e265ee84bf171213026afc4c114b206ca61dc5230a760db461d83c91a2a197c1d244fb86ce13ec34a8c050cce1a5a43cc07b00611a6e34d80e504f221e413a469b8d3606d403381e51abd20ae3b3882b011e1eb22bfc5130afe12d26f5c53b08ee0f3a695c01d0042053a63dc36718f501f6018807d1a55347e16581ef047e2e4462186030d9530461fd8c109a1b095415e8d1e80030cfc000469982363432331c3670d3118c619f86308aaf161433141eb83d6155a607c043181d35c608d8d708157032c0554d0786c2341a6f4c1ed09d5376e0f38dda9bcf0efc62c4d77892635da67cc1e719f135d61ad8d749a37142c68d4bf98a6a2fe21dcc3510771028e05980a29bcb078c0da46a581721a92307c0c50c1d316e23b8c5a9ab704b467b4d3f807234fa32fc34f0cbd031e0638d5a86630d3c1984ab9806a2ae2311c6230cd211426f1c625054d111e1b084469bc3078c0d94ddf83d613b2318c1170612107418d863108713776069809c9bb70d6c6ce45df8a7e029a005cc6d000714fc32c4001807e107400580030002177a6ecc03b022e17026ebc4bd0369155e2ab82529bab03341df8c6c8f6713fc1e7462986b61eca18cc1230b81001e01786290b82001c18c4dd381a216c26e8c0cb0cb10f4e282850707a5373e2e48db09b9b034c1cb8cf0918b07ac46240878112021c2844dcb81b207ac2ad82529b93035c2044dc7877e03342004dc58a760db46e1c5230a11303e0938c0e9b83148c1b68c3b1b7f08a46dec0cb010908e65e7854e846708e428282329b770e6403f4db9819231b26dbc1271b6b321422f4db3825a33dc22f4b6d819e16c25b0c99916da0ebc5b04cfb822233ea186c31d1b1a0c341e44db180e202cc04945df8bbe04226d7c02f0686170a6d6c35300d90cbe1a883bb065d36ae1e28c8c8c7718ec0274da988ae11b26d3c4911b4b115c23d4da386a604d424a843e9b43172c049837b063930560ae8073017e30546c44cff893633fa6cfc021038d367625d84e89a8335040ca4d9b8036025a6ccc45708dd361e0ae8d869b2f0d6c1904d9586aa0cca6c9c13706c2110a6c8c0cf0131363e06780969b1b0c2c1a7831c9b170d6421f4d89817e0df40494d8780e6024a6c2c33d0655360e0f6806c8bb30df42ec4d818be206526bfc1e71759359e0728d668023004400a806c801f003c009806c9afb018403284469af70c3418f4d7983da13a203fc07d00fe14226bbc35d025610fa6bac4bb063d33d61ad8cf49a7b077469e40f5805603d26b9c12b190918de19d830906560c6431686368453088411485089ae3038413280f28423019c03484ea84130824278821099f30d6c67c4d6f8922066a6b6c5bf1ad7186414841b7804a06da6b4c3c1188d359e09880fe9acb0f14197462f878a31b2001c62f0b86000c1954ba5869e0f1419848c581b22e92055c225038e0074055467d8cfa23140ad88cc9ac7098c08d80f2907f132c41f40f58b86175407a4079818e01e40534d61803603fa6aec5c30b1635726afc0ff04e9049609280e301fd357630b82929ab701e40554d59893a16a26abc12d02090a8e1518d5582d6354e2f586229aa30394081477989a213543bc47818cde18323bdc781099a1dea6a7c3bf19193536207844c8f0f0d5c18f47838efa1e1c26587829a0704bc082460b81a6340a121c60b0485139e034806709cd351e1aa8d469a7f00ec69f894e9a9716fc30c8bb4846f13f428082369a930994080893a9a8f0784274465f86160c82318c6310cbd35160958d4386a6110a6a0c5f10ba603ca69fc03d051225ca69ec1a1036534ee0fc82b094b313040f384bc92032964480815d138132c60a58cb09a7304c407e4d1b8af2346a69bc969142e06145554d358192196265ac5590aa61422614c50708c1159e65a8c288acb159c27e85649a67148c1fa855c97f312bc5fc4bbb824e0432366cbbf17761b32698cbbf1a5f19142c6469d8d3a152a31cc6390d7d304e2e08c129a5b13542c64d2b80f60ad2694c2d3172934661b983c88c0f346425a4091817a090c04885c90c0d1a7633f869c8d271a54349444b86ce10342254d279816199a225c67b17c2112a692c1e70375348e1ad83249a431b3433486c90b4519ce3398486883f0ca420f4d1f83e20a8268ec52919911a6e13c8273025e) (q (ReplayFast.packedGroup 6 0x37ae1b98dea9d571184248845e894311cc25041ff89f207fa754c0d119e13a9e63a8c309d4b13a42b24417881a0c5c20b4881884e2202152c2dd05493a8e29e8bae9d430dcc2304e9f86de118274ec297060519163228c809d37118c5cd4e998a1a134469846398a1a131c31c8bbe870b032405341ff83fe0e12693c69f1a4e32f20fac353066507160e281f504693a5e0a181511511360e1af8d828cc7147404786628b6b15ec28685b50d413a5658689cf08222c12749cab7159210444df4e9186ce1474047838306863352747c12d01f903de08e80e101ed3a3600d8061020132760fb8c9c8aff15fc60e8c9a9d03148c7404e8b86ce1a52737c5171cdd39a62c08e689c27058c7094df383f237ca6f5c3ed1bd532f62c28cbc9c9b148c72646b58b0a1ad2455c517115537a61b08de89d131484664425f8afa097a743c06309d93a1608c80f49d070afc161879a987330e456546938a6e1a4a740c3f50ac539fe15e87c89c8701a472143df81820f7a73ec2d70b591e06325867f0f0139ee35c87f49ceb103420588748d7b1af464d40378a4a00da6a9cd5309c91af626686bc9c870184201469d8a5e134434e4e3d83e22f1a35ec6450d7938de18884c90d111a7634e86bc90a710ac4294e198a760f321b8c53b06e134b61b9847708c11ffe3ff8b8e9a0f15e4696474f83da341a3a0c74f0f320afc3a0474f857a0b0c3a74d8587ea361207bcca301ed37062908c2a9b2305147054c218a76148c6104d858a4612fa61dc16111fd30961fa856497f30fd425347818af61e0232fc36d0cbd2f9e29d8dc0977315ec5fc4a2180ca38f24e0c1e91771225e0308252910f03c44f746b18266066a31dc63b1b0916d62da86b090ef0d7c20041719aa20aca0b6c16d02e11ec612686c082db0a7c0b6844902a21ddc0a2844908f610f443b876b88522a0235bc12d03351abe1f48c3a8b270b0c0f885111c3105b60b68171910e17ac40c416d82da16642c9817109aa142c256857b0d6e1fe407882bf04aa1a043d8857b0d5d1ade2cc857b0e9a1dac12a86af88161aba0b6c59302e21354285816d0af60a5c16b8273034e12d460586b70d4221da44ac50b047e22ac6128c428f03102c72144bd80f6364220cc67f0c9615ec20c84bd0b1905c60b888950f02221e3bb843d02da1fe440c87bd10ee03c41648ce105a610a46a889da8bd70b7c2f54171912e22544e082bb02da14942cc88870af61ddc51087bd0ff220dc43b81f101e209542058429082a05c4606864905b638da510cc5f02d927065d3816c912f22543c0c16d0d730b5c5d34681835a22ac34082688cbf14ec1f48e1b0cbe0e82328c25503e206b4153878104d1193e0d682c91381164e44b888702da2264258852119921ef462f8a20897f09345f3416f9aa605ba0b8c08f0af6105432686510c9e18042f686b9171e08340b881a7047a062425f830309920a342c9489782da39d416b82d30eee20643fc859901e2095443b8c0d095e225a73cc15713d939d673a816c9cef021c0a64c0d8af6102c21485c7181939d65d3889484bb12d412e858e8b5f14842d74e7395720a2a5d1c2a70cde19ea2bacdbd079914e61b4853882db05b444e44f5881a15ec12a8145057e15d422884f909ea2e8c1534727849a08ca392c6c50c9610522f5c2d1052e32bc6498d3b05661a6c280827517ba1686092828a831b03c44f9416d8af605b440c87bd0eee336c362864b0cfe21dc20584291bfe105414680e901e21fe4168827482db15ec43b8777058e168436286c90bd615ec20584290c96105407687270e4a19fc6ff86a103b6104c1a380f10522185c2e18141031a05b404687bc9ce3076c34c4e6f899a22aa736ccdb1cd71afc5f08cc09a97075c6a5457584aa15ec27bc66b0cd2301415384f70ae939a616385a09ccf0b1466c40ab83be02aa732c0c90151398e0ef825290fb0b7443e4e61966a2cec2c58b169cbf14842d44c618c961b146304a9180ca0c72510c837112a1ddc5d487f884f300d4019827892eb2a44510817912e939764f88b7b08222d6272dca8902ae27c2720c53b07d2158270dc3e91c82386a5f1c53d17c5396659a8b27082227826e0cdc10d81395e56689f102c624b272acc5d1861394e15685089ca302844cc4e1b8a460fa470d4e4f8c4a32fa554c985145e05e45544e4d87d20db41d24e4b86ae0c92724c1471c1923860b488e0880b101465f46af8d5e1a826fac5250981346e218857b1a36135460586b70b1900de01b80350981318e2bd831718c6346a2abc40d0aad2fe62058bf88843102c2104bd99bea07145ec4e4787ea148c2318e4586de0e9a721c4290d4212f42094e419a2a0f3271fc07f006138f603184e89c6f19bc71b4e199c320a9a71dc14508a138e6205865c9c6f13dc2b882a09c6b051c0a087729c670d2c2e04e3181e21bc2717c53f079d12f62648311097914e629c86949c5719bc5f0840d028a38aa707c52f1c1d153e28c8367070513ce0d081c6898f14bc26884c687bf0f7c05d854f09e60e0a341c0e101e51976257865c896f1a0c25b4e2d862e161425683670a1e302c32086950d6a150c1bf46a18af61a82715c45109f20a926ffc57b1bfd32de2058cb69c3f14c470f4e2989f20a9a713c53f06e6142268dc3171a3538960a28e0c9c4717b40b54e218a7e) (ReplayFast.packedGroup 6 0x132c455441b8d1619fc32e84c508361632694cd2905a614042d54f0b85a611b42d7442188421dba202ceb108093c262068c659d6231926fec5971bf93c1e33b83249dbf119473e4ca780d2329a75ec2550d4d358e06f8d6297b300a405e85c28c5f032431745cf9b120df42e7423b83ee2fec172823b17b109160ec82449d4f048c6b64bdd8a4215720d8c1b117b93a2e0ee84f28fff023c32086010ffe0e02727ce4f054d380e11f8e029cc7165c7454e558062027400d8cd280f701ec0a64e31899234ca194c329132138b616382a49c37050429c461184d2184410746998276113a0a9c2630d3100ce01981529b5b00cc6d6437180660dc2608c0331821303e0198c0e918b00cc4624c69806631a2330c0330cc12eb60198bac804f00cc013406d806601b264ac2df02991aee10286ba86f302241bc4c0780660d746034b97972e06140be8a1a97a30b3464a43df8a1e0f7a277c59709dd26b62c389ac863300fc18c44f18aee2f420ffc4f103fd381e2c08e5498071604601465f8a76197a6fbc1270335370e0938d6e996f15ec65b44178b0a105a1d9c535076518e62bb86388a730af429c4b578a2a381a003c111000d03860708b568c77033431d432b86760caa6c1c2251cc52ece01d8a488b2716642c946c3810e2eca32fc36d1c351946291865e8a73161c32844f58b2e13d2079c5970a7100262cb8e2c8003045c000400781be03ca002c37d000e172c049800500121b0a450cacf169605f44d0464f90063b7c3e3878d0c9e22826b8c2cf05961d42676c58919d92f66019814b0a060dcc5ec42a582820a926a0ca4702fe267a68cc175129128f60208a3d133d31ee0be8185142109ae294826a947b011c5ba83af16d128ee51d83af147931d60be817b12952b0e0238041158625a41d78aba9803010402186b393421acc5244bf5878e0f042844b5782be358a57acc49015a02a42038401010614f46e14ae38066360a4bcc9131262162c494431b86120cec18d4971805202cc2d9463b877602a2219c03f0866109c31d486780f6115c0a7486580ca018c27546858432085c57a468192f225c410a8984841714440f7823f0415180e43281ad0b0e145c12a81f1057a219c45586810cf61a143378603054e083c0ae876890cf219c4324a0793c2058c48d48d9823a030c24281651a811cde172853d0e6707dc11a471d82ba35c2389c58118ea37da361c02f06fa0d0c36140339d7a00ca371c8d902f222ea36bc507074909e60be8185140d00ce38986e30dae1ccc01987371c621c7466d403384f200cc37144fb8b2e13ea505c5210ac5271e29d83ed08ee34624dbc15d14bd258e0788bb891731604753425f9172097a394c317172230745c547218a3a2fd213cc2d704f11c0e18b81ad15c51be62088b568de300ec638457f835a15fa35ac51f09811a9e25686a689f314342d1405d980213e435a40598a3231ea01bc17f142d00d65278963141500ce3898e310dae00dc39486f10b1200cc01a805d035a01645d48703138e119c39089ad05a61be24d6c2c9028a1942466c8cd136e05644d6471d8d8a192c5dc871c9e0b08dc25f46458c8a1a82781c2e502993af614b8ebc8477011402085070a0608ea731c0cb1cc509162a4834b04893c060ef82f105153a7e23a8e9f08dd36060968d6e86570c2419540f981f2174c6c04ec781963b1a18cc33f06313bfe0938c849dfb04d40cd4efb819e066a77cc0e31a213bde1cb8ddc9deb006c2fc4ef38192066a763c2270cb1313e06f8c4e9cff133426588ac8a9b15345e78ec685830b0416682bf104d0b063c782c10eb1306660c88271cfe2012778cee90e8d004600880fe9ddf09b46814eed8242304a775cee90f921d1c16387a09dd33ba441382cf0eb13ba616282c30f1d3b9e2328150801f003c04b4c1998320b2c16287e09dcb07840e3485f849a217a771c2e3049a0c0a433c867099a21c2770c02d03a6304a3d9c7b3113538c671886d6996732cc436489583de225276fc78d100603c44384edd8f1a1dfc26687849db720143c780f110e5302628085050abd2e663c2878d09a21e2a42fc53d18891ece0b6885e82a70d740a9405f959a2dec2428b7480b713f43d9405980b60164019803500be1b5c3788c0917321c4a76cc3e707953b5e0218ed5933e291c0bc8acc9d3315dc74c4ed396ee2dac1d789a087b70f6c5bb4bf38a76011c020836d17e53b46029805708853b3e1a9835d079115d629d83730aea15826bfc0351afd3b3611480849d9710745244dad808e36b24f1c1fb0571247658f891d02d2278a64fc2c3193d3b260738ce49a4304a46424b25964a27742088b308caf165c690856f0a7110ee32b843a998f331c641459f8a360b3c2cf446b88ae11aa650c2af0601323e0ba898682df0954078816f054d13be2068c8e870f0afc0a28ca0854b07cc1524381870e13bc1c04ec78a1a167a762c51b058a167a0fcc1f90571325664a8b909d8728a40bc89809d8314646414ebf9d62226c21388829d7b00d4019827699af063c66b4cc592fa28940bc8a9a8d6b051c66285730899112e22586b49d77068c0fe4eb982820a9a601c2dd18053ade03f809697a31354299823f17a13ad629d83c89d67083c05e820a9ad735ac2f04eb1886205b2757c29705fd3ab6072814c97d7047c0ca8beb0521)))) (q (q (ReplayFast.packedGroup 6 0x30d661a89ce806f00dc7864f019a2a286277dc36d188d1b8e0ab86e29de705747894ecd824a395a673c0e719cd176e2ed89749d872d245238185133d1d963b2816d1135001605f8004806f04ec01b4e038a22380a756c0811d59396e0938ef29c2f0a64780422b810608aa687c1111a1d25d60888f4492c304b477d40f7805603da122c0c504892536155830292832a3c50f817912e509e64ba8279128205ec4b04907920e28cc4a647258b4616043924bb795122b340ba899e9707035c2034ae793e62c741328ae69377291c5a48181151125de05f8976907f2ddc5c18b108cf319e425a422b84562eda3c1c783107d263670b898d1376056c4d7498d9c2e05944c64e1793ba2a7c0ab8a6c925724ac542815915952b0664b82b893d3078c49b495b9ba620e2491cac113d2058c491493784ea06ea45fc937117e05744ad42b5992e0ad26c3cd87159d384e06686589b0f2a2c0b98a489af72b344968159151120fe41f883a939b273454b4d5f85b20c1258acb15010930b605e80bf1615281e5038aa2960330b47a08b0113691b8e0b186e291af059c0b288d69a8312641ff4d19951227c40ae892c9a0f3b0c55149a393462b42644ca2302f62c0a63dc0b50176230a61ec457194930d60b1890c9703374c18146a58d4a2b12057c0af14312d8e0ab816514e12856088811b1449183e3078b128d0b18d4789868502ae28524d9c15d02be246a477c9b302d223ba580c16311e12bae5258a230a9228fa307caed09862c1a2e8c60f0ba12a966a08a889307089c35648fb930623ec54f4a958c6a3c4c0b98f4713fe15245254a5394a6295c50d8181155d2a4e50c801b015129fe48689310a922492529ca5314ee05ec5014a5382ee32224f5c9eb139d29361e08ecc93d727d42a489ea946f05d44c54a1d96ea2c3c2a48b8094332a9450c8a1c9457396c5664a1d92be05e45014a1982ea05cc4a74a15939e15244fa49ff9526297a4d4cac513d6055c53f48cd919a3ccc68c8c34918f231c56646859e2618d40ab89ea8d031a1434089a9160127364e7815714bd18d631a8a9692cf28540c289668daf140436b49839306245c0ac8a6c9307056c4c1490b952a242c0b189cc9353086c575498d82be294a47bc33d11ee36bc0bc898c807300ec01c48d180d62342470c06500c2110a468c0670885233679989fe918f30f44d7815911a119f633e88cd118e23844d4498382ce23aa47dc8fb02c2294a342c6850d0120e64c188391375260e70b816702ca234241cce1311f51e0e26a84d110711de62a087790f0523ce0d181b88c0f142c2bc86071a0d055600e8154919f14946af402f805600bc01488ce919323cc464496b82f605e44c14039807e00e247bc33d068628da295cd7b0a5523ce06088f2919323cc06280bd11ed00b6015802d00522322483c96b120e28624fbc3530889241e0c28aac806b241c01a4155804205524a3c1811499250e4a38c7b1455184e01d86128c1f03043074035806a250c4a8818513ed17462e8860e92e305cc0bd8a748ba303145b140a392e217440514613807e00f450e41bf837e184a6aec97b14be05fc5114b97952e25ec0bc8a2295272a5c0b98a2294e72e5c4c58aaf02f228d24fec1db1ab927ee4fe817b14e525de2ea85cd1b0d24f60208f2e920f250c4fd817d02f624f2479c8f30176030c48348f391e602fc549496592ee2592552ca5712da05fc50d497798f62a92352c99702f228fa307c6a50c1e25da07cc11901f1153628685770a993d2608a89a69e8f29fc5628173147d2d8e05b896487270e4c6ba4945867a2d8a1a7c047069e01b201cc03912893d1606f81089347292c0bc89a2934b05e44d248dd82f223724a6c17b129928ce0bc817d146535761a68d5c983f307c12682369e8704d46c54c15868630522e7c3430612173a770c0e30bf12bbe57781cb15f52b5e131826715ad38ce08f8ee0949f076c719467d919a059c33e48f5811e3352463c15f02c2231a466c8f5119927ee4fd8a4f02f2255a4a1c943030605dc0c0893e928700d40ba817312853d060ac815711ad00de7a0803702e6252a7a0ca55006e25a279fcb75125a0df45ac4e3792520df45aa49b783a6075c56a40058686001229ac9b71219107e29a841e8a97143c348864106fe38dc2a54cc38b12330a571c13301ae2b8a79ec0e519cd00ce02080329e77068c0d94f398036029a79bc4bb15713cd618b87be806f05d401b489780ce225a799c107186a05cc0bc895a9e63121453f4f2f819601b2692c4bb1a493cb606480cb06053cae0a38bc69e5307c4793c0f11aa93c9646b8ddd13d53c8e047851103e20d9c71281450b27199c33586410c0230141c1820d0a8a164a790c1471c9d3c7e02281e100d9388e4f98157159d33060c78cc10286388c3354d55831e05046aa8eb89e3b34a43014f1b82d2059c4de4f1987de0fac0364d058b0a16243fe49df9a0a2dda48cc91913be058c5504f17862e199c33286410c9633540b4841698e300ec06f8c709e2b019403582529e27297c53f854915193c46101891489f70b0c27d46038fda1ebc301880e920700bc01680291205092669e81bb049208d2787c15115153c3652a8a0102f2257227dc1f10a3a13ea58ac22d1892142256cc0f11359276616d83008d172b6458a826513b119762778664898b) (ReplayFast.packedGroup 6 0x95c011802100d2019c18e81b30982329c23f837308be169c6f684e70aba22b40d4816d18ee21a447244c180c2019c0348521157e13042744cf1973631ec23a8d7a973711ec6ab8b9b060a119c16c4c7b987625845d08303187f0b8c03c8a189877039403d44799b8a11e2611c0d50d6d2d8e17882e90cf92976726836d06263d3a4e5c15b15512146440879d10a124264e58a5d02ba242252bc2c9057e1e7a50ac2810069243e06786b09197232c4874889965e2bfc2a48b3a90af0b2465547f38fe6215c44487b691e328547a4415b82b630ec52b415b82b6059c4784913953629940ac891296a33a3c5534b4f987e2a6a5a6cdcd11ad2cce5b1815f14ad235e50388d711fe05a44df435598f60d5447f4b2d82b626d258fc9f11512057c59b4af1822a1bc256bc4851cf22a0a55fc5650abe14ec2004ab585822142559c501184526ae29d805b0ac523be19f834516a1239654181591251232e465816102d226aa465c8cb02be239246ac8ef02be058446a49dd820a040c0308d9a93b72cb45994917890a0d0c19e8b4e90bb245c4ee8a6c8df327bc37c8b7882db05b442e421190ca08424e9c9d3157e0d1455949d386920d0c55a464f8c9e3ac430149c3867e0d145a6491594d624540ae89da92ff2b5c4e1826113a5086e5788b1f043625fa460c0d1118127760ae89dc93af275c532815d1225214653889b313c120be0d68517041d1fbe5648d5719bd06a63f7882f0352214266fcb7b16fa27b44948457194705745414c31887a2dc25cdcd51173518f631e8720965b2cb42428aa08cbb19746184239847e08e2647c08f17a11aae35587b88b27164c6b882cd0f3531066a88e56984f355c68c46798a1619e2444c889175220ca54cc031013a3774702801f003a019403185651bda13a24eac103160124460188e8d01391f9e4ea8a9902c624423d3cd5110711aae04788348d2f12bc29b8e628ad315a46fe45fd8a361aaa2c9c80505921f22288c7e705921e9a27dc1f1041a17f45f0866f0d2d103e28881f1028a103c1b3808f0b2511461b384fb05861142610ce571a7235ea303c4d50c0d13de15f82550b1213da606c2c31e4511462b4845095532a8c48d815914e12a9e4968b3702d227c22c6c5770b1915be3ff862088a315bc2b884f708a129d612a8a748d4f069c759425d8cfe15f428584d504ba1a9a53ac0f1181922ae28b81ad18421b04264823d184e22aa2a6c4d5115513de2cc84f6881f103c6c844d189a21532530c5771a5e337a528cd9f051528b604788f0940304c44fb49fb84fe08ca4efc9e11546055c53849d198822a5a48cc1311ac123f67118a8a91a7234c48c47df8fbe2cda469cf1b11fa0594469455d9e2618d40ac8a7e8a0713fc281855c921f243c4e8815d14c123061cf8eb6910327ac7798a7e813313fc281836f01310f261e488c1155521be0158ca301c1214e0e681d715d90d5663d80b312d908461aa82111e3d10c642984311101214e429886e934b01a403084068fef1fdc5288aa70302284a4cccf3114ad02460eb80908d77277c56744e183ae1aea26fc4e109be01b24c3cf2f159d25c662485590aa636fa4b3cac702ee2d0a1e4c8c11b75000e1e48003079518ee1ad8f1e865f18ec00f832e92bb26640ba8a80927324e40bb8c8e927329d40be895c9183230449c4949849a374249cc9711401158628085050ac1237652b896d03062aba460c17702e628c23fbca2d13f51dd65a5817b14911cfe4d28938864b0c943ba873e8f7723f446e88c08f2f261c5188179155519ce33987b28eeb0c9416682cf0f2d1db64a4896715511d3614b8e7304e51cfe3a682cb0e7d0c963dd877505921fda0dbc325064601ac0db4427884e1db23b1c7630ecd2bf6218876388561d8a56dc0d319e23772100c20115b63c4457e46cb8d961e3a704cb7b148e10745b44dbb94aa060450b4cef99de2e52678cdbb012d2d7659b8ad3959a059c49647df959a05944f847558a5239123a0c7410ea91e763a0879d05921f7a3a2c50d0a221d12482c78f1ae21d1a160c2c10fc20b1c402469581a633c21d4c0651d0d01de1a08b5c80eb01dc03a8694864314a419083a884030804484820715a508061028201120927f609189fc85f70a5c17d46cb8d961da203fc50900fe3aea339cb2b16f50a6e14d829900d9106620c8672971712b42cc82551c122e2a5b9c5991d792cae75f88550856109c4384a9f96622a7c2428b2a95972b2c5b9848516f13d564b48185142d3d4e27f85030ac53d3e29d83e91e9e1b024f9c9f3125e058c5674b59951624bc0ae89f295eb14ec505479384ca080c3c94a2f86ba3a924c2c0cd15e925264a4817b02f226124a4ca2f02fa25221aec36106ba159231bcb590c6e2da27a8c1c305150eae29183aa9e9f36fc1e64f4d8082011c1e54f4b9ba22282720c5131171331e2918e4087570eac2b1472984aa3c9a365c7470ea21d7c394877e8bdb33ac49645e384aa05ac2f185ed0cde1b2c6634f4790460b743ec4f45988e08a27a0c99f159a05f45a44f33824a28aa797c17716953c366cc8e5689f32b2c5228179133908e6286823909f12bde1148034842b2bdc10a821912e514d629a89ce94070bac196c32d140606040c1894e9407257c0c28a02865b262c51a817f14ed0c26184833b0659281649f82171409)) (q (ReplayFast.packedGroup 6 0x21e0698125010e0694529408787d2069404d80d304e209b404382e909720494780809b024a10f412d87b312260abc4e881d708fe28645fa83bf078a0e6c46481a9050913ce2918374897312e40d280d3024a3c0225cc1a51af506a64e98917138606a21f4c1a50136034c16b847507d111ae1df83fe850b240c1428d6d08fe0f1430943e99caa35ea116c115023e286a0d2c09b05a2034c7568125189a3b52069c1a51a2a034c1748dd308d5034e04d8297034a345404d82d105ae08b477b8c4d0ba211d41ce89cd169e075c0d28d151a7e026c12d843d01a61eca116ca2b0b6237ec6be8868834b2c040d28e56843f13cc13b41fd975e11d20fcc51f1bc9077e28f852309721e1c2b241a581360b5c6cc4087810e026c0d285050a02380474e41a5810e34540d280f7850e2862069c9a901a62b5c4df8e9313a603dc56441a5810e14142808e3f15b63454283809b05a231341d085070a0a0c4c1e6847e810f021c04d81f904da0494181828b03be087c0d281c6810f026c04381f905a2141428083e9010608b40fe80850042334a1f4c125189a2862157c11f07d107e604d82d1010e313458040879af6026c16885050a02021c0a680e51cad028e4298aee8137026c05181f9055e033c23ccc9717a90abe05189dd055e028c68a81f908d7055c233c8dd02fa05dc4af43e593ba28aa0fcc0a316da07e213fc9a702f224ea0fcc09b05be028c6e98b811bf634545398d7301ce09fc43383e5161e017c10a87d6814707e45d080a30136119c35b80c905be0cb2233c1f91742028c1578a5283f3028c04d81f919b90f4606a825283f3028c04d846705d607e417a82f7195219dc1e88bfb1bde303c68c800d09d62202233c0a316010f4604d80a307a233721f4c1150246284a1bac47b06ea11fa1e8c0a301360abc1e8867719520bdc17a81f917f62f546f78c0f15650f46051846701360abc05181f90606093c1268b01174237ba044c08908b6053a051cda501450ab628882cd059e1e5211ac457055a08d2157c2df01350ab61578478846b115c785846a8147028c5a887a70147026c1698d9907a20bdc04d82ab014636e41e38d35055a08d469e83ad01923bf472d862f1baa0bd458d8b7b136e08664968a4716ea2da405f800081470f4417a82f7195219dc04d82ab16922c6c09f8b7b07d2048c69f892d161e267c5ba81d704320d2405183ad08fd0fa66078ec287170e541c58e5287a3026c6a882d31e190c7e18f83d1128e2822069c9991505026e06983e90b5e277404d8c23139516be0698ba108f6026c17482f713ba0fa416c81050206019c03085af04a635ec22a85a715ed16be00d806105ee0ba412680a700690fa66a880d284c326245198aac81a7026c1f480d301aa37dc1308d1505e20cb21f4c26101a6026c06a8efd05ee11ec6548ab5174e06ec3278cde84c3026c6e98c4d0136034c17b8aa681a7034c130826b93be2ccc59689be84c311ec06984570fbd043e33e84571071034e04d847b05b2034c62f8e0481a7043c580409b813609844878d0304c2034c04d8d1504d628521f2cd150465055e55789e502ae29da135c0d3013609f461f826081a711ec22b87df0136098423d807b002a034c22b845b1c3a09aa069c0d30d2a0a6c1f2847e87a305ec0bb89f8863f2a74513817314cd098604d831f07d20f4465486770d620bd406b8d03156a2e9c13044679a062c021f4c31f01360f4433b86b105ea035c2b283e91a062ad21f4cba71af10f4604d8d0316020c7e04d847b1762115c18f82f5154d0c7e04d8bb1021f043c23d426189da2142100c39707fd06a6490815914f505b6456887b02d9057e2b283d10ac503f607e8e56821f115c72b409b87d211ec0d4810f0402098404d815e848f2f3434481b3004a0c7204dc6770136372409f8ca903122e9c2768ceb11960c7c3f7415f84c2080408783e90cee32a40d48467156a033c77e84eb048e27ac789815f1111119e58f860b15690986100810f07d206a423d826105b2119c62f8cea88cf04fc33b8ca913ae337c190c4eb063f2204456858b12622a340ae89f484c319dc6548c0f17060efc501420187d22db41004247915a2084730420188f6115c0d48aa707d232a4685847b035208040d984571c3a19dc16c868f0eaa0c7c58d8f3f125a27c4587879315c9080623d845708b6387408783e90cee06a46e48aa705b21a3c190410f87d2043c67586c108fd043e3e783e90cee32a40d4847b128a119c2d7809b174e33fc7528ca9126e232c2a0867718aa371c087864f122a242410088bd03ae02dc12386090c2a2ed413182611389119e4a283e905d6119c57a847e88cf251423d87cf07d219dc6548c0f1cbe119c6e3832c917b256445e815d1269251616c87cf03522ad23e7c7cf16da0fa2472c5231c891f3e3e7847b08ae06a455347cf88f6115c72f82d88d0b0ebc3e743e98d0a11ec1f484570352395a342c47b0d0a0fa2434c05f0f651a1622b85b11afa19ca2aec43d0ce50fa60d48b0108fe0fa41de8ada87d30fa423d81a9060a0b642ae8a2a87d311fc34283e91bb91a1623f853b1416357a135c5b105b221e4032868f04d515762d384670062027400f801d00ca018c6be8ded09da1a14456816d13522b5c63b44c186960d244a241a99aa2355c5cd8c7b08f60c146788103020a) (q (ReplayFast.packedGroup 6 0x1aa4448410b820e00d4247810b08c61dcc1cb89f3024a05c46c3410b8216056c241831f0d8e1b1432086910c9619fc36a875f0db21dbc3c5876907f21e342148dff09b613645dc8ac902360f7c60941719b9a0fbc09280e702e2235a1f7c6b3010211540a7410b806a108401a83ef07d6123c0858d8709e7049447e410b88e637340858451824a27ca085c3730d660cbc32c810b08a1115607289f28843390c247842088a310cc4f944218842361c092810d1602006c5f84421880a32143594405819a31b21fbc2ed05e60ac2085c29b05c62e7c18182250c12042c6344159929a0c12083c159006a123c241810706f60f9c1fb8397159e2df44978121017606542f885c9012636c403780a913410f36168830082b300d40838397091e05642248151160204946c34159872e2b3c4f9892f02b2059c5458b3905a235420b8c14f194a02044504107889211ca01ac03502e2041c2318772820f041c0b880350ed21d643c684630ede10a4633437791721d82083c171020e1e3a193c74717221d42083c03502e21da42548463064e1604006859d1782194c35f8be1197e04ec16f8a53020e10843c643278a46120452e853b11821b020b8c03508c605c420788b111262214439857b0f12050c6a686650cd6192c32a8c05082a2fa40748edb020e17ac2338151104e0aec3fb887d05c61f720b8c463095212041b6817110b621d4448842906ee223c29187b919b61b1432a8bc3064e3d3a1bbc89108523a64446417189520f341bb81710cca19ac334864b180a1b242cf8405001a21b47348822880b36143e387910b5e38b466887a0879b14341bb8c5d02e10dde2bb858110e105c60a18cbf015f353442a4035806a02bc3b7878f0ed216043af831102e21e3218fcbbf09e632b20b8cc61196d056e28685190eb5034e29d85010a0e034a081c14508a102be05784a881ef0ddc23040af81ee00d40818c4d08e6056c23b80af160200c404e801f1521056e12684bf0aca147c69140af824a15742b2835b063a007c05740d381a60f32085c10b0515055e1b98e20820711cc22b84770a22115201ac473006a1dbc254875f0ed2115c3c6842915922a0c5b881751c6e338c4cd407d834e16da01ac473080a12a422b8477006a0aec03e82c102b63954233407d8576334416f807c806b040c34a8455024a395401a8a190aba2aa42b282710d6a0b8c51080ac806b049418f80351dde3cb4181824d0159040e668817105be055c0928eef020600d4181801b17f91a5616c817184d62444554407d82e201f433e4689828635342278367106119ce0728ce48c9f236c508837d1419191639f89bc8c2b1ab4309c0cb1e89101607b84050f1503de07b8405115a049423984a908ae21b4457884110fe003428c842910461fdc1718c030fb110ce092810502063544030801b1d4202a401b440581ee10cc20284a88c17290456346098102344a202c12508e6115c23b855d152903de07b878b01ee11cc25484770f1a1dbc3af87690ec210a41ec8b7081ef101423984a908ae2c0467182971c0a03dc181440588e6101425445d18fb60b7441245af8f5e1ed44b1879a8aeb0dcc717455d9432260c5294433886611cc254847708ae04945298a1905c62194056451188e6115c28882d11caa272a288c47308ae0494082810300c22a4a27dcbcf1c3d10ce264843307f113ce5e085810aee1d9a25cc4b9127229540c18968897324e4555443388e612a422b843288cf0a5c13a44559602055c67180f688672c04432809c880b115c135840505b1103e4588e1510e5055e580815719c60fa2202c47308ae2f5428085051c7e2c021fcc78d0f1e1dbc3af83f38c8a1da21f4c2db08cd0f06161840e874b161c5c5439f89062caa1cec28d11e10c8602688f686270cf421942fb80563052124c8f304910a762418404846b256c4c6421f8a2a3c5a019c137006508660f3827283fb0b0c27d41b1810e004404d812f824a0a0413a40d181ce01ea03fc01500a603fa008c12f0022021c66e40118022021c5fb855d08ea01fc0688c9709e501fe2ae8011010e026c5fb84750a4611bc22a847f05f614ec171807f055d04be008812f01ca02244338d151bf6087c339412f9b4a021c3ef4011810e026c008824d025e1d3414b851f0e9a09cc0d8828a825f021c0fe89ca8023021c04d82fb010e08d447d809b17ee11d4291846f06de00441d282af05c60c4c23f8ddb0ae9004604d8087046a2fdc10c88fb08ea0fe41f98305025e0a7400842af852e09ca11ac087013607f417d421f9402386423f41fd83fa021c5ae4219810e19f441c8bf71b3107f611a8c4c835324a465189ec82db087c1454087810e0bd417b82eb01360b5c0d4816d0192345433b8ca908f611fc09f8df70d6e0efc4dd81fd04320c844eb41fd878e0efc55981fc850b247c5708203160505b60d4808705d605b4092832c84332a0c5218181168905b6043809b05ae0bac17b82f50352086423d847f195219dc04d827708ea1b040b6839d1b1e0e7c00e84eb1bad05b609f8ca90cee337c196816d181e37dc4328880843311ec23f83731b6e26ea0d4c08705ea0bdc04d82d116da313477f815108fe04fc1d681a91baa18bc7568b1b19be2c3c0eb82188353026c168808705d63bfc6268ec2834b008407f40d3878214ec1df8dbf0ac5) (ReplayFast.packedGroup 6 0x9c5cb89ff14462c446ea8b0b0102154408980df19f6174c2f8819509061214586813713ee362c58385d9160905f60e7827b15d902a60138189172e04a40548afb0312009c4ff8b970252288c5888dd51616027c0408551007632240898485161a2c3c6b38c3d139e09d457f8d630baa33f42e18ad51a7a028a094c0290233345448640a9804e288c5888189172e27fc040855102262bec6ea8b0b013e00ec7198ad51912304c0e480a3034208bc0e3409f867a0d0c5838ba51609009e0138b1080cf0a0c05140278ab6043403480271616019c1df8985091e2c3a033c119161a009c5858067024a156c086812915f6273c01581131a7e25ec05a817502fa297c5818283014635b45878263187a2bfa033c345067e2c14583830b0771009e092855b021a04a408c8b0d022612141a48027003e019c69f897b02ea05f452f8b030506028c299855c80cf2c3424280c3025204944e7802b00c2044c05380a9075a0f141448b07007e084c586834900ce01a457680a30b7e0f8c2fd8541038213ac30740278ab604340308043013e2c0c0bb817d14be25ec040800b0cb20714013409f82322c341a484850ab60434094812502260a0c57680a3007a027c2aec0c3139e00ac61a8c128ab7039c52f81770ab5046608c855b850e2c0a2a8c0b1018602a41df8b0a823305dc6b98a5e8227044c08c8a23024a273a04fc09f1a2a25ea04fc189013e05d45cb8a5f1622039c299c867161d14665888491161d09961328ea68a2328ec4a544f796f2021c59844f58332065c03644f38086286201ac0350955136e3f487f511721fb226cc53f0661129608584a489a3230470244b38b2a17f2083c491091a041a254c2d11729128e5d387be88b314bc268445590be12fc6248be288a7042c251445184aa07c475c444f834e0aba210c0e904e9103e0f8840e88230b743ac440f84aa0af4790416d82da0b621fec2f914e50e465c88c1d0a990e261c883890a110fe62bb8d3087df054454583df9c6a1d640a18816878304ac6a284431d6a0d842814383891a042a187c987151507d676c85df18d505c60858499091a0e0c1e081711ae61164359817105be238432c81f5061e0a6c6f8822502b10f0608583830932123407b83c11ae61acc0fac8e10cb231b40fa81568783042c1c188e1091a361c2308d2d188e0a1c25c438391c21264246859b08e60f041ef8d7317ae1acc77d838318d90f7e16f8bd517f612e40fd80a68783166c23988e1093212340a88d8702563514092810d08860f0476c88fd1da61d821e0c01b1df63ce4054853f1d9d0e966c9815882b7056c6c343979a2a2f2a1c1c1f500050aa618b83a4847314cc11c410b820e1194085839705521dcc083810b072e0aa42348e890eb2051c3af87690ea21d1c12a82bd1c790aa623284690552148440b885b1c6a1ee435582c303e205bc66487f485530f0423482a910123a243f284f510850aa61e0814308ca11a4706840d070603c415484f70f410e0e7448e0d0cce19041b3879b011e147439088f507061ff21e0c469101e20b429087af1d12040c16181f103fa180c3f6852d070e08f4310856307aa1ffa1cbcd29020d0e0e2908ba706f20aec54c88e9082232aa1bccbd71a5637b2154c08f10ad08c65d3869b05a9042e083846908ca042c2478d2904620aa40a88843106a20b40a1876b10610aa6154815110da223c41181431c1a19ac602837905ae20043e281f1070d0de66ee89ca85530544154839711210aa6287815107aa050c1b382a91bba272c16b83791c1a199c3208383011e0f7c3d04379945a1eba18fcb4d04d5042e2348465021634a4118c75f0f1a1dcc3c587690eb2051c72484b30cd61dfc6028ba70d720aec3a88ccf0e8d042e254846908ca042c6268231063e20d440482e30d1219ac3d28c0503e20e1c3f282d71d5d0c7e1188213063e21b444788230e621cbc3448143081a199c32086010f8a0b0c0f88e91011e07f43318cab171e03140768c86863f0c7c1cb831f02860d9c22786650c960f042598379181a1efc35c83df89ea1e6a1e0c80f0f5e0f0442a431f915a2244154c871104a30343e34231846220d440487d1105a050c16e8cbf0cd6301464f87a4846308c415487d910da223c4118f470d1210340f984530576087c5d3889e85530aa418f839790b6205c71a859910ea39d42148c631166222c53a8e7a863f050c1b3844f0cce1994335864b180a14cc287831f101e0de64098c8b12c6207435c87e0863f07cc34385711cc50aa63ea87d30f9a30343c84231915a224442188710fb620940a183670ba2143c206853303e615a4154410b85a611a467082df17b621e411841078216041c3c7423199ee235a083c10b020e224c2078463108a00d42478ef70f92023c493415b8cb21aca07bce1d01ed042e01a848f02160fb40ad831f07ea0fec1fe837901ee0c743b787690f1a1d7c2148a81158e2d4c4b3895d062e31641188b150a3e1dfa1bcc035091e042c18f83ed080a1dbc3b487610f1a10a4728860b0e923484771431f806a042c1f683fb07fa123c14d8ee3063e31642798036863f00d42478dcd07da101422886b282e330a45ea415b806a042c0838773091e0fb41fa83fb07fa0a6c0ad855b02e20c0c54582df0282205a0b8c5510aaa156c5eb815106f234247298ca082b7))))) (q (q (q (ReplayFast.packedGroup 6 0x1b241bf8cd5082e0f5405f811d0b7a17dc0cf8e63001214b44008bdd193620120cfc19f03fe06ba106c40d03e2095431182a684070db464e418d840606343f887e30f321fec2068367028618f470542038f561fac43082c9035a2b720fac2571aae019a0f2c7b303ca1d8a0f9c0090c9a105a0d5c585096e104a0d0c2970b4105c655980571811058e1a4834d16bd053642488290fd2211c38187a8822735cc696410b887a2b2a000c0010341041e000838281d7000425240a3800213d2050c00102250236000845280ff0004083406d800205c2033c0010215015e0008ae280ab000426f405380022702028c0010535011e0008f18808b0004603404380023042020c001118900660008858802f00043304015800201b2009cb43090a2cfa007c31f0fbd0006029805100aa015c0078019002e01440008053033600545ff8457002500660298051002e066c10a401381fe1b6c00a8013118e01140a64017803201040218a190032005a022c6db0082010c463883905561db200cc001002a004c248807f0032053c36d804100860cb41758b1e8033000424b8491092a11dc1448a3d0e0d0006028804700263b440008f4d008a07d40338c01093a006402b807f063a1be4387404580023d3402980510082010c0cd803700fe01146e6808c8003014402b80010142101c02986db03363b44075818f0e32028c38440a180ce0282051ced1008e0054009804100862d84288841d132205fc0c28a79192a0a3a050c057000201440518403008e010c00a801300821bf4383871b0a220f644ca80a102fe06143738a7d1e0630da051c013002a2eac0a7826480cf3b4419440458086010427c4011892a126c5bf40018356058c02380450082010c0f982ef05e2004424a8491092e019c00380a3016e2dd45bd8b69148e0ebc000401182c606ac008849f008e01046178ed30e1900460f981630db60bac0d580110406127459c82cf05121b7a101c04703560104617804700823b4c194870683e709b40d5804700821bac38f81f3185e1c3405082830e5907ce0b186db04da1bac0d58011008a0104248868105ee086c16786e48357058c02980510335058e10a8017802e2ffa075c04700862aec50b8ac71586306a00bc0171801023636d80150026053402080430f7619144698163055634da00bc22f04290046008873905a62fda008c0110dc200442a083710dd2005c36d80510026025c37b82c303e600540208043029a050416e82a50c421804302808d0dfe2fcc38580a1043a255445d895704060bac4a9895104e21b8c499408d8db601440098097008a0104047820d1176085c47140178db6014400980970dee0b0c3678053008e005400b804100aa040416c86ed036609540a6867d1202050416e8189033629b415181ab11ce25545348a670906127424880eb011a080c05083e316c62c22008c371002a004c744814d0dca1bec37586f50e6a1b6c161805300a2010402182a50786066c008803687871884605861f04aa148400b80190e5a1c5c2578e6f09de1cac3918e9b1bd90dc6171826c8653011c02182e796fa3b2c5b5428f808e010c59e8a31083a2d0a144c04700863822141c04700820ca2137c1ef0d2d09b602280410e4d0996020804300ce29240bf8a8a845f115c0208ed6842b0104279420798a6168a0f2ceb1084d073e2c48e38838f026c54541c586e637ac29d8dbf18550686248838282fb25944b5894282cf14fc6224165955e28dc53b415581921ada094ce531ced044e290837081c32954537816502ce26c447681251a2a00da033c05300ae0154028800f01c225b44618053002a005c02a8129020224ec0b186d300ce2604133811280cf019c4be8043129e0b9c0bd898a8253019c14b897c81c3230c033897d008a0054070893b18fa09bc136896f1302081c17c82ef000e08cc10a86dc81c3019c4be804505ea0be41778981000e08cc0b482150da1019e02289730086253c08a81cd01c2019c03f893b1ad625d2033c01700aa096c0338113836625ba033c25b00cd0386021894f008e264c20e8ed11335019e02980151a9100361a481230b7d001e0898007152e019c511800d01c2357452f818116060bbc57d81151622032401d867705d61adc77e8d15013e2bfc4e78b0d121a2c2c61682631ac600ac4fe807306921754589886f0b9a26dc6c48b05023309d46924113800e2a5c03380e11aba032400686b71a2a14d2070cb11161e00346d240a987860cd204fc3bf1309019e093800d0336019c1758b031dfe297c064818312f5019e77f8a5f1dc2273c0c48aff013e187457d80e10bae1864033409f85020bf204ac34904c9019e08d82bb051a098c17e8067052101d61af8f1e804f17cc147843a801b146454b80078312009c4ff8b971622001c68a8c3503822c3a003cb0f0312009c5cb8119004e288c0c489ff172e2c440e089cf01be322461e8aff08ae02a40948dd51616027c040855102e600ec08988b7116a0684589856502fa304c2e085c31d0a172c2ea800704b6099c56a81e5001a05540d9400d84b600341ee85430a8e025404980750596199c0dd8cbf174e224a0d0c027144606244ff8b97162207044e780df191230f457f80a91baa2c2c0d081c5161a3a5446c825b04ce349456a41c5826e123422341c188ae19ca0d0c0a90312) (ReplayFast.packedGroup 6 0x2ac551825d022e34fc0928026841f09245948d7314e20d4c55181751a22083c4c0424995460924134cd7314e205dc1438b228493049459a833f154600fc12e8117004e03e66908a7102ee09a2013c9e1166a009c72c80f902432c5c0e9824881f32cd44f0802b1dda2a8a013caa3005604846098b17154604840ca802701f109261248ade84d309f45914265966e019c3b2425d818602ec05a8b2f1236353c4c04117824a09ac3ef88d701ce219a055c34904460ee4597404f822e10745938b3b068200a401d825d15fe099418d86310c56189c2f783090656130c26983ad15e602ac027426580762cec593841d022e097457f8425068200a413285ef0cb610e473084d70b6602ec17c8aa284cb097457f834100520c2419584c3099a133c1d68af3170a02ae05580b3130109761a08029017a07642de85b3170a18b42f7831b099a0c2212bc0b51a2a2602124cb17039a076c5798f37167508be01f8d3f174a2ca2111c33f068a2ca41858b2681c7038c11782f9162d038e0f180e301ca367c1128223065908be14682751a7908764bb8cf283cf0d6c13981e71b39086e24d8efc842f25c42358de7077e0e54309420f80463592105c91d117e21740c188eb02d226ba101c20b0d46380a03fc07f0f1e1da42a087611732143c27d8c8080ff1e3403f820306f6150410b85ad041e00045bb42178ec20d9429882030eca085c2a586750ed23ac424342178eca08563bf8d1b0ed101fe3c6820306f6150403f83ff042901fe03f85a706f61504000821704062dda10bcd411ab2019a10ac76515fa30c203fc7610a62080c16982d70d1e1e3410a873b0e9601fc3a9421586ca14c428785990e8e1d443bf81f1095a17142a6420f87fe350401a420387b21d82100c527040507fe26883bd040103ce46f88c302f223fa057c77f00121dca03fc57d09aa06b433c4035893a019a004c449006a02bc0a1800901363c3a004c4b1001207540798c6f00fd03ce35780010ca101fe00481d507ea083c0578035058211240a1815100fe26bc00089b0815f00d43ac875103aa02bc004874703e20af412a88ab0ec212b432e4035806a34a43c78513015e1d440ea84b11a0a00240ff85050e8e03cc718857e83ff1e3c2068dc50d9a1d82079cd29089211bc01a8d290f1e144c0ea80af001212c4482865106ed01fe05780f11db639043f440359a52075400484b1089207fc1fa80350332065c03f80f30a0a2acc36b8d3306b6005a079c0f305e20bdc15840f387ea066403f85650756365c5eb8bd480ff2db423c403583aa002469481ff1b0a0fd425880af081a34142568449006a109410a806d00fe1f243ee8edb17ce145c0f78415109e03cc32642158ca212045fc420f84ae355c01a41ff8b26075400484b1089211bc04d865103fe355c6a889dd125507fe057844913de221c76d851309b507560ff820f015e0754457878b0a2639ac64141d5815e083c0ea81ff042a22c43ed8d1f0f8d085626a82150fba15fc3c8421589aa08543c787c90b26225210ac597081a326c36386c5181609720ffc1ff042a34a43ac4215841e07fc0578009096211240788d29104620941ef815109aa085423489af150e139c0824215904a1034632881883ab0754694844907be07fc411800903aa14a410784b108921e840d6821510160db429f850911e6209426a84e302a2296a10ac1ff015e083c41187a1042a199c70842159816153441241d5841e07fc0ea8823104e1e842bf84cb103d075610b851303aa083c0578bfb0276086c10a87a8843704ec28982cb17221c4c363836918162134262884a842b384433486c90429085e0ea820f015e22bc42787c917f604ec70888a90cce302c262421599060c9a0eac53f041e12c4057821517f60b9427181d509aa085c3e481ad04923b6c6a889c8842f13542da857f0f6907563e388b103aa15fa10ac7c5115e22b42bf84cd1149083e400820f0a1607fc3f084b1015e341400482150fd234a420686cd100908561b68c9d0f3614a44028e6d0ea1083e0ff87e110021f2c69488050f3613c440141ff815e07fc106c751081e1d1a0ffc29f089205440a380af00123a0c0ff820d01e22b6466082090f7908360ff80af053e11240a88147001208243fc818f053a200a104c469151107fe741829f089205440a382d914e104765f0866f1c520472057c4b10c061fb469488730ed2144c64181430d7e2f8405741d59cfe229a0cfc40d198504762068e3a81df36443128386801304740048587096212b42cb819f0c0610340ea87050e021e944048517035a095415e81f1041208346218eb303b207fc07782690b8e1832106c40d041907fe0f882bd035a145c20685c10b9607fc107820d96e617fa0ffcad903fe024a104c40d069a0d1c0d541ff857a01cc1b5820c83ab12c40cf8603001206bc08e87c7099a1f020d7c1ad1a4d067e258819f1a521b2a0cfc11d001234a42c9819f105a1e947368844833f14540cf840d062e2ea418a87c8833f1c5438887af10e6023c0d681431d822f44363818b0c8218042a7882f041207bc122411d80120474416875f01e21e944d6857f101234a4422411d88960024258811d1e3a21ca08ec5870ed20b340a1805880131f9428a87ed062e0d9c37786f3095a1a7c22585571a4e199c3328669099207541a686410c96)) (q (ReplayFast.packedGroup 6 0x385c145809f0d6e09d4024832d044a010460c404985f20bdc06a80270d6e09d404982f11dfa012470b809f001e01342d68c18809b31340f28b7c8093035401386b71dfa32a433b809305ee003c17c82f1051609d404f80b518ae2fdc0248e051b0601344bc804f02d224ec0c289a6816b009c06a82f901260bc417b86b704ea32a404f82c1001d027e69d8c911bdd024e09380271995012617b8ba71bbd010617b8bf707a1009e04f8041004e065c17b82f905e2041402480930e9210443a8897f0d1502ce60c80048127027c049809f00820bdc7028bd300dd027e013819705ee0bc4159809f07a2321470b409f85ee0bc41598d3b004e065c17c824f013d02ae5fb8c18813f32146f7409380820bdc03785ad05ee01040378197020a0004232815116b101be1608004809f247c0b489e48093010401382f905e23a2c1458bbb00423782020c02705ee0bc415784671d16068201fc14302822052013c2f7000a0bdc01382f1171a3bc45c68ee90f420b1c3e44027807e065c17b82f9174e009a01fc24d032e0bdc17c8041174e2f4c675803f009201bc2328d290126013c3bf409382a20414465804d0352162c27188d480df0bdc2d6804080af1e743a0404f83aa1dca026ca571005012617b804101aa086c2d6404185ee00fc6488c18807f0bdc002402784ea03fc0108de504e5008e68a8d7b0046346406482e31dea029a011cd19024a26ea00fcf5101450016002800f00922a8a007c005001e260405c80b3016e2cbc48d8aff1672125c59b84d10aa607fa007cd15000a246c05f8b2f16720efc24b86771309001600f8981001e120c0028a2902fe031c59c401f9672003c2418023166a007c19c8349013e2cba00fc00f00460134594804f165e312c59b801f1a6a3244626401f8192008c59a80051452107405589e1022200ac538801f075a345448d803f004e0d6c59d8c7100820482013c03f001e008c59a80ab13c2001451480b501be0444015803b02ba01cc07a8093060e0c4a00fc0c900462cd40028a29083a02ac4f08e6519d2323400f806f123626cc0138057012602d60e4812102660052049c02b1bb2368202bc213000a28a405589e101be0444015803b06b62cec1228aff05f20484378404f80462cd40028a29090602ac1df8c8d013e246c1ab835f1cb2013a026c00f00460014514804d1546312c6ea8092809b003c1e28483019236ac3178e651ad2246c6748a71010601341a8809e809b2cbc59b803f09b214241cd8d8c807f008c0028a29015627840888b271cb20df410e400f80462cd40558005145202d40078b39083a2ca40268107015627846d5862f007d013605a8005167201344c08a29015605fc5388da716da2a9a026c0051a0d003e00780b5000a01340868d06809b02ac4f08b371672124448780c1007d003e05a800f000a28a405589e101be00ac58b8af100462cd40028a290156278408881211cb210dc2ed865a801f008c59a8005145202ac4f080df022201341a48345069a088c5978b271676003c02b8b17021217842ee86190ba603e46198d0f086a0a4a07ccd7507260e3c55340b5966e02d43b28491167102d601182648083076417c8afe804703e40118aa30082120c0028a2901562784088802b0076341c0b9817b021a29c45918ec7000e045c609802315460014514817314e202d45978b391a0e0cf41a18b29174a2c9a011c02301f1045e0e581d715e609ec58b410d8156041e68a8a0681f30014514813f15462ce40b980c7818e29c205ac0051a0e375459c40ab8156001451480b514e203e4064817f130103e659b80ab1b022ce2071c49d18a90376096849b087d02d66ad80ab81562ce400280b501ba041c2558dd51a0d037605a8b39018f2cdc060cd9908ae32e205aca71154600140b98a2881572a8c0028a291ace024e0b98a708083030c0208b2e809302ec12b891a808302ec05a8041123626041f38ce28083030405d80b515fe246c4c08ce3018e0e341cc8228800b001459c403f936629c2011c49b166d00160028281162e045c5388023092a3be468889e10236368c594803f1aee2cbc02480411236033c6fb4049962e07340eb81d315e62bfc0718ade80830bec7a18b268047045c00280230082246c05980bf017a26045978aff18920efc24b821708be11f2011c023123601060028049166d008e1408b17166a048c08b80f914e200140938041165202ac0868125004603744f083b9165e024c10e837d164e08bc09080f4812700a458b8b35024639641178ba5024236344c085bd06f6373a020c11714e201cc0148281162e2cd409180f9000a00fc19f80410632170c2df85cb0baa19b4049837b023e04944f08e590e3a1a0c59b8adf04b6124431481b71a7a3ac459d84b115e6130c26e411f85022c5c59a8123067e00a401f80410b86175408b8a7119e604944f04041822e29c403980f905022c5c002812703ae076c092812115fe2cec0138041165d045e59b80e708ae33bc62640f9800a04944f08a71163e26cc024c0cf1b85009e5938e590b9d001655180f9000a2cdc2418da515460014241802718962cdc53881751302085c182402784d22a8a002caa301f209245948aa304ba045c58b811f041e2cd4055826d078a2e941978c8d024a2c9c72c8b2f1236009c024800484db0924594820f166a) (q (ReplayFast.packedGroup 6 0x426081810d011e0b0c0f880c30286200c3f9825508ca226c79382c30212218a0a1c2c302c5040e0f880c30eba20cc41682c3020620ec0a181631005050e0788e1a82071d7435c868f1006119412a80f11aaa226a061c44901861ae4292868f08da200c00081f502a6040c3ae81431059040e0f886b9100609545d382bb02063cac3b3410383e214941c3810303fa1884296823d0ffe0f542a28a0b1159054e06186b90d1e112423681f50002200c29287ad0e86050e0a2837901df03c44d840c382ca03bc3a1814501860b5c25187a3089e2d5a061c165028603bc3a1880304aa030c324819f1e6a1e8a077c16503e203bc3ae877d035e200c16b815281df07c40b2840d02d2200c56c80ef107505a60a1816282cb050c3b3886310561eb4084816385ae0012084c1091005050e0b181430ece0b0c3d641638efa0b0c3df41438576050c0f882bd0586200c3ae81539d1222b40a6c1f301d2119a0a1c7430f46087c71241399a521d5a03ac233183e01d478241338036363a094ce7304ed04160078006820311ec1f6848081cf3ac420c40e383da0862050c03b0056313a041c0a1052e1d4414c82ef05ea04cc041800501662e9c08281bb01c5020e0028299052e2e540418f3b01c727941338ae081430a5c17a800f026600140508d29016d02860028297053210443a480e31832001414b875105322e9c08284e3014227d413381bb15d1038e021853d141602ca070c3e902c9033e72e83a3024d022e0a180e080af04cc02b406f88ee2eaa02bc06f16da015c007817105de01bc17a82b102a202cc17a8ba717ca041c358405780de3a3c17a805701360004553405780ae01bc17a808b02a22f9405940ab81e21e6a045c0ab011601bc74782f51a522e541e98005055a2a9c0718ed280af02ac045806f1d1e0bd400786b118aa0f2c02b8005020204a202bc0e700ad02ae05580d700de3a3c17a800f019e04e4073c00501ce306209cc0cf05ea015e02b8004819f0bd40678005025334a43e140cf85ea033c05580d70332022c0378e8f001e2f145ca8507079e0014080c10101cf2e9c1d480e682030c941ed82ac819f02ac0cc809a81570a640378e8f02760bd4007819b002a36b41a78bad06a2033c6b78a1d0156045c69480571649033e74782f50252039c3e18ba717a62f940dd818c81570bd40c483a3143a1f0c592886b0fd61eac647882c811701bc17a8d35019236e40cd8c9102a2316c059406f8116033c05582f505de0ad403740ab8116243c17a808b17a633aa045c2f5000a0bd466e80ab1a060bd404582ef0202038c105410185ea337460c8ba700ae003c09c408b85ea337414c800f0192066c094810118322e9c5e981050116010c29e8a0a81173064007818900ae138c44088d501c6022c3c141018192066c09482f519ba003c0538ce9003604040a68dc11831053614c804719ba0b045d380570273138c440412985ea001207fc151172636e207dc6a9107e22b2073ca7f02d227aa050c7790ef622b2041cbb10565014e098800f19ee00de0928a18802f09341278053002e0ba417980370262049452880fe806f020c01b800f1cad020e1288097002e0ba4127805300360074179824d1a2237ba00bc053006e093c00782350262005c022835906c2140c04180271c09020e029800f006e020c11a4053806e093c128800f014206c4255855907ea0fec6ee85530086039c029814d01f6054c127800f014206c401b84ab008615641fa8ddd0aa6039c0a680fb05a239dc6bd40e7801e08d446382f30272039c044812882a70bfc36188fa829b003c05081b1006e12ac1fa8ddd1aa235ea050c03716fd020e6b388fa806f003c0a6824d04a200dc092815a806f00dc007824d029a374c6e8808305d2235a041c00f114100de007814d010600dc092800f029a020c25c82e904d5020e0a9824d04a2029c356801d0036020c29d80a108ea2ebc2374153801e0534126825100ce054c174816302da00dc03c80a7123219f20b6c251024a34446cd8b6282c7054c174800f00ce05346e98d6711a5054e007806700da12640a6824d049e054c6e98d731ba2359c46982f302ba05b41688edb0c8905761698ee682a712e41e483c10d59053600081b08027004c55541279e7e20b2090c0670955047e06280bd1249047603684a680bb07c416281470ad6017415386690ada1b247624055832e066400780550ac9045e086882d18be34a474b885a821b0dec73e808b0312043404581891cae022c0c48d7b1cfa3542086c87907c904260f880b50b7620ba045c109159a043404581168237125c04d41179cfa309a086cacd1cfa3a3c084808b021a0b4c553410d9cfa2b34747810901162a9c566800f0d1e39f41bd81511c3a0c8c084808f01160aec175810d0b5213fc22e8d0b0372054409d837b08ee36e411b814d0f42061c3c8410d8d1e0dec70e83230cee0dec72f8dc91e7d04261bd85ed1599041e032806301ae035475240f99a46392c2b240f591de2d5419d8b6481670b640594085815a14ec04240df88b6394a063c0df02a5030e0a2811c817f0bb41fe40b78b262412020c3c7008102d615e8450813f0cfc0b14035893200d2049c2fd001e0bfa027c0c30641013605e84e080930afc2f1404181962932013c5230741003e17b800f004e035417c82f10126) (ReplayFast.packedGroup 6 0x244394169801222720b2c0090f1d058e00488b082bb00243ee4153801222120a6c0091151051e004884e828b00244224143801222ba09ec0090f9104e600482d8824f00244024117801211d2088c00908e102f605e8c16821b2fb415c407786960d3403b4109953e115c4ed410387920494081846719ba041e0048c1882072c845378177154103c600484728173262c05c8b4081df397409340e798f2326415c40dd9baa36e4255402380462a92061c51d04dd02d604d8b4a811f095415e81f1011e3432031c06b00c6100a057cdfb0b622db44708120815708ec22e408f83020a9a045cbed17a9009614b802480fb1dd4567403f836a069449b402b805604441214031801211ba012c2e3012500861468420801334a4004802100621d643a887690ede102c01287470a4a0aa43bf4025804200943bb87691a521d64018875104aa00242d585a90e8e0aec23281f10ee60f7c5e3402580421da4012803f0012143c1ee869d0f0900fe010878b0062008400480250ea21da401f80af0efe01f47588747062e14540d681ab08161dba03ec4651cbd00fe69480210eb20094018875104aa16643b485210b4a002434787850e8e12bc28e81f1007e00d423284bf0ee61d241b3840d0d2500fe012802100120dec6948785095e1a3c3ac80310ea209542cc87690a4216943bb846d1d621dbc20581cf0b8e190c32483b108261d84188853b06e637d446781a30a1100c60108e890f160b5c233803f0a4a002401080310eca0f74074802501ce1da201fc03100421d940048215004900c616b8021001234a476f8ba70e8e1dcc3ac87690efe07c40a64021806200240868465004234a41f74021804200243d98001021900c63d9802180120dec24180311d12026c08680211dee10f467586ba8043002401884831d12026c00b852106f634a4012803f004219dc654807d020e3a94200853b09d2157a03ec00906f634a407b8677063a32a42908e891bda091c6fa8d0b1e7601f47a9846080fb035c684837310ed0086241809b01ee0dec03e8ded0042342c4ea407d8906026c3018eb1087a063c21988f91372023c055403180621f1401880091a5200941ee807d09061e843d7879b1d063ac4078818f028205ac06e848a80fb002401282d70946346c3d7403180fa00241ee8025011e0434241837b1a5200fc04582bb05ae169c04380c303e200c43f686030ade02d2018c3dd09063ac40c78141091600c406ec5e50ce1030e40787e101e23c946ab843281172e9c00282c3103a346c407407d8012023c6948823058607c4436808b05ae1ae414b827300fa227a045c801028205ba01fc37b08da0432004c03f018620dc4168009107a14940458cc9174e1f9415d87a504aa3ca43af40c3807e20b4004883d0a4a022c5d38cc90b521d7c3f2846503ea03c40ae8e35136900fe004808b01861124694803f08d21a3c3bf814502a2082201fc08b018600fc06e820d0ed10376694844902a238d40e3403f889234a416b80dd0ed21ebc0a282c30f66054401f40dd85ae0094758840d0af6112471a846701d210543248be10899030e0618c5f0ee5030e0618c6f0f66347462f8e830f7207c439487f48187317c42d408b801234a440e88090116317c40b408b98de1ae469484490eb205441ef80251032026c0c78a55027e203c7588a80801334a4004880918de34a462f88170eb2009440c8f09101d0026694802501163a24061800918de1ecc07780170136317c71a815110b61fd45428eb101e2063c54089b114aa0d7406e40ef9d12002429083d70ee5030e3af808b1d1205043f2882d01e214e43d2408b804a030c3af884101de1f940a0808b0f4903be0618841004a0b5c07788351dbe20b414b82731d62069c30340ef85ae030c420850b004a13543af8579105a1e9414b82730586024c0d382db096a38ac33d40c3804a030c3c580ef05ae317c5e9888f10da3c243d940ef8012317c44740c39a52317c061800905ae2f4c3d9847b087a0e7c71a81511501030e01284d509621dcc3dc82c301860b5c233829704e604940d382030e9a0b8c3ea40c38fea38d4045c2550a9a07c415e8ba2807f10f41cf8a6a80630b0c2724025804a3474694803101862f4c3c6809b007e05444488803011603bc537805704c6298a077c08b1aae26c2061c031004a34a468e88030576030c3ab8771028e1d0c3ab81f104aa1dc47278766818700c40128d291a3a00fc0a880c308d2071a061c0251a5200c468e8151007e200c08b80f1135e008c5d08d57119900c662f8025818604e469480250186201c0868465102a0d9c406803f1c1a199c32080310d721e7c390881a806320340868465007e0544000880303ea03ba012c0c3004a1124694846d0eae04344034025804a1e3401888030592226c0618103101a201c078818f027a179c3258ced1021040e16980048063226c06182d71d121ae445685eb101a201c40d808f07ba0c5c1c0863f0c66113c65e40258f6e1e8c3d680c30f3e0b4c5d387bf062e1d0c081803104620b54012845716b500c6401809b01e22f7c15b80311aa2234c78389e6820704343d140c38f8e1e34081851d01860b0c047810d02121ae4401814310b611940a080b51aa6226a0a1c80304aa0b0c0f8829f01e205bc2c48611007e069c2328bcd1bea026c1ad80f70639)))) (q (q (ReplayFast.packedGroup 6 0x33643e2404990461e2c02988011966050c44c81410092062403682c70272378c00b4053915a21fc0a188230f160a5c12d82c708161cbc3988581085239a453086c70d8a1804325867f1772104c2c880e901da0d1c0ed87c504ee35b428d81f10d4d005e00b8304807b000472b4017801a024a009c013002e0934128800d001e074c047803d024207540568dd1078a034c5ea403d802e003c006824d0026074c047824f047a15642a980430202072406f8bda80270034126800f0016004c17f80531bce038469080be80271ecc0058017049a1d24006800f087a017c0818acb002600c420885eb0079017e02f8031001a003c08b84570a46076202fc43d0f66003c02f4053801a074a022c2bb0ede1dcc2b3875e807b02dc08440379422193c5078685127d00765f78001056d0036143807b03c60b8c00e8173001a014c50f81cd007a003c50d81e511be02ec014822d006e253c02285bd182617246d8837b090628643598da9148d011600682e300f60ba4176800f010a28fc6e58a4b008a0d345214045810a28fc0f1804500e209d479d408586960d0c5258a3903ce3492038c1e301b2372c12980711496154c1c48347147101c635981e304a6046451f83b5196900760658253014e021400e81f880a701ec1718e8a801b0b8c03d8e8b02e600340e6800f128205cc00681cd05c6076c57c807b03c6032c12981eb010900360078173045a01ec0638b8704b60a4430c8de5003a0bb417489e900e200ec17181e503c600dc0bc80b104a6029c029810706aa03cc4cd85590052003435240b1801e02c406580d917d6061c50c40c780e200ec17181e5001e05cc116807b03c600dc1748005033a225c78a8253127a02c406c80c702f203cc50c86a5036a00a40df8195030f359c0c341bf845a17cc2fa8a4f1b5e268c25d898e833b147c083c07100760b8c0f2800f02e608b401b82e9000a031c0ce8355020e2fac0bc80f3036a00a40298d6d1336061c1a68dcb1345041e174800504b60b7c083419d84a20212038c2e303ca003c0b9822d00f6078c03880cb04a607cc0ce851f01090676065800f170e2ae46f2825b151e00740ce81bf052101c6007807b02e607cc00788ff00520d540fa8ac512da01c401d807b006e05cc1748005018e26fc0fe8ad103fe0cf41a18abd156e0c2c67a41ff805216f46b685c904b636246928ab683fb003c56288ff06aa00a40b982ed09920d2c14a805318ed07d601d803702e60ba400282ed001e372c56881db018e26fc0298ac918ee0d3414a411986720d241a58343002a290c4d18a39026204620f2c00f03ca374c50c41f3839a3a2c54740c18d761eca03dc2e9000a0b7c1578106806f0ba4007807b04d6272c0f2803680f701ec174800f018200045ae87df05be30ea060c2df001e0ba403d80eb02a2359c46b87df08c63aa203dcec705d2003c03d88d70fbe03040f982df01a107ce00786b280f70b7c09280e51d8e0ba4002800f00f6054456984570d650796113807882e70bb400781e5144a2a6c66281731d8e29920f2c2ed05d2001416f812504ea041a0dac27f137d0696049800b0605061e0d2896c82ab061c5bf401b82aa356c2fc801b1a5a39920d6c56501f5010606489e3014d002e0f282d100160ba400782bb010e1e343a881650e8e06b428d86c703e6010427e850117aa25246e8878b036a1e120f9c0e11b4a3d020f2c00b010e023a0ecc0e10083010430a41d594e635cc070400b85d2002c0e9c00f061e2524450400b83a61ecc174800f03aa35cc6428b7f0d76018465389a511420db41ca800b1b7d0756174800f061d074e174800f00f906060c08a48827f004409f40d7969626840c28a4881ab035c06a41cf802e36542b2419f833e1eca026c03b0052045402640d581aa03244d541cb861e294c0008f328393001c6de80e0838f08ec5f141bd8126020c18041bb849602940b341b980622dfa0d2c99b090a265a047c08f0edd03de6bd8f331e01028607b8d9502ad023e3a38165034a02843c5878d0aee31cc362808f0a3e1e043b4408f8e8e05940d280090f1a15dc63986bf0cde1b1433f825b0eb207c428d808f054215cc12c87691bfe1a842148e710e49023e04780a10f1605943c684110e9236143af81b79dba0fca050c74702ca06943c6857718e61b1433f85410db21b543ac859917321e142c6858f0a5e116431c842f085a073420d824104aa35b2047c1e50eca1d640b28747034a1e343b4851b1cce0fe4205861b0d8a1afc10387250326064432a866f06961e1422084d3011e02820dac68d0d22131c70781bd047a1cca0d8c5410fb608fc3c68163059e06c40da8001000a001c007889705d206dc5398dd114a506de6428f32836b1e340b182cf0fb608fc0028007001e0ba47a5830e83631e340b182cf0fb608fc2a0889b000a001c0438239001e3c5444b83d5088a1aea04fc5eb013501de2608077013e2dba0d7cb1912fa061451241ad9722333439e41ab948a2d9c5bc417f951629240bf89a08123081403980908047049401141a99a3233ac51541a7824a3462041c05701050116098804481670d8409b80148013002405941a580123bc20d1c0091dd502de00480b6834300242c9419f801210c20cdc0090e890636004852a830f002474f417780123b6a0bac009094105be00488a282db) (ReplayFast.packedGroup 6 0x8243a4408b80ba014c35f8be10d8e02dc0048045017e00843b9808b0e9204640fb82e106c61a6415c408b804200c434687470a361dcc02280130a6e07bc06186570ebe1d840e98bbd021101762f5874700421dcc02e87588043022c03f878d008a004c3b481171d6200843b081d309921e341fc851b0e8d0086045807f0f1a1da475885770b2a0eb4047876f087a102c3a38021197611fc3a8825f0d89022e02280130db21b543b7878d0e8e15dc28d808b0eca10ac1fc8cbb09921b14364867f0b7216442448487031206440c983d50696293c0f58647021611fc0fc83ad017e06dc1f0408b811e1dbc0018761003e01143c68769081610a4052801d011a022a052c04500be132420f878480ff000400f4045811e0594286876f008a1d942f5878d016e10ac002820714c2002c2a48006808b023c16f804500fe02bc05281b5033a033404981e9008e24f4068c1d50241033602280d10576029411e816508b21e12052c045014902be022800f014b02940034045811e324403f808f195e1d4400181650f1a1d1c2c18391008a08043bf407f84321d4403f81650f1a1d843af8747072203343bf801f06de118c2938e9b015e01ac1d340a5814a1d22068c1b10e8503360cd87731c0e1da2056c5b11a02003c5e440a5847e1d1a046c00100d612ac047808d000e35cc00681d51ba208841fb81c6814312ac6c9807a811b0004035823d00de12ac047823d074901be50e807a80d701ac6ea849700023d0476a806f04fa005a037c2ab011d01ae24b800100d637ec72b406b9baa000409284971da901a672b812514e501960688ecc80a3014406e406380260c0a02dc00311c202b200ac01f0002008c00184ab0406018c1af8015019a3b546428bb68047007c0018497092a124400e80231b72356c77f84bd00b603bc1988e091d8620c41558aa700fd016e01184bd1ab6007400f8491092a125c077800f1c3a0c741ad8a1c8047007c248808b011e008c0d4401d80b6007c2488065021a0bac00e406580b6007c24b8491011e06a46d9800f03c5016e00f8495092e12446ad84bd0026015407c80ee803f016c032800900e6007c14b82eb1ab609d2032c05b0012096c00f80731c3a3bfc0018db9175612f414b828b066e00e46ad8277020a07740d780a303ae0e7419c82910c2e2f6448f88c3030a237a02dc5eb00e6007c77f80031b720b7c02d849d01c1016e00f80731dfe000c6dc800f05be04fc041805b00722db4747828b1a7a00b40cc8197000e06bc08f81d7073a06b431d80f515ce35b202dc003066a06b200fc0730006007c202808d00a32384636401f8d6601cc6b980ea8007000c01a8b928007028400f8113033234b40078d3508ee01bc1b9805b0006041c058883e803f14fc0508d2d06e611dc00f806500d201ac1f58ecf00062eb4046800f107d007e5c98d2d08ee00d42ba80a505c6014406a8eff003d03560338d7300f902860818195010a34b423b81c50a0202fc091808d1a6a0354007807b1a8e37e417080a08247065404284770246350c09a84a68247040c69688e10cb202140ca81c5017e23440ed822708ee126c6a2807c817b054410b409187760d444c2407381220b7c0488073024a085c10d8008812301cc0928091017a34545ac40bd83062a2a048c2171516023c020818280e72a2c0c08b4b042e0bac002817f042e0bbc58e8217001e001c0aa8123042e2ecc54581d7043a00a40398161040a024405e821306920cfc674842316ed087668a892e82ab085c0aa801116f901065fd804084370bac23342198bd6023a10bcd87050e0c3a10acc4903c506960d2800d02b103ce1c580f2842306941088e5b034908460c18eff151505f6107879682b72ec47478158822711dc075811311c2056a038c17d04f21524038420f98ea3d52070cb47133a061452240a7810231e407080a683072d2c0c189a081330264755420d82821d7a0e3c28b044a29ca0aec13d047e0572010c57705a232ec362864b0cfe105401085908157045c05541438026032c0a14049838e01220e7c1cf0091035606a8048804f009c02440638a82018a0b8c171009103ee2a080fa80eb01d402440f981f2012202ac0550091082e723804880bf017c02441c5838a0122104c4550091080e2a08e428027004c02441ff9d6a01220efc1df009107f6472804882bf057c02441f986ea01220facab3009107ce2a08b8283e3150410841eb8ac201220f3c85f00910796751804883c73d4c02441db945e01220ecc35d0091074e6638048839b15046e4418d8a8206320e4c7b1009106fe2a08b88836b150444b419d8a823c520cac9c70091061e39b804882f3150443241738a82360a0a1ce81009105066c2804882332f8c02441098cbe0122083c54114b1040e6f580488087010c02441018a8233e2079c5411a2d03b62a08de881d330ac02440e187e2012206fc54109d503662aa804881a714f402440cb8a760122063c523009102fe28f80488177150420440b38a8213b2058c54109c502161f6804880f715940244071920e098202fc0131849013e0f680b28097012c0274053864e0592024c86d0f16014c0a180490b021f1476286c90b72335c43f40538286208c2f588010f8a2e44362864b100201243c58ced10fd012602485eb0f16200443f8143059a22b44b1864b0d8a)) (q (ReplayFast.packedGroup 6 0x4e58e892f14922ddc5be8349009900460088199000228746bf810107463cfc7048830801717ac00580730042026c0058bd503f6008416f81cb00e6000401080411b1e008a005c5eb05be002c01080b5002617ac16f801901062ec4010800b072e29ca00cc01305be0a2c00c8063005729cc0b9830280330b7c0058019093a2d2200cc5eb1d1e2db4007801305be0a2c69e800b003234d410981c3020a028c51a8ae1050a27945a080c5067200ec0e8802a803300b405c801880273bfc0094019827e04145708b451a7e279458c8b4103a20252009c0130b6201846424013824a008416f8bcb0017002c16d8019114217ac0098034801700c45ca8501178a002c6de801913b100c600c801305b60084043807d0042004c043801905b6228400c801300620084043800b1c2635cc06040318042004c16880190136085a00cc013003217ac01a401980160b6c0398d3501ae3bfc03940138032004c0cb8073190a004c16d8019001601cc69a80d68027006407582db003201cc009800b006603b4018403385b622847098d731ba218d40bd8aea8027006400f800b05b6004c039803d05a2056c022830301d6010c03d805f1bf600ca021c13700e6007c0f6804f0e9e010c053817d19ce036a022c2db003201cc00581971a6a321406b403d8026024c18081bd02e2324a019c02101e230e2018cf4b0605006600c800b05b60004668802101ee01ac25580d100f2308200cc49100320b6c0868eff001634d47614019892e124416d8df300420664007800b05b617ac041801915820104011c1a70659006677f8def05160784037400b85b632bc5fd8023001600c4240800100d606ec2d88033001e065c00880831d1e3bfc7a8806f0032033a019cbfb004600c4240800b19220b6c033806900ba059a018c00b17f6008c5eb8031195e0b6c019803d001e00440cc80831dfe3d4406b80a318da0fac0d680b1040205d201ec00b00622fec657806d008a374c01e404580462fec6578051007b00f4010403380422fec00981e7030e070c10a804501d60564019811c808b065c6dc8047039e07fa005cbfb00462f5c0108c91195e002c024804501a6079c0c38ec90386014c33b8057027e36e40af83330412072406c81110d5206ac4414045995e2fec648800b05b6056c010804900a6015c09f8eff008a035a029ccaf17f63244005802302b60084024805113e50126657809a8047008c0108caf05b6026c0248053114101266488049195e0084011809b001632a433b8057027e037c02c81f301f50166648813f195e008402b8bfb0046002c024815b01360b6c0dd81671bee011602c80448093008c0108caf0092031c04d80aa80470b6c00f80210002008c5fd806b000632bc00084ab01a232346104059995e008402b8677195207dc16d809b01ae01cc6dc853f00b201c410081cd061901c6059818d071206b202cc209039202fc07c40459b7214fc0fb80c91bf2011402c81b8808b36e41d68677076e02440e680f305ce0dec72e8636807b354461c4023800604346dc8022806b026c010403185b62fec022803d1dfe324409f82bb006a0084018819f09ed00d665781f700422fec02b8df31ea206cc145813f16da3a3c0078bd7032e066401a811b090200040b38bf500e22874058863b0a4e03ba038c00f0282077c077403596fe00d407881ad028202c429381be807b32bc5fd8d5117f600f40d28021195e00f404d82db17f63244022806900fd00f65fd804505b63244034805100e200f403fc07d1d9227ea01ec03d0041014668a8ce700a101c616d8bfb192201140ac80698042002c1798dd3038e395c76480011141019e657802117f60b6c69c8f3d01ca019c0a7808100d101760108d15007901460b38481041d01160b1802100e2027c022805100e2017416d808500fe043403580d0810b00840428ce9070a000c0438cb0810b01e401080850006039a042c087021e2d740e089ca80e3014402282db004201cc0388dd100f234d41e6815b13e501c616d88a100bb003c0ae800680a30b6c028807300ba228477f80d680bb0114028801f00e632bc0fb82db0042014c02b800f0cee36e40648efd012614fc6fc805901760e2c5bf405982ae07c40d640539a2a007c0398caf004206945d889f280a332bc16d802101360004001810d0296014468a8e6518da018407e4051804232bc04d82db0002043403581490112052c022802300a2025c62880611b6a05e4038405185b60084657809b00460004620810c80470004086806b033202b4011404585b6008402281f7195e079c029809b0002000c028810c80a7008409e81e5028a049c0d0801f00e605a409d84e50bd2302c3208b9d028e389c05f816f1cde0532022c2db004217ac02281a1024e007c03981690276063c0bb816d02d6179c325896302a501162f580130042026c0008003021a039c0a5806b008a363c0508b80808b008404d80010416008c034402182ca1e143c680530efe00843b286bd0ed100863a380530efe3b742bf87510a361e342bb80210ee6011400980590e9207bc02e8761010a050c0fa875f0d2e1b1c76284a90eb101760298edd00421dcc1d9876e80b301143c6857700421dcc1068caf0eb2068c71a805880a71d1c25780210ee6011400980bf00ba002402986c7011603a43b083690966) (q (ReplayFast.packedGroup 4 0x1400381790025002e00080190bd6008a000c0190bd600240018467025a0abc0cc80150002125c097800d0022002c0fe801c802330ec04c400d803217ac00a8003004a04bc0008151001a01e4552400d803217ac0048015052e000c09784970002003c233812d055e01bc071800b00aa00fa005c497001e0042004c003052e005a001c00b0012000c63f87b280170024001801f001602f2004c00300120b440068015803e0fba006c00905a20bd417580030cee01cc0a88e1d04220a2c06b8db91a6a006c11583331c4e04a40ab8527039a02fa004c00b0271000e0438003001a0bac00089bb177604cc0d34003801a0bd409f82eb001e2db40058009189a054470e8d0b04b6021c77f81970332125c07f800305160cdc00a807b00ea3b9200ac039035e009c31d83a30029009e003811f15d629fc03b81150052352a006c0870002002c0048297001a018c07b806500560a2a006c08700020034255806b01ed0036043849305c600340058009052e096c000802d03b201ec0f1844311a22384095813104ee3a2c6ed8027013a057c46488c712461f9c485802f019602a463681d70062062c08a8a05006d00c601c82911ada185c0258ab0805b124c000800701ee01940a8805b0d4a15244d1836111a2037a011c0870346001200cc00b0011) (ReplayFast.packedGroup 0 0x840008019001204fc0018467024a04b462a86b712c2003c14b800b035a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20019 : (runProg 6 (evenMask 217) (s20019,get4 s20019 0) p20019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h47 h63 h64 h78 h79 h86 h91 h96 h106 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have good : Claims4 f s20019 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5414 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1087,(R Z7185 u47 47),Z1087,Z1087⟩,Z2078,Z3531⟩,⟨⟨(R u65 Z212 65),(R (R Z5814 u107 107) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u123 (R u91 Z1377 91) 123),(R Z7389 u47 47),(R u123 (R u91 Z1377 91) 123),(R u123 (R u91 Z1377 91) 123)⟩,(R (R (R Z2453 u79 79) u107 107) u127 127),Z3780⟩,⟨⟨(R Z490 u106 106),Z6796,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z7656 u46 46),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,(R u117 Z2741 117),(R (R Z4509 u63 63) u127 127)⟩,⟨⟨(R u15 Z717 15),(R (R Z7000 u64 64) u128 128),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1946 u46 46),(R (R (R Z7851 u46 46) u64 64) u128 128),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u57 Z2952 57),(R (R Z4894 u78 78) u115 115)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5582,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1158,Z7229,Z1158,Z1158⟩,(R (R Z2212 u47 47) u59 59),Z3594⟩,⟨⟨(R u15 Z301 15),(R (R (R Z5861 u63 63) u124 124) u127 127),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1469,(R Z7450 u47 47),Z1469,Z1469⟩,(R Z2501 u128 128),Z3830⟩,⟨⟨(R u4 Z564 4),Z6869,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1762 u106 106),(R Z7738 u47 47),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2781 117),(R (R Z4646 u63 63) u127 127)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1971,(R (R Z3181 u46 46) u64 64),(R (R (R Z5114 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5704 u63 63) u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1198,(R Z7284 u47 47),Z1198,Z1198⟩,(R (R (R Z2291 u106 106) u107 107) u124 124),Z3675⟩,⟨⟨(R u4 Z351 4),(R Z6728 u47 47),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1507,(R Z7475 u46 46),Z1507,Z1507⟩,(R (R Z2611 u113 113) u122 122),Z3874⟩,⟨⟨(R u15 Z602 15),Z6905,(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u4 Z1828 4),(R (R Z7786 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2859,(R (R Z4764 u78 78) u86 86)⟩,⟨⟨(R Z942 u27 27),Z7085,(R Z942 u27 27),(R Z942 u27 27)⟩,Z2018,Z3353,(R (R (R (R Z5186 u63 63) u86 86) u115 115) u127 127)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5775 u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1299,Z7343,Z1299,Z1299⟩,(R (R Z2347 u105 105) u125 125),Z3733⟩,⟨⟨(R u1 Z392 1),Z6764,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1581 96),(R (R Z7538 u64 64) u128 128),(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2705,(R Z4184 u86 86)⟩,⟨⟨Z660,Z6934,Z660,Z660⟩,⟨(R u68 Z1864 68),(R Z7824 u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2908,(R (R (R Z4858 u63 63) u78 78) u127 127)⟩,⟨⟨(R u68 Z1006 68),(R (R Z7136 u64 64) u128 128),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2053,Z3428,(R (R Z5339 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5531 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1097,Z7192,Z1097,Z1097⟩,Z2082,Z3547⟩,⟨⟨(R u65 Z219 65),(R Z5825 u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u123 (R u91 Z1387 91) 123),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u123 (R u91 Z1387 91) 123),(R u123 (R u91 Z1387 91) 123)⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3786⟩,⟨⟨(R Z517 u27 27),Z6824,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u1 Z1663 1),(R Z7675 u47 47),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z4528⟩,⟨⟨Z758,Z7007,Z758,Z758⟩,Z1951,(R u57 Z2956 57),(R Z4899 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5662 u63 63) u127 127),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1165,(R (R Z7256 u64 64) u128 128),Z1165,Z1165⟩,Z2245,Z3620⟩,⟨⟨(R Z329 u79 79),(R (R (R Z5868 u63 63) u115 115) u127 127),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1473,(R Z7457 u46 46),Z1473,Z1473⟩,(R Z2505 u128 128),Z3839⟩,⟨⟨(R u68 Z580 68),(R (R Z6877 u64 64) u128 128),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1782,(R (R Z7753 u64 64) u128 128),Z1782,Z1782⟩,(R u117 Z2787 117),(R (R Z4690 u63 63) u127 127)⟩,⟨⟨Z869,Z7053,Z869,Z869⟩,Z1975,(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z5147 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z5742 u63 63) u127 127),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u96 Z1213 96),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2295,Z3707⟩,⟨⟨(R u68 Z365 68),Z6734,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1517,(R (R Z7482 u64 64) u128 128),Z1517,Z1517⟩,Z2666,Z3878⟩,⟨⟨Z644,(R Z6913 u46 46),Z644,Z644⟩,⟨(R u4 Z1836 4),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2878,(R (R (R Z4783 u63 63) u78 78) u127 127)⟩,⟨⟨Z970,Z7093,Z970,Z970⟩,Z2024,Z3373,(R (R (R Z5192 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5783 u106 106) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1313,Z7355,Z1313,Z1313⟩,Z2388,Z3739⟩,⟨⟨Z440,Z6774,Z440,Z440⟩,⟨(R u96 Z1634 96),(R (R Z7566 u64 64) u128 128),(R u96 Z1634 96),(R u96 Z1634 96)⟩,(R (R Z2716 u115 115) u124 124),Z4248⟩,⟨⟨Z669,(R Z6943 u47 47),Z669,Z669⟩,⟨(R u53 Z1885 53),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2916 57),(R (R (R (R Z4867 u63 63) u78 78) u106 106) u127 127)⟩,⟨⟨(R u68 Z1013 68),(R Z7159 u46 46),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2059,Z3455,(R (R Z5372 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5556 u107 107) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1102,Z7196,Z1102,Z1102⟩,Z2151,Z3568⟩,⟨⟨Z249,(R (R (R Z5836 u63 63) u124 124) u127 127),Z249,Z249⟩,⟨(R (R Z1415 u27 27) u32 32),Z7425,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,Z2484,Z3799⟩,⟨⟨(R u4 Z548 4),(R Z6835 u46 46),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1712,(R (R (R Z7686 u47 47) u64 64) u128 128),Z1712,Z1712⟩,(R u53 Z2757 53),(R (R (R Z4585 u63 63) u106 106) u127 127)⟩,⟨⟨(R u15 Z765 15),(R Z7019 u47 47),(R u15 Z765 15),(R u15 Z765 15)⟩,Z1962,(R (R Z3075 u59 59) u64 64),(R (R (R Z5072 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1175,(R Z7262 u47 47),Z1175,Z1175⟩,Z2254,Z3637⟩,⟨⟨Z334,(R (R (R Z5872 u63 63) u124 124) u127 127),Z334,Z334⟩,⟨(R (R Z1495 u89 89) u125 125),Z7461,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,Z2560,Z3859⟩,⟨⟨(R u68 Z587 68),(R (R Z6883 u64 64) u128 128),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1814 u115 115),(R Z7759 u46 46),(R Z1814 u115 115),(R Z1814 u115 115)⟩,(R u53 Z2809 53),(R (R Z4719 u63 63) u127 127)⟩,⟨⟨Z899,(R Z7065 u47 47),Z899,Z899⟩,(R Z1998 u47 47),(R (R Z3209 u122 122) u125 125),(R (R Z5158 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5757 u106 106) u107 107),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1228 96),Z7302,(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R Z2320 u46 46),Z3715⟩,⟨⟨(R u68 Z372 68),(R Z6744 u46 46),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1527 96),(R (R Z7488 u64 64) u128 128),(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2671,(R Z3984 u78 78)⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z6917,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u68 Z1851 68),(R (R Z7802 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2891,(R (R (R Z4798 u63 63) u78 78) u127 127)⟩,⟨⟨(R u4 Z982 4),Z7118,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2028,Z3382,(R (R Z5257 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R (R Z5787 u63 63) u106 106) u124 124) u127 127),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1331,(R (R Z7361 u64 64) u128 128),Z1331,Z1331⟩,(R Z2398 u78 78),Z3759⟩,⟨⟨Z459,(R (R Z6778 u64 64) u128 128),Z459,Z459⟩,⟨(R u96 Z1640 96),(R Z7593 u46 46),(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u53 Z2725 53),(R (R Z4310 u63 63) u127 127)⟩,⟨⟨(R Z678 u46 46),(R Z6967 u46 46),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u117 Z1909 117),(R (R Z7836 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2927 57),(R (R Z4880 u78 78) u124 124)⟩,⟨⟨(R u53 Z1032 53),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2066,Z3470,Z5393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5571 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1137,Z7200,Z1137,Z1137⟩,(R Z2162 u46 46),Z3586⟩,⟨⟨(R Z277 u86 86),(R (R Z5849 u63 63) u127 127),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z7440 u46 46),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,Z2491,Z3823⟩,⟨⟨(R u4 Z557 4),(R Z6845 u47 47),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1734,(R (R Z7704 u64 64) u128 128),Z1734,Z1734⟩,(R u53 Z2761 53),(R Z4596 u107 107)⟩,⟨⟨(R u96 Z804 96),(R Z7028 u47 47),(R u96 Z804 96),(R u96 Z804 96)⟩,Z1966,(R u57 (R u53 Z3123 53) 57),(R Z5084 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5693 u115 115),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1180,(R (R Z7271 u64 64) u128 128),Z1180,Z1180⟩,Z2266,Z3647⟩,⟨⟨(R u4 Z341 4),(R Z6677 u47 47),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1499 u89 89) u125 125),Z7468,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,Z2598,Z3863⟩,⟨⟨Z595,(R Z6898 u47 47),Z595,Z595⟩,⟨Z1818,(R (R (R Z7767 u47 47) u64 64) u128 128),Z1818,Z1818⟩,(R u53 Z2822 53),(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R Z915 u86 86),Z7077,(R Z915 u86 86),(R Z915 u86 86)⟩,Z2008,Z3337,(R (R (R Z5171 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5766 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1254 57),Z7310,(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2330,Z3722⟩,⟨⟨(R u68 Z379 68),Z6748,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1551 u78 78) u86 86),Z7522,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,Z2683,(R (R (R Z4047 u63 63) u78 78) u127 127)⟩,⟨⟨Z654,Z6927,Z654,Z654⟩,⟨(R u68 Z1859 68),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2901,(R (R (R Z4825 u63 63) u78 78) u127 127)⟩,⟨⟨(R u4 Z989 4),Z7128,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2033,Z3420,(R (R Z5309 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5803 u107 107),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1339 u89 89) u122 122),(R Z7380 u47 47),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,(R (R Z2449 u79 79) u107 107),Z3763⟩,⟨⟨Z466,Z6788,Z466,Z466⟩,⟨(R u96 Z1649 96),(R (R Z7632 u64 64) u128 128),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u53 Z2735 53),(R (R Z4418 u63 63) u127 127)⟩,⟨⟨(R u15 Z710 15),(R Z6978 u46 46),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1919,(R (R Z7843 u46 46) u47 47),Z1919,Z1919⟩,(R u57 Z2948 57),(R (R Z4889 u78 78) u115 115)⟩,⟨⟨(R u117 Z1067 117),Z7178,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2072,Z3498,(R (R Z5402 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5416 u63 63) u124 124) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1088,(R (R Z7187 u64 64) u128 128),Z1088,Z1088⟩,Z2079,Z3534⟩,⟨⟨(R u65 Z213 65),(R (R (R (R Z5815 u63 63) u107 107) u124 124) u127 127),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u91 Z1384 91),(R (R Z7391 u64 64) u128 128),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2454,Z3782⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z6798,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z7659 u64 64) u128 128),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,(R u117 Z2744 117),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨(R u15 Z719 15),Z7003,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1948 u46 46),(R (R (R Z7852 u47 47) u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 Z2953 57),(R (R (R Z4895 u78 78) u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5583 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1160,(R (R Z7237 u64 64) u128 128),Z1160,Z1160⟩,(R (R Z2215 u47 47) u59 59),Z3595⟩,⟨⟨Z304,(R (R Z5862 u63 63) u127 127),Z304,Z304⟩,⟨Z1470,(R (R Z7452 u64 64) u128 128),Z1470,Z1470⟩,Z2502,Z3832⟩,⟨⟨(R u4 Z566 4),(R Z6870 u46 46),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1763 u106 106),(R (R Z7740 u64 64) u128 128),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u117 Z2782 117),(R (R Z4648 u63 63) u127 127)⟩,⟨⟨(R u65 Z843 65),(R (R Z7036 u64 64) u128 128),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1972,(R (R Z3182 u46 46) u64 64),(R (R Z5135 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5706 u63 63) u124 124) u127 127),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1203 u32 32),(R (R Z7286 u64 64) u128 128),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R (R (R Z2292 u106 106) u107 107) u124 124),Z3683⟩,⟨⟨(R u4 Z352 4),(R (R Z6730 u64 64) u128 128),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1508,(R Z7476 u47 47),Z1508,Z1508⟩,Z2623,Z3875⟩,⟨⟨(R u15 Z603 15),Z6908,(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u4 Z1831 4),(R Z7788 u47 47),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2865,(R (R (R Z4765 u78 78) u86 86) u124 124)⟩,⟨⟨(R u91 Z948 91),Z7086,(R u91 Z948 91),(R u91 Z948 91)⟩,Z2020,Z3355,(R Z5188 u86 86)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5776 u106 106) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1300,(R Z7350 u47 47),Z1300,Z1300⟩,Z2376,Z3735⟩,⟨⟨(R u65 Z415 65),Z6766,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z7542 u46 46),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,(R (R Z2713 u115 115) u124 124),(R (R (R Z4186 u63 63) u86 86) u127 127)⟩,⟨⟨Z663,Z6937,Z663,Z663⟩,⟨Z1871,Z7825,Z1871,Z1871⟩,(R Z2909 u128 128),(R (R (R Z4859 u78 78) u106 106) u107 107)⟩,⟨⟨(R u68 Z1008 68),(R Z7141 u46 46),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2055,Z3451,Z5359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5541 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1098,Z7193,Z1098,Z1098⟩,(R u57 Z2086 57),Z3550⟩,⟨⟨Z228,(R (R Z5827 u63 63) u127 127),Z228,Z228⟩,⟨(R u91 (R Z1388 u89 89) 91),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,(R (R Z2480 u46 46) u64 64),Z3787⟩,⟨⟨(R u91 Z522 91),(R Z6825 u46 46),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u65 Z1689 65),(R (R Z7677 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2754 53),Z4548⟩,⟨⟨(R u15 Z759 15),(R (R Z7008 u64 64) u128 128),(R u15 Z759 15),(R u15 Z759 15)⟩,Z1952,Z3072,(R (R (R Z4900 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5669 u106 106) u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1167,Z7259,Z1167,Z1167⟩,Z2248,Z3632⟩,⟨⟨Z330,(R Z5869 u124 124),Z330,Z330⟩,⟨Z1476,(R Z7458 u47 47),Z1476,Z1476⟩,(R Z2506 u128 128),Z3840⟩,⟨⟨(R u68 Z581 68),(R (R Z6878 u46 46) u47 47),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1787,(R Z7755 u46 46),Z1787,Z1787⟩,(R Z2805 u86 86),(R (R Z4692 u63 63) u127 127)⟩,⟨⟨Z875,Z7057,Z875,Z875⟩,Z1976,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R Z5153 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z5746 u63 63) u115 115) u127 127),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u96 Z1216 96),(R (R Z7292 u64 64) u128 128),(R u96 Z1216 96),(R u96 Z1216 96)⟩,(R (R Z2316 u46 46) u47 47),Z3710⟩,⟨⟨(R u68 Z366 68),Z6737,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1518,(R (R Z7483 u46 46) u47 47),Z1518,Z1518⟩,Z2667,Z3879⟩,⟨⟨Z645,(R Z6914 u47 47),Z645,Z645⟩,⟨(R u4 Z1837 4),(R (R (R Z7795 u47 47) u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R Z2880 u64 64),(R Z4785 u78 78)⟩,⟨⟨(R u4 Z976 4),Z7113,(R u4 Z976 4),(R u4 Z976 4)⟩,Z2025,Z3375,(R (R Z5207 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5784 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1314,Z7357,Z1314,Z1314⟩,(R Z2395 u106 106),Z3741⟩,⟨⟨Z452,(R Z6775 u46 46),Z452,Z452⟩,⟨(R u96 Z1635 96),(R Z7574 u46 46),(R u96 Z1635 96),(R u96 Z1635 96)⟩,(R (R Z2717 u115 115) u124 124),(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R Z675 u46 46),Z6944,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u53 Z1891 53),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u57 Z2917 57),(R (R Z4869 u78 78) u107 107)⟩,⟨⟨(R u68 Z1015 68),(R (R Z7162 u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2061,Z3456,(R Z5378 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1129,Z7197,Z1129,Z1129⟩,(R Z2157 u46 46),Z3581⟩,⟨⟨Z250,(R (R Z5837 u63 63) u127 127),Z250,Z250⟩,⟨(R Z1418 u27 27),Z7428,(R Z1418 u27 27),(R Z1418 u27 27)⟩,Z2485,Z3805⟩,⟨⟨(R u4 Z551 4),(R (R Z6838 u64 64) u128 128),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1717,(R (R Z7687 u64 64) u128 128),Z1717,Z1717⟩,(R u53 Z2758 53),(R (R (R Z4586 u63 63) u106 106) u127 127)⟩,⟨⟨(R u15 Z767 15),(R (R Z7021 u64 64) u128 128),(R u15 Z767 15),(R u15 Z767 15)⟩,Z1963,(R Z3076 u59 59),(R Z5076 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5684 u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1176,Z7263,Z1176,Z1176⟩,Z2255,Z3641⟩,⟨⟨(R u4 Z335 4),Z6273,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1496 u89 89) u125 125),Z7462,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,Z2581,Z3860⟩,⟨⟨(R u68 Z589 68),Z6885,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1815 u107 107) u115 115),(R Z7760 u47 47),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,(R u53 Z2810 53),(R (R (R Z4726 u63 63) u124 124) u127 127)⟩,⟨⟨(R Z911 u86 86),Z7066,(R Z911 u86 86),(R Z911 u86 86)⟩,(R Z2003 u47 47),Z3319,(R (R Z5161 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5759 u106 106) u107 107),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1231 u86 86),(R Z7303 u46 46),(R Z1231 u86 86),(R Z1231 u86 86)⟩,(R Z2321 u47 47),Z3718⟩,⟨⟨(R u68 Z373 68),(R Z6745 u47 47),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1530 96),Z7507,(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2675,(R Z3988 u78 78)⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z6918,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u68 Z1853 68),(R Z7809 u47 47),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2895,(R Z4820 u78 78)⟩,⟨⟨(R u4 Z984 4),Z7119,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2029,Z3413,(R (R (R Z5276 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z5788 u63 63) u106 106) u127 127),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R Z1336 u89 89) u122 122),Z7365,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,(R (R Z2399 u78 78) u106 106),Z3760⟩,⟨⟨Z461,Z6781,Z461,Z461⟩,⟨(R u96 Z1643 96),(R (R Z7596 u64 64) u128 128),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u53 Z2728 53),(R (R Z4311 u63 63) u127 127)⟩,⟨⟨(R u15 Z706 15),(R (R Z6970 u64 64) u128 128),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u117 Z1911 117),(R (R Z7837 u46 46) u47 47),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2928 57),(R (R (R Z4882 u63 63) u78 78) u127 127)⟩,⟨⟨(R u53 Z1038 53),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2068,Z3471,(R Z5394 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5574 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1146,(R (R Z7201 u64 64) u128 128),Z1146,Z1146⟩,Z2191,Z3589⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R (R Z5851 u63 63) u124 124) u127 127),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R Z7443 u64 64) u128 128),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,Z2493,Z3827⟩,⟨⟨(R u4 Z560 4),(R (R Z6847 u64 64) u128 128),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1736,(R (R (R Z7729 u46 46) u64 64) u128 128),Z1736,Z1736⟩,(R u53 Z2762 53),(R Z4608 u107 107)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z7030 u64 64) u128 128),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,Z1967,Z3158,(R (R (R Z5087 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5695 u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1181,(R Z7275 u47 47),Z1181,Z1181⟩,Z2268,Z3651⟩,⟨⟨(R u4 Z345 4),Z6715,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1500,(R Z7471 u47 47),Z1500,Z1500⟩,Z2602,Z3866⟩,⟨⟨Z599,(R (R Z6900 u64 64) u128 128),Z599,Z599⟩,⟨(R u4 Z1822 4),(R (R Z7768 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2835 117),(R (R Z4754 u78 78) u86 86)⟩,⟨⟨(R Z916 u86 86),(R Z7078 u46 46),(R Z916 u86 86),(R Z916 u86 86)⟩,Z2010,Z3341,(R Z5176 u86 86)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5767 u63 63) u106 106) u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1288,Z7318,Z1288,Z1288⟩,Z2336,Z3725⟩,⟨⟨Z384,Z6749,Z384,Z384⟩,⟨Z1553,Z7526,Z1553,Z1553⟩,Z2684,(R (R (R Z4048 u63 63) u78 78) u127 127)⟩,⟨⟨Z655,(R Z6928 u46 46),Z655,Z655⟩,⟨(R u68 Z1860 68),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2904,(R Z4845 u78 78)⟩,⟨⟨(R u4 Z990 4),Z7132,(R u4 Z990 4),(R u4 Z990 4)⟩,Z2038,Z3422,(R (R (R Z5311 u63 63) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5811 u107 107) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u91 Z1372 91),Z7383,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R (R (R Z2450 u79 79) u107 107) u127 127),Z3775⟩,⟨⟨Z469,(R Z6789 u46 46),Z469,Z469⟩,⟨(R u96 Z1653 96),(R (R Z7642 u64 64) u128 128),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u53 Z2736 53),(R (R Z4420 u63 63) u127 127)⟩,⟨⟨(R u15 Z711 15),(R (R Z6981 u64 64) u128 128),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1924,(R (R (R Z7845 u46 46) u64 64) u128 128),Z1924,Z1924⟩,(R u57 Z2949 57),(R Z4890 u78 78)⟩,⟨⟨(R u117 Z1069 117),Z7179,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2073,Z3505,Z5404⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5417 u63 63) u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1090,Z7189,Z1090,Z1090⟩,Z2080,Z3540⟩,⟨⟨(R u65 Z214 65),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u123 (R u91 Z1385 91) 123),(R (R Z7392 u46 46) u47 47),(R u123 (R u91 Z1385 91) 123),(R u123 (R u91 Z1385 91) 123)⟩,Z2472,Z3783⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z6801,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z7666 u64 64) u128 128),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R u117 Z2745 117),(R (R Z4511 u63 63) u127 127)⟩,⟨⟨(R u15 Z722 15),(R Z7005 u46 46),(R u15 Z722 15),(R u15 Z722 15)⟩,(R Z1949 u46 46),(R u57 Z2954 57),(R (R (R (R Z4897 u63 63) u78 78) u115 115) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5585 u63 63) u124 124) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1161,(R (R Z7247 u64 64) u128 128),Z1161,Z1161⟩,Z2242,Z3596⟩,⟨⟨Z317,(R (R (R Z5865 u63 63) u115 115) u127 127),Z317,Z317⟩,⟨Z1471,Z7455,Z1471,Z1471⟩,(R Z2503 u128 128),Z3833⟩,⟨⟨(R u68 Z574 68),(R (R Z6873 u64 64) u128 128),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1764 u106 106),(R Z7744 u46 46),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u117 Z2784 117),(R (R Z4669 u63 63) u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z7050 u47 47),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1973,(R Z3183 u46 46),(R (R (R Z5137 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5707 u63 63) u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1207 u32 32),(R (R Z7287 u46 46) u47 47),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R (R Z2293 u107 107) u124 124),Z3686⟩,⟨⟨(R u4 Z353 4),Z6732,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1509,(R (R Z7478 u64 64) u128 128),Z1509,Z1509⟩,(R Z2634 u59 59),Z3876⟩,⟨⟨Z609,Z6910,Z609,Z609⟩,⟨(R u4 Z1833 4),(R (R Z7790 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2869,(R (R Z4766 u78 78) u86 86)⟩,⟨⟨(R u91 Z954 91),Z7090,(R u91 Z954 91),(R u91 Z954 91)⟩,Z2021,Z3357,(R (R (R Z5189 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5778 u63 63) u106 106) u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1302,(R (R Z7352 u64 64) u128 128),Z1302,Z1302⟩,Z2377,Z3737⟩,⟨⟨(R u65 Z418 65),Z6768,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1590 91),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R Z2714 u115 115) u124 124),(R (R (R Z4188 u63 63) u86 86) u127 127)⟩,⟨⟨Z664,Z6940,Z664,Z664⟩,⟨(R u53 Z1874 53),(R (R Z7826 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R Z2910 u128 128),(R (R Z4861 u78 78) u106 106)⟩,⟨⟨(R u68 Z1010 68),(R (R Z7144 u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2057,Z3452,(R (R Z5362 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5548 u106 106) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1100,Z7194,Z1100,Z1100⟩,(R u57 Z2089 57),Z3563⟩,⟨⟨Z242,(R (R (R Z5831 u63 63) u115 115) u127 127),Z242,Z242⟩,⟨Z1394,(R (R Z7397 u64 64) u128 128),Z1394,Z1394⟩,Z2481,Z3789⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R (R Z6828 u64 64) u128 128),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨(R u65 Z1692 65),(R (R Z7681 u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2755 53),(R (R Z4552 u63 63) u127 127)⟩,⟨⟨(R u15 Z760 15),Z7009,(R u15 Z760 15),(R u15 Z760 15)⟩,Z1954,(R (R Z3073 u59 59) u64 64),(R (R (R (R Z4902 u63 63) u78 78) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z5671 u63 63) u106 106) u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1169,Z7260,Z1169,Z1169⟩,Z2250,Z3633⟩,⟨⟨(R Z332 u79 79),(R (R (R Z5870 u63 63) u124 124) u127 127),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1481,Z7459,Z1481,Z1481⟩,(R u57 (R u53 Z2512 53) 57),Z3854⟩,⟨⟨(R u68 Z583 68),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1789,(R Z7756 u47 47),Z1789,Z1789⟩,Z2806,(R (R (R Z4708 u63 63) u115 115) u127 127)⟩,⟨⟨Z882,Z7058,Z882,Z882⟩,Z1977,(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z5154 u86 86) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5749 u63 63) u127 127),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u96 Z1217 96),Z7297,(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R (R Z2318 u46 46) u47 47),Z3712⟩,⟨⟨(R u68 Z367 68),Z6738,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1519,(R (R (R Z7485 u46 46) u64 64) u128 128),Z1519,Z1519⟩,Z2668,Z3881⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z6915,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u4 Z1838 4),Z7797,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R Z2881 u64 64),(R Z4792 u78 78)⟩,⟨⟨(R u4 Z978 4),(R Z7114 u46 46),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2026,Z3376,(R (R Z5234 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z5785 u63 63) u106 106) u127 127),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1326,(R Z7358 u46 46),Z1326,Z1326⟩,(R (R Z2396 u78 78) u106 106),Z3756⟩,⟨⟨Z453,(R Z6776 u47 47),Z453,Z453⟩,⟨(R u96 Z1637 96),(R (R Z7577 u64 64) u128 128),(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R Z2718 u124 124),Z4308⟩,⟨⟨(R Z676 u46 46),(R (R Z6945 u64 64) u128 128),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u117 Z1900 117),(R Z7834 u47 47),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2918 57),(R (R (R Z4873 u78 78) u107 107) u124 124)⟩,⟨⟨(R u68 Z1016 68),(R (R Z7166 u64 64) u128 128),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2064,Z3458,(R (R (R Z5381 u63 63) u106 106) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5563 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1134,(R Z7198 u46 46),Z1134,Z1134⟩,(R Z2159 u46 46),Z3583⟩,⟨⟨Z254,(R (R Z5842 u63 63) u127 127),Z254,Z254⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z7430 u46 46),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,Z2487,Z3806⟩,⟨⟨(R u4 Z554 4),Z6843,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1723,Z7688,Z1723,Z1723⟩,(R u53 Z2759 53),(R (R (R Z4587 u63 63) u106 106) u127 127)⟩,⟨⟨(R Z784 u32 32),(R Z7024 u47 47),(R Z784 u32 32),(R Z784 u32 32)⟩,Z1964,(R u57 (R u53 Z3110 53) 57),(R Z5077 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5686 u63 63) u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1177,(R (R Z7264 u64 64) u128 128),Z1177,Z1177⟩,Z2256,Z3642⟩,⟨⟨(R u4 Z339 4),(R (R Z6489 u64 64) u128 128),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1497 u125 125),Z7463,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2582,Z3861⟩,⟨⟨(R u68 Z590 68),Z6896,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1816 u107 107) u115 115),(R (R Z7762 u64 64) u128 128),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,(R u53 Z2818 53),(R (R (R Z4728 u63 63) u124 124) u127 127)⟩,⟨⟨(R Z913 u86 86),(R (R Z7067 u64 64) u128 128),(R Z913 u86 86),(R Z913 u86 86)⟩,Z2005,Z3331,(R (R (R (R Z5164 u63 63) u86 86) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R (R Z5760 u63 63) u106 106) u107 107) u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 Z1242 57),(R Z7304 u47 47),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2323,Z3719⟩,⟨⟨(R u68 Z377 68),Z6746,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1533,(R (R Z7511 u64 64) u128 128),Z1533,Z1533⟩,Z2677,(R (R (R Z4045 u63 63) u78 78) u127 127)⟩,⟨⟨(R Z651 u79 79),Z6922,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u68 Z1854 68),(R (R Z7811 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2897,(R Z4822 u78 78)⟩,⟨⟨(R u4 Z986 4),(R Z7124 u46 46),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2030,Z3417,(R (R Z5291 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R (R Z1337 u89 89) u122 122),(R Z7367 u47 47),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,(R (R Z2400 u78 78) u106 106),Z3761⟩,⟨⟨Z462,Z6783,Z462,Z462⟩,⟨(R u96 Z1644 96),(R Z7601 u46 46),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u53 Z2731 53),(R (R Z4312 u63 63) u127 127)⟩,⟨⟨(R u15 Z707 15),Z6973,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u117 Z1913 117),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R (R u57 Z2929 57) u59 59),(R Z4887 u78 78)⟩,⟨⟨(R u117 Z1062 117),(R (R Z7172 u64 64) u128 128),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2070,Z3472,(R (R Z5396 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5576 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1153,Z7220,Z1153,Z1153⟩,Z2198,Z3591⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z5852 u63 63) u127 127),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u96 Z1431 96),Z7444,(R u96 Z1431 96),(R u96 Z1431 96)⟩,Z2495,Z3828⟩,⟨⟨(R u4 Z561 4),(R Z6852 u46 46),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1760 u106 106),(R (R (R Z7731 u47 47) u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u53 Z2763 53),(R (R (R Z4618 u63 63) u107 107) u127 127)⟩,⟨⟨Z811,(R (R Z7031 u46 46) u47 47),Z811,Z811⟩,Z1968,(R (R Z3179 u46 46) u64 64),(R Z5111 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5697 u63 63) u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1182,(R Z7280 u47 47),Z1182,Z1182⟩,(R (R (R Z2289 u106 106) u107 107) u124 124),Z3671⟩,⟨⟨(R u4 Z346 4),Z6726,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1505,(R (R Z7473 u64 64) u128 128),Z1505,Z1505⟩,(R (R Z2607 u113 113) u122 122),Z3868⟩,⟨⟨(R u15 Z600 15),Z6901,(R u15 Z600 15),(R u15 Z600 15)⟩,⟨(R u4 Z1825 4),(R Z7779 u47 47),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2836 117),(R (R (R Z4758 u78 78) u86 86) u106 106)⟩,⟨⟨Z917,(R Z7079 u47 47),Z917,Z917⟩,Z2011,Z3351,(R (R (R Z5177 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5770 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1290,Z7338,Z1290,Z1290⟩,(R (R Z2342 u105 105) u125 125),Z3727⟩,⟨⟨Z387,(R Z6761 u47 47),Z387,Z387⟩,⟨(R u15 Z1567 15),(R Z7528 u47 47),(R u15 Z1567 15),(R u15 Z1567 15)⟩,Z2690,(R Z4124 u86 86)⟩,⟨⟨Z657,(R Z6929 u47 47),Z657,Z657⟩,⟨(R u68 Z1862 68),Z7818,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R Z2906 u128 128),(R (R Z4846 u78 78) u124 124)⟩,⟨⟨(R u68 Z999 68),(R Z7133 u46 46),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2044,Z3424,(R (R Z5312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5812 u107 107),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u91 Z1373 91),(R Z7385 u47 47),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R (R Z2451 u79 79) u127 127),Z3776⟩,⟨⟨(R Z487 u78 78),(R Z6790 u47 47),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R u96 Z1654 96) u128 128),Z7647,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,(R u117 Z2737 117),(R Z4480 u107 107)⟩,⟨⟨(R u15 Z713 15),(R (R Z6991 u64 64) u128 128),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1937,(R (R (R Z7847 u47 47) u64 64) u128 128),Z1937,Z1937⟩,(R u57 Z2950 57),(R (R Z4891 u78 78) u124 124)⟩,⟨⟨(R Z1070 u86 86),Z7183,(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2076,Z3527,(R (R Z5407 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5529 u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1093,Z7190,Z1093,Z1093⟩,Z2081,Z3546⟩,⟨⟨(R u65 Z218 65),(R (R Z5822 u63 63) u127 127),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u123 (R u91 Z1386 91) 123),(R Z7393 u46 46),(R u123 (R u91 Z1386 91) 123),(R u123 (R u91 Z1386 91) 123)⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3784⟩,⟨⟨Z493,Z6823,Z493,Z493⟩,⟨Z1659,(R (R Z7672 u64 64) u128 128),Z1659,Z1659⟩,(R u117 Z2751 117),(R Z4520 u107 107)⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z7006 u47 47),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,(R Z1950 u46 46),(R u57 Z2955 57),(R (R Z4898 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5586 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1163,Z7248,Z1163,Z1163⟩,Z2243,Z3613⟩,⟨⟨(R Z328 u79 79),(R (R (R (R Z5867 u63 63) u115 115) u124 124) u127 127),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1472,Z7456,Z1472,Z1472⟩,(R Z2504 u128 128),Z3837⟩,⟨⟨(R u68 Z577 68),(R Z6875 u47 47),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1765,(R (R Z7747 u64 64) u128 128),Z1765,Z1765⟩,(R u117 Z2785 117),(R (R Z4671 u63 63) u127 127)⟩,⟨⟨Z864,(R (R Z7052 u64 64) u128 128),Z864,Z864⟩,Z1974,Z3204,(R Z5146 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5716 u63 63) u106 106) u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1208 u32 32),(R (R (R Z7289 u46 46) u64 64) u128 128),(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R (R Z2294 u106 106) u124 124),Z3691⟩,⟨⟨(R u68 Z361 68),Z6733,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1510,(R Z7480 u47 47),Z1510,Z1510⟩,(R Z2635 u59 59),Z3877⟩,⟨⟨(R u15 Z615 15),Z6911,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u4 Z1834 4),(R (R Z7791 u46 46) u47 47),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2871,(R (R (R (R Z4767 u63 63) u78 78) u86 86) u127 127)⟩,⟨⟨(R Z966 u115 115),(R Z7091 u46 46),(R Z966 u115 115),(R Z966 u115 115)⟩,Z2023,Z3359,(R (R (R (R Z5191 u63 63) u86 86) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R (R Z5782 u63 63) u106 106) u115 115) u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1305,Z7353,Z1305,Z1305⟩,Z2382,Z3738⟩,⟨⟨(R u65 Z424 65),Z6769,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1633 96),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u96 Z1633 96),(R u96 Z1633 96)⟩,(R Z2715 u115 115),(R Z4220 u107 107)⟩,⟨⟨Z666,(R Z6942 u46 46),Z666,Z666⟩,⟨(R u53 Z1879 53),(R (R Z7827 u46 46) u47 47),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R Z2911 u128 128),(R (R (R Z4865 u78 78) u106 106) u124 124)⟩,⟨⟨(R u68 Z1012 68),(R Z7149 u47 47),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2058,Z3454,Z5371⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5550 u63 63) u106 106) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1101,Z7195,Z1101,Z1101⟩,(R u57 Z2095 57),Z3566⟩,⟨⟨Z248,(R (R Z5834 u63 63) u127 127),Z248,Z248⟩,⟨Z1409,(R (R Z7422 u64 64) u128 128),Z1409,Z1409⟩,Z2482,Z3791⟩,⟨⟨Z546,Z6829,Z546,Z546⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R (R Z7684 u46 46) u64 64) u128 128),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R u53 Z2756 53),(R (R Z4556 u106 106) u107 107)⟩,⟨⟨(R u15 Z762 15),(R (R Z7015 u64 64) u128 128),(R u15 Z762 15),(R u15 Z762 15)⟩,Z1961,(R (R Z3074 u59 59) u64 64),(R (R (R Z4903 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5676 u107 107),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1172,(R Z7261 u46 46),Z1172,Z1172⟩,Z2252,Z3635⟩,⟨⟨(R Z333 u79 79),(R (R Z5871 u63 63) u127 127),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1487,(R (R Z7460 u64 64) u128 128),Z1487,Z1487⟩,(R u57 (R u53 Z2518 53) 57),Z3858⟩,⟨⟨(R u68 Z586 68),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1813 u107 107),(R (R Z7758 u64 64) u128 128),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u53 Z2807 53),(R (R Z4717 u63 63) u127 127)⟩,⟨⟨Z885,(R Z7064 u46 46),Z885,Z885⟩,Z1984,(R (R Z3208 u125 125) u128 128),(R (R (R (R Z5156 u63 63) u86 86) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5752 u63 63) u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 Z1226 96),Z7298,(R u96 Z1226 96),(R u96 Z1226 96)⟩,(R (R Z2319 u46 46) u47 47),Z3713⟩,⟨⟨(R u68 Z371 68),Z6740,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1520,(R (R (R Z7487 u47 47) u64 64) u128 128),Z1520,Z1520⟩,Z2670,Z3966⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z6916 u64 64) u128 128),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u68 Z1848 68),Z7798,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R Z2883 u64 64),(R Z4795 u78 78)⟩,⟨⟨(R u4 Z980 4),(R (R Z7117 u64 64) u128 128),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2027,Z3380,Z5247⟩⟩,⟨⟨⟨Z175,(R (R Z5786 u106 106) u124 124),Z175,Z175⟩,⟨Z1328,(R Z7359 u47 47),Z1328,Z1328⟩,(R (R Z2397 u78 78) u106 106),Z3758⟩,⟨⟨Z456,Z6777,Z456,Z456⟩,⟨(R u96 Z1638 96),(R (R Z7587 u64 64) u128 128),(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u53 Z2724 53),(R (R Z4309 u63 63) u127 127)⟩,⟨⟨(R Z677 u46 46),(R (R Z6958 u64 64) u128 128),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u117 Z1905 117),Z7835,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2926 57),(R (R (R (R Z4875 u63 63) u78 78) u107 107) u127 127)⟩,⟨⟨(R u53 Z1027 53),(R (R Z7167 u46 46) u47 47),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2065,Z3462,(R Z5386 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5565 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1135,(R Z7199 u47 47),Z1135,Z1135⟩,(R Z2161 u46 46),Z3585⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R (R Z5846 u63 63) u115 115) u127 127),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z7433 u64 64) u128 128),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,Z2489,Z3809⟩,⟨⟨(R u4 Z555 4),(R Z6844 u46 46),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1729,(R (R Z7696 u64 64) u128 128),Z1729,Z1729⟩,(R u53 Z2760 53),(R (R (R Z4588 u63 63) u106 106) u127 127)⟩,⟨⟨(R u96 Z803 96),(R (R Z7026 u64 64) u128 128),(R u96 Z803 96),(R u96 Z803 96)⟩,Z1965,(R u57 (R u53 Z3122 53) 57),(R Z5081 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5692 u63 63) u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1179,Z7265,Z1179,Z1179⟩,Z2264,Z3644⟩,⟨⟨(R u4 Z340 4),(R (R Z6491 u64 64) u128 128),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R Z7467 u64 64) u128 128),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,Z2585,Z3862⟩,⟨⟨(R u68 Z592 68),(R Z6897 u46 46),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1817 u107 107) u115 115),(R (R (R Z7765 u46 46) u64 64) u128 128),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,(R u53 Z2819 53),(R (R Z4730 u63 63) u127 127)⟩,⟨⟨Z914,Z7072,Z914,Z914⟩,Z2007,Z3333,(R (R Z5169 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5765 u106 106) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1244 57),(R (R Z7306 u64 64) u128 128),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2325,Z3721⟩,⟨⟨(R u68 Z378 68),(R (R Z6747 u64 64) u128 128),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1539 96),Z7513,(R u96 Z1539 96),(R u96 Z1539 96)⟩,Z2681,(R (R (R Z4046 u63 63) u78 78) u127 127)⟩,⟨⟨Z653,Z6923,Z653,Z653⟩,⟨(R u68 Z1857 68),(R (R Z7812 u46 46) u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2898,(R (R Z4823 u78 78) u124 124)⟩,⟨⟨(R u4 Z987 4),(R (R Z7127 u64 64) u128 128),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2032,Z3418,(R (R Z5297 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R (R Z1338 u89 89) u122 122),(R (R Z7369 u64 64) u128 128),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,Z2429,Z3762⟩,⟨⟨Z464,Z6787,Z464,Z464⟩,⟨(R u96 Z1646 96),(R (R Z7604 u64 64) u128 128),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u53 Z2732 53),Z4416⟩,⟨⟨(R u15 Z708 15),Z6976,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u117 Z1914 117),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2947 57),(R (R (R Z4888 u63 63) u78 78) u127 127)⟩,⟨⟨(R u117 Z1064 117),Z7173,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2071,Z3489,Z5401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5580 u63 63) u115 115) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1156,(R (R Z7226 u64 64) u128 128),Z1156,Z1156⟩,(R (R Z2210 u47 47) u59 59),Z3593⟩,⟨⟨Z281,(R (R Z5859 u63 63) u127 127),Z281,Z281⟩,⟨Z1447,(R Z7449 u46 46),Z1447,Z1447⟩,Z2498,Z3829⟩,⟨⟨(R u4 Z563 4),(R (R Z6855 u64 64) u128 128),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1761,(R Z7737 u46 46),Z1761,Z1761⟩,(R u117 Z2780 117),(R (R (R Z4620 u63 63) u107 107) u127 127)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1970,(R Z3180 u64 64),(R (R Z5112 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5699 u115 115) u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1186,(R (R Z7282 u64 64) u128 128),Z1186,Z1186⟩,(R (R Z2290 u106 106) u107 107),Z3674⟩,⟨⟨(R u4 Z347 4),(R Z6727 u46 46),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1506,Z7474,Z1506,Z1506⟩,(R (R Z2608 u113 113) u122 122),Z3873⟩,⟨⟨(R u15 Z601 15),Z6902,(R u15 Z601 15),(R u15 Z601 15)⟩,⟨(R u4 Z1827 4),(R Z7784 u47 47),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2848 117),(R (R Z4761 u78 78) u86 86)⟩,⟨⟨(R Z938 u27 27),(R (R Z7081 u64 64) u128 128),(R Z938 u27 27),(R Z938 u27 27)⟩,Z2012,Z3352,(R (R (R Z5182 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1291,(R (R Z7342 u64 64) u128 128),Z1291,Z1291⟩,(R (R Z2346 u105 105) u125 125),Z3729⟩,⟨⟨(R u1 Z389 1),(R (R Z6763 u64 64) u128 128),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R Z7530 u64 64) u128 128),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,Z2704,(R (R Z4156 u86 86) u107 107)⟩,⟨⟨Z658,(R (R Z6931 u64 64) u128 128),Z658,Z658⟩,⟨(R u68 Z1863 68),Z7821,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R Z2907 u128 128),(R (R (R Z4848 u63 63) u78 78) u127 127)⟩,⟨⟨(R u68 Z1002 68),(R Z7134 u47 47),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2046,Z3427,Z5336⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R Z5813 u63 63) u107 107) u127 127),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u91 Z1375 91),(R (R Z7387 u64 64) u128 128),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R (R (R Z2452 u79 79) u107 107) u127 127),Z3778⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z6792 u64 64) u128 128),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z7651 u64 64) u128 128),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,(R u117 Z2740 117),Z4508⟩,⟨⟨(R u15 Z716 15),(R Z6997 u46 46),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1945 u46 46),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z2951 57),(R (R (R Z4893 u63 63) u78 78) u127 127)⟩,⟨⟨Z1082,(R Z7184 u46 46),Z1082,Z1082⟩,Z2077,Z3530,Z5413⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20019 ok20019)
