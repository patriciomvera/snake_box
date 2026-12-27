import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s31965 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 95660598853637) (lf 90117) (lf 90117)) (node (lf 15503581351) (lf 9150503889449974857772) (lf 15503581351) (lf 15503581351)) (node (lf 5167996995) (lf 1022424878559035428) (lf 5167996995) (lf 5167996995)) (node (lf 958515) (lf 140752387784730) (lf 958515) (lf 958515))) (node (node (lf 1812062219) (lf 1135019265209892940) (lf 1812062219) (lf 1812062219)) (node (lf 34637770711055) (lf 927843784262795322) (lf 34637770711055) (lf 34637770711055)) (node (lf 14832787605) (lf 140754334236734) (lf 14832787605) (lf 14832787605)) (node (lf 1711436586065756268) (lf 14899970108) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10403094675) (lf 927843783054671900) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023593) (lf 9150548944137946316878) (lf 66524816023593) (lf 66524816023593)) (node (lf 139652943757518) (lf 990888684440387596) (lf 139652943757518) (lf 139652943757518)) (lf 3195163)) (node (node (lf 4093878299) (lf 774706003769131038) (lf 4093878299) (lf 4093878299)) (node (lf 4362592305) (lf 1022424877082640398) (lf 4362592305) (lf 4362592305)) (node (lf 614443) (lf 675621311992741908) (lf 614443) (lf 614443)) (lf 3178841))) (node (node (node (lf 1597579) (lf 9060483100) (lf 1597579) (lf 1597579)) (node (lf 15637749927) (lf 837765192497971246) (lf 15637749927) (lf 15637749927)) (node (lf 12249124497688531386380) (lf 1044959919260631078) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8121131109) (lf 999900284157624368) (lf 8121131109) (lf 8121131109))) (node (node (lf 81000833945388945089052676) (lf 139646903238752) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131404458746023) (lf 1144016568389992506) (lf 131404458746023) (lf 131404458746023)) (node (lf 122610110882003) (lf 124809065988176) (lf 122610110882003) (lf 122610110882003)) (node (lf 141304358887615) (lf 1153040264614051902) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10256524826167014998022) (lf 136347495432220) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 94905178124558541550665754) (lf 9150621006130030886998) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 57731139018789) (lf 999917873928011788) (lf 57731139018789) (lf 57731139018789)) (lf 3309863)) (node (node (lf 87421577519247) (lf 918821190502973470) (lf 87421577519247) (lf 87421577519247)) (node (lf 1613893) (lf 1022421578950361108) (lf 1613893) (lf 1613893)) (node (lf 9224444023323630321834) (lf 990896381558767636) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3391845))) (node (node (node (lf 319495) (lf 837756401169678366) (lf 319495) (lf 319495)) (node (lf 11611234443) (lf 927837187193028654) (lf 11611234443) (lf 11611234443)) (node (lf 12322920481182758551566) (lf 1022421581366280248) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2023655) (lf 122060556075056) (lf 2023655) (lf 2023655))) (node (node (lf 96217938927759) (lf 1026907583170199580) (lf 96217938927759) (lf 96217938927759)) (node (lf 11215908654132681310224) (lf 1144031961552699456) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9076798002144061571270) (lf 17181728988) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3416479) (lf 140752388292696) (lf 3416479) (lf 3416479))) (node (node (lf 3825410069) (lf 1117005965339246620) (lf 3825410069) (lf 3825410069)) (node (lf 68723839311917) (lf 1144050653250650208) (lf 68723839311917) (lf 68723839311917)) (node (lf 135805324288199) (lf 6493947546356924235790) (lf 135805324288199) (lf 135805324288199)) (lf 3506491)) (node (node (lf 6509813789) (lf 86867861782558) (lf 6509813789) (lf 6509813789)) (node (lf 98530627489893313900199942) (lf 1022424877619511318) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906480301) (lf 999900282412793878) (lf 15906480301) (lf 15906480301)) (lf 3391859))) (node (node (node (lf 1253511) (lf 1026922978682372154) (lf 1253511) (lf 1253511)) (node (lf 90673421238059478307602444) (lf 9372062977818008420398) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12396576851988690042896) (lf 124809065988156) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 141303956185273) (lf 122058541875260) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 139277) (lf 1135001672419213340) (lf 139277) (lf 139277)) (node (lf 12819308711) (lf 1144052852273938496) (lf 12819308711) (lf 12819308711)) (node (lf 14564384921) (lf 666609714691473420) (lf 14564384921) (lf 14564384921)) (lf 3244303)) (node (node (lf 50031738724379) (lf 125351037239324) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 1022435872064864268) (lf 12819325103) (lf 12819325103)) (node (lf 16712016103) (lf 78070694772750) (lf 16712016103) (lf 16712016103)) (lf 3227975)) (node (node (lf 1351717) (lf 9150368781461153497132) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 1130507970409906202) (lf 7047028807) (lf 7047028807)) (node (lf 17114718383) (lf 891797393312808986) (lf 17114718383) (lf 17114718383)) (lf 3539325)))) (node (node (node (node (lf 155655) (lf 102263641554972) (lf 155655) (lf 155655)) (node (lf 3288670247) (lf 9150548925446248644652) (lf 3288670247) (lf 3288670247)) (node (lf 6107521091) (lf 124809335046180) (lf 6107521091) (lf 6107521091)) (node (lf 811091) (lf 140748494700580) (lf 811091) (lf 811091))) (node (node (lf 10403029131) (lf 117656804655190) (lf 10403029131) (lf 10403029131)) (node (lf 97318524510375) (lf 8412679170193105797178) (lf 97318524510375) (lf 97318524510375)) (node (lf 14564237461) (lf 124809335308356) (lf 14564237461) (lf 14564237461)) (node (lf 14020088513050675347516) (lf 140753058463804) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14161240211) (lf 1026922976333217820) (lf 14161240211) (lf 14161240211)) (node (lf 11511308769138242289688) (lf 1117005965339394126) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1144036915261587614) (lf 972854491232043020) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3211553)) (node (node (lf 4093878285) (lf 6862972508620426952734) (lf 4093878285) (lf 4093878285)) (node (lf 4362543153) (lf 124809334865934) (lf 4362543153) (lf 4362543153)) (node (lf 2056429) (lf 999883789603913748) (lf 2056429) (lf 2056429)) (lf 3342681))) (node (node (node (lf 7158066364012550996100) (lf 126450682527751) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 8412553062806469427246) (lf 12416589993) (lf 12416589993)) (node (lf 121509793800333) (lf 855780692867924016) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147479) (lf 120958090706992) (lf 8121147479) (lf 8121147479))) (node (node (lf 112711552835723) (lf 1135032459483644004) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781442908838841073806) (lf 9372080998813587701818) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804653084887) (lf 127558583386192) (lf 135804653084887) (lf 135804653084887)) (node (lf 9445881521099734106302) (lf 1044942872669454404) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10671562903) (lf 112156226453532) (lf 10671562903) (lf 10671562903)) (node (lf 105015911211163) (lf 125351037239386) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678058756990325784612) (lf 666610814203101198) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3457327)) (node (node (lf 122606218076303) (lf 86867861569566) (lf 122606218076303) (lf 122606218076303)) (node (lf 11953940561512800755716) (lf 1022435872601735188) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 8389501005) (lf 140752253517844) (lf 8389501005) (lf 8389501005)) (lf 3424615))) (node (node (node (lf 1368199) (lf 963857190736281630) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 9298122879135705120814) (lf 12550758563) (lf 12550758563)) (node (lf 122609439662223) (lf 124809335210040) (lf 122609439662223) (lf 122609439662223)) (node (lf 13872496543863466164312) (lf 972878680487854136) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 113811198697611) (lf 1144001175226662940) (lf 113811198697611) (lf 113811198697611)) (node (lf 11879702673) (lf 139646433181760) (lf 11879702673) (lf 11879702673)) (node (lf 9076798002144061472918) (lf 17181687907) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178761)) (node (node (lf 5973155865) (lf 117654187327516) (lf 5973155865) (lf 5973155865)) (node (lf 11658900736126696652828) (lf 1022398488668962828) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 9076870068535266394310) (lf 999883789201260558) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277117)) (node (node (lf 6510092317) (lf 1144001175227154462) (lf 6510092317) (lf 6510092317)) (node (lf 118211393167559) (lf 124809334931478) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449927727) (lf 122055857504278) (lf 7449927727) (lf 7449927727)) (lf 3408249))) (node (node (node (lf 1646725) (lf 9060433984) (lf 1646725) (lf 1646725)) (node (lf 130304007577765) (lf 963872580610555962) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107619411) (lf 15235530812) (lf 6107619411) (lf 6107619411)) (node (lf 1153058410315186360) (lf 140750642249788) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 663569) (lf 918829986595848220) (lf 663569) (lf 663569)) (node (lf 16577405095) (lf 9150548943038434689100) (lf 16577405095) (lf 16577405095)) (node (lf 1117012018962432152) (lf 8559955859918876213260) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3178773)) (node (node (lf 85231410240267290920763402) (lf 139646433230876) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200551866543) (lf 1044959917515800588) (lf 140200551866543) (lf 140200551866543)) (node (lf 15638241449) (lf 140747018305550) (lf 15638241449) (lf 15638241449)) (lf 3457357)) (node (node (lf 11611185315) (lf 837764095133827116) (lf 11611185315) (lf 11611185315)) (node (lf 5973352521) (lf 1022435873004388378) (lf 5973352521) (lf 5973352521)) (node (lf 17248919785) (lf 122056125939738) (lf 17248919785) (lf 17248919785)) (lf 3441023)))) (node (node (node (node (lf 548883) (lf 112155286536199) (lf 548883) (lf 548883)) (node (lf 3825541157) (lf 1035922479141093420) (lf 3825541157) (lf 3825541157)) (node (lf 13758980235) (lf 1022413883576811558) (lf 13758980235) (lf 13758980235)) (node (lf 2056439) (lf 1153018272770555942) (lf 2056439) (lf 2056439))) (node (node (lf 11476787339) (lf 6443188229) (lf 11476787339) (lf 11476787339)) (node (lf 97318524477583) (lf 102261024571450) (lf 97318524477583) (lf 97318524477583)) (node (lf 118761350267028) (lf 140752723673156) (lf 118761350267028) (lf 118761350267028)) (node (lf 2089087) (lf 972881979022901310) (lf 2089087) (lf 2089087))) (node (node (lf 1243006692703223812) (lf 1144016568389681180) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16711622825) (lf 9298276019115222040654) (lf 16711622825) (lf 16711622825)) (node (lf 1859683) (lf 140746884087820) (lf 1859683) (lf 1859683)) (lf 3178789)) (node (node (lf 2080595983) (lf 837756396404949022) (lf 2080595983) (lf 2080595983)) (node (lf 5033730115) (lf 140752723230734) (lf 5033730115) (lf 5033730115)) (node (lf 2056431) (lf 1153018271562596372) (lf 2056431) (lf 2056431)) (lf 3473755))) (node (node (node (lf 565253) (lf 138546786828293) (lf 565253) (lf 565253)) (node (lf 3154485291) (lf 95663551938606) (lf 3154485291) (lf 3154485291)) (node (lf 990904631520952460) (lf 124806381568048) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114800375) (lf 999903582692556848) (lf 17114800375) (lf 17114800375))) (node (node (lf 7527046280383705464964) (lf 783713199668314140) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 1144026463994478656) (lf 1450033) (lf 1450033)) (node (lf 135804250415255) (lf 124809469689944) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249067261) (lf 999917877820325958) (lf 17249067261) (lf 17249067261))) (node (node (lf 14429708439) (lf 1117004865827602460) (lf 14429708439) (lf 14429708439)) (node (lf 1126004372998013082) (lf 139646433230938) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1062977070778040484) (lf 5682272792713718054926) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3309873)) (node (node (lf 122608365592727) (lf 1134993975837982750) (lf 122608365592727) (lf 122608365592727)) (node (lf 13758963909) (lf 1044959918052671508) (lf 13758963909) (lf 13758963909)) (node (lf 2072813) (lf 693636810013884438) (lf 2072813) (lf 2072813)) (lf 3359083))) (node (node (node (lf 598023) (lf 1116979578067157022) (lf 598023) (lf 598023)) (node (lf 33538393350181) (lf 1116988373153349678) (lf 33538393350181) (lf 33538393350181)) (node (lf 1071970524325265550) (lf 140752723574840) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13872496542763149099064) (lf 999903583229427768) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 7600842263877932630150) (lf 918828887084204060) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3959840803) (lf 138546787385408) (lf 3959840803) (lf 3959840803)) (node (lf 66526963769431) (lf 140754334580840) (lf 66526963769431) (lf 66526963769431)) (lf 3293449)) (node (node (lf 12416393365) (lf 1135024762163740700) (lf 12416393365) (lf 12416393365)) (node (lf 69823350956091) (lf 1022408384273760268) (lf 69823350956091) (lf 69823350956091)) (node (lf 66527500755045) (lf 792711603769704462) (lf 66527500755045) (lf 66527500755045)) (lf 3522881)) (node (node (lf 10625756948515482959888) (lf 1134993975838244894) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 8486430125394151096454) (lf 140754333909014) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958119) (lf 999917874599100438) (lf 1958119) (lf 1958119)) (lf 3187075))) (node (node (node (lf 1384601) (lf 125353386082368) (lf 1384601) (lf 1384601)) (node (lf 8707655931444491223180) (lf 1035930175722225722) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728707) (lf 17181925436) (lf 1728707) (lf 1728707)) (node (lf 1040507) (lf 14764605500) (lf 1040507) (lf 1040507))) (node (node (lf 11879456909) (lf 95663954444316) (lf 11879456909) (lf 11879456909)) (node (lf 16577454231) (lf 1035940071327137868) (lf 16577454231) (lf 16577454231)) (node (lf 12765696388194831515674) (lf 693631313797922828) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293461)) (node (node (lf 837756402512576650) (lf 1144039658134208540) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 17114325151) (lf 1022399588314824718) (lf 17114325151) (lf 17114325151)) (node (lf 909421) (lf 1153030365788028942) (lf 909421) (lf 909421)) (lf 3244369)) (node (node (lf 15369347237) (lf 9371783753541599313964) (lf 15369347237) (lf 15369347237)) (node (lf 14564270279) (lf 1044959918455324698) (lf 14564270279) (lf 14564270279)) (node (lf 1153052362330144944) (lf 1153025968546758682) (lf 1153052362330144944) (lf 1153052362330144944)) (lf 9059926021)))) (node (node (node (node (lf 1138823) (lf 117656804573212) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 9298185928430976794668) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 1022425978204897318) (lf 1679437) (lf 1679437)) (node (lf 2056403) (lf 972868784883204134) (lf 2056403) (lf 2056403))) (node (node (lf 7453250302387237781643) (lf 126452897726560) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403519221903) (lf 1026922976333529146) (lf 131403519221903) (lf 131403519221903)) (node (lf 12618104419557713788998) (lf 124809335324742) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1720444884832075838) (lf 140750239694910) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10268876947) (lf 6040322076) (lf 10268876947) (lf 10268876947)) (node (lf 34638710399003) (lf 1117010363385905238) (lf 34638710399003) (lf 34638710399003)) (node (lf 1892579) (lf 1153025967607234572) (lf 1892579) (lf 1892579)) (lf 3309861)) (node (node (lf 4228112399) (lf 837756398552432670) (lf 4228112399) (lf 4228112399)) (node (lf 13624729795) (lf 1022407285298987028) (lf 13624729795) (lf 13624729795)) (node (lf 1859755) (lf 120956211658772) (lf 1859755) (lf 1859755)) (lf 3375457))) (node (node (node (lf 1613957) (lf 139646432673799) (lf 1613957) (lf 1613957)) (node (lf 3959808043) (lf 1135002771931004974) (lf 3959808043) (lf 3959808043)) (node (lf 1695823) (lf 1044959919931719728) (lf 1695823) (lf 1695823)) (node (lf 17114783975) (lf 120958090870832) (lf 17114783975) (lf 17114783975))) (node (node (lf 43433863667727) (lf 927828389891653660) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737416605713) (lf 117654187327552) (lf 35737416605713) (lf 35737416605713)) (node (lf 135804653068487) (lf 140754334449752) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162371) (lf 17181671504) (lf 3162371) (lf 3162371))) (node (node (lf 204823) (lf 113255738097692) (lf 204823) (lf 204823)) (node (lf 33539064438813) (lf 1117019159478976608) (lf 33539064438813) (lf 33539064438813)) (node (lf 108203214782563847118798918) (lf 675618013457858574) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359035)) (node (node (lf 999903581552459926) (lf 9371864810638310735902) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412634141899923931268) (lf 1022407285433204758) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676941) (lf 7969786155846221561878) (lf 15906676941) (lf 15906676941)) (lf 3539307))) (node (node (node (lf 335897) (lf 1116988373152940039) (lf 335897) (lf 335897)) (node (lf 90671650296583557193433100) (lf 9150620984139798331438) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 53331750412365) (lf 124807723647036) (lf 53331750412365) (lf 53331750412365)) (node (lf 136905775456473) (lf 891817184522125372) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1140973581) (lf 94564442800156) (lf 1140973581) (lf 1140973581)) (node (lf 1507492) (lf 1117019159478976576) (lf 1507492) (lf 1507492)) (node (lf 12691900403601495359512) (lf 7969633027961332547596) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3244301)) (node (node (lf 1269787) (lf 126450683035676) (lf 1269787) (lf 1269787)) (node (lf 34638576082975) (lf 1022421578413490188) (lf 34638576082975) (lf 34638576082975)) (node (lf 13282196222757367775272) (lf 1153018271159943182) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3227973)) (node (node (lf 11208532131) (lf 9371981904228622581790) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 1022418280818081818) (lf 1646665) (lf 1646665)) (node (lf 17114718439) (lf 738675005310926874) (lf 17114718439) (lf 17114718439)) (lf 3416479))) (node (node (node (lf 1138699) (lf 139646432968709) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 918836585008037946) (lf 1433647) (lf 1433647)) (node (lf 14832836819) (lf 1022435875420307518) (lf 14832836819) (lf 14832836819)) (node (lf 2089211) (lf 120960775290940) (lf 2089211) (lf 2089211))) (node (node (lf 1812111379) (lf 1135002771930857500) (lf 1812111379) (lf 1812111379)) (node (lf 135252682408086) (lf 9371981929517390020684) (lf 135252682408086) (lf 135252682408086)) (node (lf 140202699579599) (lf 1153006176397639692) (lf 140202699579599) (lf 140202699579599)) (lf 3227927)) (node (node (lf 102264984453258) (lf 1135043453861691420) (lf 102264984453258) (lf 102264984453258)) (node (lf 35738356260913) (lf 1022407284896333838) (lf 35738356260913) (lf 35738356260913)) (node (lf 909387) (lf 140752253468686) (lf 909387) (lf 909387)) (lf 3408215)) (node (node (lf 10846892702916925472774) (lf 1116987273641459756) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15638143177) (lf 1022413883442593828) (lf 15638143177) (lf 15638143177)) (node (lf 140753327947952) (lf 990910675612794906) (lf 140753327947952) (lf 140753327947952)) (lf 86863432089607))))) (node (node (node (node (node (lf 155653) (lf 95666437472284) (lf 155653) (lf 155653)) (node (lf 8486285992611741450374) (lf 9371864818334892130348) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107537483) (lf 1022425978070679588) (lf 6107537483) (lf 6107537483)) (node (lf 974947) (lf 7969741127546529169444) (lf 974947) (lf 974947))) (node (node (lf 2885902347) (lf 1144026464464650316) (lf 2885902347) (lf 2885902347)) (node (lf 91277957943850287122169894) (lf 9298086856935755857978) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14161584277) (lf 1022425980218163268) (lf 14161584277) (lf 14161584277)) (node (lf 14020088513050675347516) (lf 17181671484) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14161191059) (lf 963872580610506780) (lf 14161191059) (lf 14161191059)) (node (lf 1405158271937216536) (lf 113256140849230) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 122609909481630) (lf 1153018271025725452) (lf 122609909481630) (lf 122609909481630)) (lf 3244315)) (node (node (lf 33537051025429) (lf 9150359766565317345310) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738222010417) (lf 1022425976594284558) (lf 35738222010417) (lf 35738222010417)) (node (lf 109412288176133264657432618) (lf 693635710502256660) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3227993))) (node (node (node (lf 1335443) (lf 125351036682245) (lf 1335443) (lf 1335443)) (node (lf 11879653541) (lf 7600896323561772761134) (lf 11879653541) (lf 11879653541)) (node (lf 12249124496039062568972) (lf 140752723427366) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389566565) (lf 1153022671488221232) (lf 8389566565) (lf 8389566565))) (node (node (lf 81000834017453136398098436) (lf 139647037456480) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 131403384938639) (lf 9298185936127558189114) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748167) (lf 15235514448) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304358756543) (lf 122060556189758) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 84023517438318590189256710) (lf 138546787123228) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 94905178124558541550600218) (lf 9298194958719975735382) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 64328208785445) (lf 8560262104693537964044) (lf 64328208785445) (lf 64328208785445)) (lf 3375405)) (node (node (lf 105014032031895) (lf 927828389891932190) (lf 105014032031895) (lf 105014032031895)) (node (lf 55530505150531) (lf 1022424877485293588) (lf 55530505150531) (lf 55530505150531)) (node (lf 8389501029) (lf 1153025968144105492) (lf 8389501029) (lf 8389501029)) (lf 3424613))) (node (node (node (lf 581639) (lf 86870478815262) (lf 581639) (lf 581639)) (node (lf 11745452195) (lf 9298086850338686091310) (lf 11745452195) (lf 11745452195)) (node (lf 12322920480632667160590) (lf 1022424879901212728) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2023639) (lf 140752253747248) (lf 2023639) (lf 2023639))) (node (node (lf 113811198713999) (lf 1035914782559158300) (lf 113811198713999) (lf 113811198713999)) (node (lf 11215908654132547092496) (lf 6443188288) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8191327264458147414166) (lf 17181925596) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3514795) (lf 17181688028) (lf 3514795) (lf 3514795))) (node (node (lf 5972893717) (lf 1135020364117164060) (lf 5972893717) (lf 5972893717)) (node (lf 68723839311901) (lf 1144052852273938528) (lf 68723839311901) (lf 68723839311901)) (node (lf 135805324288167) (lf 6789095451536813932558) (lf 135805324288167) (lf 135805324288167)) (lf 3522875)) (node (node (lf 6510092319) (lf 1026907583170691102) (lf 6510092319) (lf 6510092319)) (node (lf 98531217785703672605851654) (lf 1022425977131155478) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 855766396733718550) (lf 1957999) (lf 1957999)) (lf 3424627))) (node (node (node (lf 1384583) (lf 112159112134720) (lf 1384583) (lf 1384583)) (node (lf 97318390292645) (lf 9372080992216517935150) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502259728) (lf 138003205521468) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 141303956054201) (lf 140750239547452) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3288473613) (lf 1144008871808172060) (lf 3288473613) (lf 3288473613)) (node (lf 12819308695) (lf 927853679867445324) (lf 12819308695) (lf 12819308695)) (node (lf 136903762043033) (lf 7010429357724455305228) (lf 136903762043033) (lf 136903762043033)) (lf 3260687)) (node (node (lf 50031738740763) (lf 126450683084828) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 124809334849548) (lf 12819325087) (lf 12819325087)) (node (lf 15638257865) (lf 972855590743670798) (lf 15638257865) (lf 15638257865)) (lf 3260743)) (node (node (lf 10773096719422698307588) (lf 837764092986343468) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5436416069) (lf 1022424877887946778) (lf 5436416069) (lf 5436416069)) (node (lf 16040714415) (lf 84667764539418) (lf 16040714415) (lf 16040714415)) (lf 3359103)))) (node (node (node (node (lf 548871) (lf 4295196679) (lf 548871) (lf 548871)) (node (lf 3825541159) (lf 94564443177004) (lf 3825541159) (lf 3825541159)) (node (lf 6107521035) (lf 124809469263908) (lf 6107521035) (lf 6107521035)) (node (lf 811059) (lf 855774094523088932) (lf 811059) (lf 811059))) (node (node (lf 11476770955) (lf 1026938371845161046) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155307) (lf 8486466146488078221370) (lf 105015240155307) (lf 105015240155307)) (node (lf 14832672917) (lf 124809469526084) (lf 14832672917) (lf 14832672917)) (node (lf 1153060609606910172) (lf 882809985938522174) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 945840594210685075) (lf 1035930175722176540) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1515689) (lf 1135020364117311566) (lf 1515689) (lf 1515689)) (node (lf 1144036915261587614) (lf 120955674787852) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3244321)) (node (node (lf 33537050976269) (lf 783713200876404766) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806208975238779568176) (lf 124809469083662) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1941707) (lf 1153006176934510612) (lf 1941707) (lf 1941707)) (lf 3359067))) (node (node (node (lf 106501) (lf 126452897726492) (lf 106501) (lf 106501)) (node (lf 15637815465) (lf 9150422825756193669166) (lf 15637815465) (lf 15637815465)) (node (lf 130305886822541) (lf 1022421580829409328) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523800679) (lf 122057602334768) (lf 8523800679) (lf 8523800679))) (node (node (lf 112711552868493) (lf 1144050653250650119) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651726) (lf 963882476215304256) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122610110881943) (lf 17181728848) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445881521099733975230) (lf 8560262135479863541828) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14429659287) (lf 112156629106716) (lf 14429659287) (lf 14429659287)) (node (lf 137451705688234) (lf 126450683084890) (lf 137451705688234) (lf 137451705688234)) (node (lf 130307766132901) (lf 990873291411587086) (lf 130307766132901) (lf 130307766132901)) (lf 3178801)) (node (node (lf 122608365592731) (lf 1026907583170478110) (lf 122608365592731) (lf 122608365592731)) (node (lf 13758931139) (lf 124809334915092) (lf 13758931139) (lf 13758931139)) (node (lf 8389500973) (lf 140752387735572) (lf 8389500973) (lf 8389500973)) (lf 3457383))) (node (node (node (lf 1630343) (lf 86870479028254) (lf 1630343) (lf 1630343)) (node (lf 12550758539) (lf 95663954804782) (lf 12550758539) (lf 12550758539)) (node (lf 131406606491791) (lf 124809469427768) (lf 131406606491791) (lf 131406606491791)) (node (lf 13872496543863466164280) (lf 120958627577912) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 113811198828687) (lf 783720896249823260) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879686313) (lf 125351037239360) (lf 11879686313) (lf 11879686313)) (node (lf 9076798001593970114710) (lf 17181728990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211529)) (node (node (lf 10268893333) (lf 1026938369496236060) (lf 10268893333) (lf 10268893333)) (node (lf 1564735) (lf 1022399588180606988) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394278) (lf 1153006176531857422) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3350935)) (node (node (lf 6510092313) (lf 1026907583170740254) (lf 6510092313) (lf 6510092313)) (node (lf 127007486173379) (lf 124809469149206) (lf 127007486173379) (lf 127007486173379)) (node (lf 8523735119) (lf 140747555176470) (lf 8523735119) (lf 8523735119)) (lf 3424633))) (node (node (node (lf 1253521) (lf 6442975239) (lf 1253521) (lf 1253521)) (node (lf 130304007577741) (lf 102260621705274) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586627) (lf 16846143548) (lf 6107586627) (lf 6107586627)) (node (lf 1153058410315055288) (lf 122059078811708) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5436219409) (lf 927837185984806940) (lf 5436219409) (lf 5436219409)) (node (lf 16577405079) (lf 112156629221452) (lf 16577405079) (lf 16577405079)) (node (lf 1558312547387064394) (lf 1153002877862707212) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3195157)) (node (node (lf 85232590831888008332066826) (lf 1035953265466703900) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200551866527) (lf 140752723214348) (lf 140200551866527) (lf 140200551866527)) (node (lf 16712016073) (lf 7969849201842958352398) (lf 16712016073) (lf 16712016073)) (lf 3457359)) (node (node (lf 15369281699) (lf 8412553061706957799468) (lf 15369281699) (lf 15369281699)) (node (lf 7047094345) (lf 124809334964250) (lf 7047094345) (lf 7047094345)) (node (lf 17248919729) (lf 1044919782925107226) (lf 17248919729) (lf 17248919729)) (lf 3473791)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112159246352412) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 1116987273641721900) (lf 7046766629) (lf 7046766629)) (node (lf 13893198019) (lf 124805710315558) (lf 13893198019) (lf 13893198019)) (node (lf 2023651) (lf 1153022670817132582) (lf 2023651) (lf 2023651))) (node (node (lf 13624270987) (lf 6443188231) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221927) (lf 1026922976333479994) (lf 131403519221927) (lf 131403519221927)) (node (lf 120960373522580) (lf 140754334285892) (lf 120960373522580) (lf 120960373522580)) (node (lf 1720444884832141422) (lf 120959030394942) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1243008891726479364) (lf 112155286831132) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16711622809) (lf 117654187360342) (lf 16711622809) (lf 16711622809)) (node (lf 827491) (lf 855760900383555596) (lf 827491) (lf 827491)) (lf 3195173)) (node (node (lf 4228112411) (lf 7600896314765679738910) (lf 4228112411) (lf 4228112411)) (node (lf 5570601027) (lf 140754333843470) (lf 5570601027) (lf 5570601027)) (node (lf 1958091) (lf 1153022669609173012) (lf 1958091) (lf 1958091)) (lf 3490139))) (node (node (node (lf 1155205) (lf 138546786828295) (lf 1155205) (lf 1155205)) (node (lf 3020251171) (lf 95663954591790) (lf 3020251171) (lf 3020251171)) (node (lf 1062962225558880396) (lf 1022435874480783408) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16712130791) (lf 1153025970023153712) (lf 16712130791) (lf 16712130791))) (node (node (lf 918828891447050372) (lf 837756396002066460) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416622125) (lf 113256140750912) (lf 35737416622125) (lf 35737416622125)) (node (lf 122609976631495) (lf 138003609223256) (lf 122609976631495) (lf 122609976631495)) (node (lf 17249067257) (lf 140752388145222) (lf 17249067257) (lf 17249067257))) (node (node (lf 7895918115861830975622) (lf 1135019264605519900) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738222026797) (lf 1117018059967332448) (lf 35738222026797) (lf 35738222026797)) (node (lf 1062975421309026468) (lf 6124994650483552600078) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3227961)) (node (node (lf 122608365592719) (lf 1144001175226941470) (lf 122608365592719) (lf 122608365592719)) (node (lf 125907840344261) (lf 140754333892628) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941709) (lf 7010456384819777716246) (lf 1941709) (lf 1941709)) (lf 3391851))) (node (node (node (lf 139269) (lf 1144001175697211422) (lf 139269) (lf 139269)) (node (lf 26941055082509) (lf 1135002771931267118) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978770998050958) (lf 140754334187576) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 141303956300009) (lf 1153025970560024632) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 7600842271574581174406) (lf 927836086473162780) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3959840787) (lf 139646433230912) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769417) (lf 5460875833932270125068) (lf 66526963769417) (lf 66526963769417)) (lf 3326217)) (node (node (lf 14563877013) (lf 1144031961552699420) (lf 14563877013) (lf 14563877013)) (node (lf 35738356146207) (lf 1022413881831981068) (lf 35738356146207) (lf 35738356146207)) (node (lf 57731273498665) (lf 792711605111881742) (lf 57731273498665) (lf 57731273498665)) (lf 3547567)) (node (node (lf 10625756967207314849808) (lf 1144001175227203614) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 8486466154191170060422) (lf 1022407285701640218) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2089199) (lf 122060555862038) (lf 2089199) (lf 2089199)) (lf 3219847))) (node (node (node (lf 1646745) (lf 136347495432197) (lf 1646745) (lf 1646745)) (node (lf 1062946280693907596) (lf 1116994970222854202) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728659) (lf 1022424880303865918) (lf 1728659) (lf 1728659)) (node (lf 1007707) (lf 14898823228) (lf 1007707) (lf 1007707))) (node (node (lf 96766755192972) (lf 1026916379263352860) (lf 96766755192972) (lf 96766755192972)) (node (lf 16577257623) (lf 1117004865827766348) (lf 16577257623) (lf 16577257623)) (node (lf 12765696388194831515674) (lf 7969687071156861091852) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3326229)) (node (node (lf 86871821664394) (lf 1117019159478976540) (lf 86871821664394) (lf 86871821664394)) (node (lf 140200551768223) (lf 1130485979371716622) (lf 140200551768223) (lf 140200551768223)) (node (lf 893027) (lf 999917874062229518) (lf 893027) (lf 893027)) (lf 3260753)) (node (node (lf 8412490009117514285188) (lf 94564040310828) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638012103) (lf 140752723329050) (lf 15638012103) (lf 15638012103)) (node (lf 130857723297968) (lf 120956614475802) (lf 130857723297968) (lf 130857723297968)) (lf 125353386082309)))) (node (node (node (node (lf 1204359) (lf 6040027141) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 9371981911925203976236) (lf 11342766245) (lf 11342766245)) (node (lf 44535388921869) (lf 124805710479398) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859795) (lf 120957419618342) (lf 1859795) (lf 1859795))) (node (node (lf 1155085) (lf 136348368306272) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 1035930175722487866) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104419557713788950) (lf 124809469542470) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 14093884496544902529086) (lf 990910678028714046) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1220755) (lf 6442975260) (lf 1220755) (lf 1220755)) (node (lf 33539064487963) (lf 1135024762163822678) (lf 33539064487963) (lf 33539064487963)) (node (lf 1859779) (lf 120955674951692) (lf 1859779) (lf 1859779)) (lf 3162407)) (node (node (lf 17044242358287) (lf 9150422816960100646942) (lf 17044242358287) (lf 17044242358287)) (node (lf 14161600707) (lf 1022408384810631188) (lf 14161600707) (lf 14161600707)) (node (lf 2056395) (lf 122055723286548) (lf 2056395) (lf 2056395)) (lf 3490145))) (node (node (node (lf 1105927) (lf 139647037456412) (lf 1105927) (lf 1105927)) (node (lf 11745468587) (lf 1144009971319963694) (lf 11745468587) (lf 11745468587)) (node (lf 44535523106831) (lf 140752723509296) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114783959) (lf 140749300170800) (lf 17114783959) (lf 17114783959))) (node (node (lf 81604190059559036492267526) (lf 963857187447488540) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91880723694654925561987088) (lf 1035945568885194816) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122609976533143) (lf 15235530972) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195139) (lf 17181687888) (lf 3195139) (lf 3195139))) (node (node (lf 3825410071) (lf 113256140750876) (lf 3825410071) (lf 3825410071)) (node (lf 68723570860077) (lf 1135033558256894048) (lf 68723570860077) (lf 68723570860077)) (node (lf 108203214782563847118798886) (lf 7010438366023221690382) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391803)) (node (node (lf 999903581552459918) (lf 927828391100006430) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630279) (lf 1022408384944848918) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 990888685111476246) (lf 15906676909) (lf 15906676909)) (lf 3285391))) (node (node (node (lf 598057) (lf 918836587491065914) (lf 598057) (lf 598057)) (node (lf 90673421238059478307651620) (lf 9298194936729743179822) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53331750395977) (lf 124807857881148) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905775456441) (lf 104458973855804) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 139279) (lf 1026915279751708700) (lf 139279) (lf 139279)) (node (lf 1507476) (lf 1135033558256894016) (lf 1507476) (lf 1507476)) (node (lf 12691900407449987383320) (lf 990869992742436876) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3260685)) (node (node (lf 32437673631771) (lf 136347495645212) (lf 32437673631771) (lf 32437673631771)) (node (lf 69823216705583) (lf 1022424876948422668) (lf 69823216705583) (lf 69823216705583)) (node (lf 13282196222757233557544) (lf 999900281875922958) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3260741)) (node (node (lf 11476967587) (lf 9372080983420424912926) (lf 11476967587) (lf 11476967587)) (node (lf 4899528773) (lf 124804905009178) (lf 4899528773) (lf 4899528773)) (node (lf 16040911055) (lf 1153018271965249562) (lf 16040911055) (lf 16040911055)) (lf 3441021))) (node (node (node (lf 1006739467) (lf 139647037456448) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994343) (lf 9150503897146556252218) (lf 34637904994343) (lf 34637904994343)) (node (lf 14564352197) (lf 124809335259198) (lf 14564352197) (lf 14564352197)) (node (lf 2056379) (lf 122060286918716) (lf 2056379) (lf 2056379))) (node (node (lf 1812127763) (lf 1144009971319816220) (lf 1812127763) (lf 1812127763)) (node (lf 135252279607446) (lf 9372062994310682837068) (lf 135252279607446) (lf 135252279607446)) (node (lf 122609976598687) (lf 747674507984289804) (lf 122609976598687) (lf 122609976598687)) (lf 3277079)) (node (node (lf 837756402512576650) (lf 1144050653250650140) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362592317) (lf 1022408384407977998) (lf 4362592317) (lf 4362592317)) (node (lf 909355) (lf 1044957168870948878) (lf 909355) (lf 909355)) (lf 3424599)) (node (node (lf 10847144904496058220550) (lf 1135001672419377196) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1044953874296258756) (lf 1022418281489170468) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 974965) (lf 1153040262198132762) (lf 974965) (lf 974965)) (lf 86870478536732))))) (node (node (node (node (node (lf 548869) (lf 95660598853639) (lf 548869) (lf 548869)) (node (lf 1384489) (lf 927836087681400876) (lf 1384489) (lf 1384489)) (node (lf 5302214723) (lf 124805576261668) (lf 5302214723) (lf 5302214723)) (node (lf 974931) (lf 1153018272636338212) (lf 974931) (lf 974931))) (node (node (lf 5033385995) (lf 963883579015348302) (lf 5033385995) (lf 5033385995)) (node (lf 91277957943850287122169870) (lf 963872580879171642) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832836805) (lf 124807723745348) (lf 14832836805) (lf 14832836805)) (node (lf 1711436586065756220) (lf 127558247841852) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10403111059) (lf 102260621656092) (lf 10403111059) (lf 10403111059)) (node (lf 1405189058262794264) (lf 1026933971449806926) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 139652943757470) (lf 855760899175579660) (lf 139652943757470) (lf 139652943757470)) (lf 3277083)) (node (node (lf 1946329101) (lf 9297933719155262193694) (lf 1946329101) (lf 1946329101)) (node (lf 4362575929) (lf 124804099866638) (lf 4362575929) (lf 4362575929)) (node (lf 1958125) (lf 693635711844433940) (lf 1958125) (lf 1958125)) (lf 3277145))) (node (node (node (lf 1597587) (lf 125351036682247) (lf 1597587) (lf 1597587)) (node (lf 12416524453) (lf 7896044228741662457902) (lf 12416524453) (lf 12416524453)) (node (lf 112713566560397) (lf 1022418282294476848) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523817079) (lf 855780690384879664) (lf 8523817079) (lf 8523817079))) (node (node (lf 95117487743115) (lf 1035953267681312868) (lf 95117487743115) (lf 95117487743115)) (node (lf 7010555477762724118670) (lf 9298276008120105762874) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441748119) (lf 15235530832) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310257855) (lf 140752388079678) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10256777027746147745798) (lf 139646432968732) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178115550791936065562) (lf 9298276023513268551766) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 107598678076773038304280644) (lf 122060555780108) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457325)) (node (node (lf 122606218076311) (lf 963857187447767070) (lf 122606218076311) (lf 122606218076311)) (node (lf 11953832472922519257092) (lf 1022425976996937748) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315693645) (lf 999917874464882708) (lf 7315693645) (lf 7315693645)) (lf 3457381))) (node (node (node (lf 1171591) (lf 918821194462494750) (lf 1171591) (lf 1171591)) (node (lf 12550791339) (lf 963865984212058158) (lf 12550791339) (lf 12550791339)) (node (lf 122609439695047) (lf 124806918438968) (lf 122609439695047) (lf 122609439695047)) (node (lf 2039929) (lf 140752387964976) (lf 2039929) (lf 2039929))) (node (node (lf 96217938911371) (lf 1116979577059786780) (lf 96217938911371) (lf 96217938911371)) (node (lf 11879702701) (lf 136347495645248) (lf 11879702701) (lf 11879702701)) (node (lf 9076798002144061571222) (lf 127558584352872) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3547567)) (node (node (lf 466969) (lf 1144027563506122780) (lf 466969) (lf 466969)) (node (lf 68723570745373) (lf 9298276032309361573990) (lf 68723570745373) (lf 68723570745373)) (node (lf 128108608413863) (lf 693632411967373326) (lf 128108608413863) (lf 128108608413863)) (lf 3195197)) (node (node (lf 6509797401) (lf 1035914782559649822) (lf 6509797401) (lf 6509797401)) (node (lf 98531217821732469624815622) (lf 124804636737558) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523735143) (lf 972859988790181910) (lf 8523735143) (lf 8523735143)) (lf 3252619))) (node (node (node (lf 1646727) (lf 112159246352448) (lf 1646727) (lf 1646727)) (node (lf 97318390292621) (lf 918836583665762362) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632368042000) (lf 15235514428) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 136904835801273) (lf 122058944577596) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5435957261) (lf 837765192095219740) (lf 5435957261) (lf 5435957261)) (node (lf 16577454265) (lf 9150512914241415659596) (lf 16577454265) (lf 16577454265)) (node (lf 16711885001) (lf 990873291277369356) (lf 16711885001) (lf 16711885001)) (lf 3293455)) (node (node (lf 50031738707987) (lf 136347495694364) (lf 50031738707987) (lf 50031738707987)) (node (lf 17114325179) (lf 122055186735116) (lf 17114325179) (lf 17114325179)) (node (lf 16712016101) (lf 120955809005582) (lf 16712016101) (lf 16712016101)) (lf 3342663)) (node (node (lf 88255274378863047984037892) (lf 7896044227642150830124) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286981) (lf 1022425977399590938) (lf 5973286981) (lf 5973286981)) (node (lf 17248936169) (lf 972862187813437466) (lf 17248936169) (lf 17248936169)) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 9060220956) (lf 155659) (lf 155659)) (node (lf 7046766631) (lf 1116987273641672748) (lf 7046766631) (lf 7046766631)) (node (lf 13893214411) (lf 1044959919126413348) (lf 13893214411) (lf 13893214411)) (node (lf 679987) (lf 7969849213937586257956) (lf 679987) (lf 679987))) (node (node (lf 13624254603) (lf 1035945571099918422) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510351) (lf 9150548933142830039098) (lf 97318524510351) (lf 97318524510351)) (node (lf 120960776290500) (lf 138003609059396) (lf 120960776290500) (lf 120960776290500)) (node (lf 140754468946156) (lf 7969876249829001691198) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 1220629) (lf 1116994970222805020) (lf 1220629) (lf 1220629)) (node (lf 1515673) (lf 1144027563506270286) (lf 1515673) (lf 1515673)) (node (lf 6510288977) (lf 122055186415628) (lf 6510288977) (lf 6510288977)) (lf 3277089)) (node (node (lf 1302559) (lf 783713203023888414) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 138003608616974) (lf 1597507) (lf 1597507)) (node (lf 1941675) (lf 747678906030800916) (lf 1941675) (lf 1941675)) (lf 3391835))) (node (node (node (lf 172037) (lf 136347495137287) (lf 172037) (lf 172037)) (node (lf 15637881001) (lf 9371783754641110941742) (lf 15637881001) (lf 15637881001)) (node (lf 130306960629901) (lf 1022424879364341808) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523800663) (lf 140749300006960) (lf 8523800663) (lf 8523800663))) (node (node (lf 774698310208405636) (lf 1144052852877934716) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715618958) (lf 112156629106752) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804250415303) (lf 17181925456) (lf 135804250415303) (lf 135804250415303)) (node (lf 9408965512754617893054) (lf 122060556238916) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10671546515) (lf 1026932871938015260) (lf 10671546515) (lf 10671546515)) (node (lf 137451705688218) (lf 136347495694426) (lf 137451705688218) (lf 137451705688218)) (node (lf 128108474179749) (lf 999880490666328078) (lf 128108474179749) (lf 128108474179749)) (lf 3244337)) (node (node (lf 105014031999119) (lf 1035914782559436830) (lf 105014031999119) (lf 105014031999119)) (node (lf 125907840311491) (lf 124809469132820) (lf 125907840311491) (lf 125907840311491)) (node (lf 7315497005) (lf 6493947550754970746902) (lf 7315497005) (lf 7315497005)) (lf 3228009))) (node (node (node (lf 204807) (lf 86870479077406) (lf 204807) (lf 204807)) (node (lf 6862972516324592599178) (lf 1026916379263762478) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1071978770998051014) (lf 138003608961080) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13872496543863466033208) (lf 122058139205688) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6420178585566483398790) (lf 837764092583575580) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879686289) (lf 126450683084864) (lf 11879686289) (lf 11879686289)) (node (lf 1777753) (lf 17181925598) (lf 1777753) (lf 1777753)) (lf 3227913)) (node (node (lf 12416393367) (lf 1035945568885194780) (lf 12416393367) (lf 12416393367)) (node (lf 35738356244527) (lf 1022401787203895308) (lf 35738356244527) (lf 35738356244527)) (node (lf 9076870067985174806694) (lf 747675607495917582) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375425)) (node (node (lf 6510092305) (lf 1035914782559698974) (lf 6510092305) (lf 6510092305)) (node (lf 127008023109831) (lf 138003608682518) (lf 127008023109831) (lf 127008023109831)) (node (lf 8523735087) (lf 999903580947726358) (lf 8523735087) (lf 8523735087)) (lf 3449251))) (node (node (node (lf 1384593) (lf 9060483136) (lf 1384593) (lf 1384593)) (node (lf 792728653582860428) (lf 102261024358458) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107586579) (lf 127558583386172) (lf 6107586579) (lf 6107586579)) (node (lf 1121531562716496056) (lf 140750776483900) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 9731956877) (lf 963865983540641820) (lf 9731956877) (lf 9731956877)) (node (lf 12819161239) (lf 1117004865827717196) (lf 12819161239) (lf 12819161239)) (node (lf 1558312547387064346) (lf 7969669056758351577100) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3227925)) (node (node (lf 102815008776339) (lf 1117018059967332380) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819226783) (lf 140754333827084) (lf 12819226783) (lf 12819226783)) (node (lf 16712016041) (lf 999903580410855438) (lf 16712016041) (lf 16712016041)) (lf 3178833)) (node (node (lf 11611218085) (lf 9150422824656682041388) (lf 11611218085) (lf 11611218085)) (node (lf 7047159881) (lf 138003474497562) (lf 7047159881) (lf 7047159881)) (node (lf 17248886961) (lf 140747823611930) (lf 17248886961) (lf 17248886961)) (lf 3506559)))) (node (node (node (node (lf 1138821) (lf 113254932381701) (lf 1138821) (lf 1138821)) (node (lf 3825606697) (lf 1135001672419639340) (lf 3825606697) (lf 3825606697)) (node (lf 13893197963) (lf 1022421580158320678) (lf 13893197963) (lf 13893197963)) (node (lf 2023635) (lf 855775192826740774) (lf 2023635) (lf 2023635))) (node (node (lf 11476885643) (lf 9060483162) (lf 11476885643) (lf 11476885643)) (node (lf 105015240155279) (lf 1135009369000984634) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761367) (lf 124807857963078) (lf 1761367) (lf 1761367)) (node (lf 14093884496544902529086) (lf 122058542022718) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1243008891927830532) (lf 113254932676636) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 16711622809) (lf 1117010363385856086) (lf 16711622809) (lf 16711622809)) (node (lf 843875) (lf 7969849200743446724620) (lf 843875) (lf 843875)) (lf 3227941)) (node (node (lf 2080563215) (lf 7896044219945569435678) (lf 2080563215) (lf 2080563215)) (node (lf 13356277955) (lf 1022399588717477908) (lf 13356277955) (lf 13356277955)) (node (lf 1958059) (lf 855765297222090772) (lf 1958059) (lf 1958059)) (lf 3539291))) (node (node (node (lf 1220741) (lf 138547525812252) (lf 1220741) (lf 1220741)) (node (lf 3959791659) (lf 1035923578652459054) (lf 3959791659) (lf 3959791659)) (node (lf 1062970472097464460) (lf 124809335144496) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16712130775) (lf 1153029268558086192) (lf 16712130775) (lf 16712130775))) (node (node (lf 918828891648401540) (lf 86865713807388) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 35737416622121) (lf 1135020364117164096) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609976631447) (lf 1044959922616074328) (lf 122609976631447) (lf 122609976631447)) (node (lf 17249050873) (lf 1044953867785797712) (lf 17249050873) (lf 17249050873))) (node (node (lf 1253401) (lf 1144026463994478620) (lf 1253401) (lf 1253401)) (node (lf 35738222026781) (lf 1135032458745249888) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 6493929531958414721038) (lf 1892455) (lf 1892455)) (lf 3277113)) (node (node (lf 855771350710796430) (lf 918821191442595870) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15369576645) (lf 1022401787874983958) (lf 15369576645) (lf 15369576645)) (node (lf 1941677) (lf 999883789738131478) (lf 1941677) (lf 1941677)) (lf 3457387))) (node (node (node (lf 204817) (lf 1144001175831429150) (lf 204817) (lf 204817)) (node (lf 33538393350157) (lf 1144009971320225838) (lf 33538393350157) (lf 33538393350157)) (node (lf 1071978770998018190) (lf 124807320944700) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 141303956299993) (lf 122060556140600) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 7600842271574514024582) (lf 963864884028997660) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12416491669) (lf 1135032458745249856) (lf 12416491669) (lf 12416491669)) (node (lf 66526963769369) (lf 639588116927201292) (lf 66526963769369) (lf 66526963769369)) (lf 3178765)) (node (node (lf 14564139161) (lf 6443188252) (lf 14564139161) (lf 14564139161)) (node (lf 69823350956079) (lf 1022418279878557708) (lf 69823350956079) (lf 69823350956079)) (node (lf 66527500754985) (lf 7969786151448175050766) (lf 66527500754985) (lf 66527500754985)) (lf 3178821)) (node (node (lf 10625756967207180632080) (lf 9371972897029367824414) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 8486466157489772093574) (lf 1022408385213284378) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958095) (lf 1044957169407819798) (lf 1958095) (lf 1958095)) (lf 3375485))) (node (node (node (lf 1646761) (lf 136347495432199) (lf 1646761) (lf 1646761)) (node (lf 1062944631225090188) (lf 1135009369000771642) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134467) (lf 1022425979815510078) (lf 14430134467) (lf 14430134467)) (node (lf 1007675) (lf 127550328799292) (lf 1007675) (lf 1007675))) (node (node (lf 1204243) (lf 1035923578652311580) (lf 1204243) (lf 1204243)) (node (lf 104465954029718) (lf 1144026463994642508) (lf 104465954029718) (lf 104465954029718)) (node (lf 16980353229) (lf 990876589812301836) (lf 16980353229) (lf 16980353229)) (lf 3162391)) (node (node (lf 102265185853586) (lf 1135033558256893980) (lf 102265185853586) (lf 102265185853586)) (node (lf 1144019321196232862) (lf 1022401787338113038) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 893003) (lf 1153040261392826382) (lf 893003) (lf 893003)) (lf 3342673)) (node (node (lf 1368103) (lf 94564442964012) (lf 1368103) (lf 1368103)) (node (lf 14564270277) (lf 140754333941786) (lf 14564270277) (lf 14564270277)) (node (lf 140753462198448) (lf 122056126103578) (lf 140753462198448) (lf 140753462198448)) (lf 126452897726469)))) (node (node (node (node (lf 1204363) (lf 9060433948) (lf 1204363) (lf 1204363)) (node (lf 11879653543) (lf 9372062976718496792620) (lf 11879653543) (lf 11879653543)) (node (lf 44535388872717) (lf 1022435873809694758) (lf 44535388872717) (lf 44535388872717)) (node (lf 137455464104146) (lf 140748628918310) (lf 137455464104146) (lf 137455464104146))) (node (node (lf 42334217805837) (lf 136348502524000) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015105904783) (lf 1116994970223116346) (lf 105015105904783) (lf 105015105904783)) (node (lf 103367511405016791359471638) (lf 138003609075782) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141304358953183) (lf 999917877283455038) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1253525) (lf 125351036977180) (lf 1253525) (lf 1253525)) (node (lf 32439015923739) (lf 1144031961552781398) (lf 32439015923739) (lf 32439015923739)) (node (lf 1859747) (lf 122055186579468) (lf 1859747) (lf 1859747)) (lf 3211559)) (node (node (lf 34636696870927) (lf 9297996769550045495326) (lf 34636696870927) (lf 34636696870927)) (node (lf 14161633475) (lf 124804502355988) (lf 14161633475) (lf 14161633475)) (node (lf 2056363) (lf 1044916484390223892) (lf 2056363) (lf 2056363)) (lf 3514795))) (node (node (node (lf 122887) (lf 774706006386376734) (lf 122887) (lf 122887)) (node (lf 11611234467) (lf 918829987938271278) (lf 11611234467) (lf 11611234467)) (node (lf 43435743043599) (lf 140754334122032) (lf 43435743043599) (lf 43435743043599)) (node (lf 2089207) (lf 990910677089189936) (lf 2089207) (lf 2089207))) (node (node (lf 81605370651179753903570950) (lf 86867458637852) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11215908654132681343016) (lf 1117010363385823296) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 135804653068439) (lf 16846143708) (lf 135804653068439) (lf 135804653068439)) (node (lf 3227907) (lf 122060556402776) (lf 3227907) (lf 3227907))) (node (node (lf 5972893719) (lf 1026933971449659420) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860061) (lf 1144040757645852768) (lf 68723570860061) (lf 68723570860061)) (node (lf 108203214782563297027211302) (lf 999881590177972238) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440955)) (node (node (lf 999903581552427150) (lf 963857188119035934) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 47834057990211) (lf 124804636573718) (lf 47834057990211) (lf 47834057990211)) (node (lf 16980484301) (lf 999895884366217238) (lf 16980484301) (lf 16980484301)) (lf 3482023))) (node (node (node (lf 79791760605869320014184452) (lf 102263641866298) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651596) (lf 9371981913024715604014) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750395921) (lf 15234367548) (lf 53331750395921) (lf 53331750395921)) (node (lf 136905775325369) (lf 972881979022753852) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3288473615) (lf 1035922479140667420) (lf 3288473615) (lf 3288473615)) (node (lf 12349374612) (lf 1144040757645852736) (lf 12349374612) (lf 12349374612)) (node (lf 14564384969) (lf 5682263784414951669772) (lf 14564384969) (lf 14564384969)) (lf 3162383)) (node (node (lf 50029859676187) (lf 138546787336220) (lf 50029859676187) (lf 50029859676187)) (node (lf 69823216705567) (lf 1022425976460066828) (lf 69823216705567) (lf 69823216705567)) (node (lf 15638257893) (lf 1153022669206519822) (lf 15638257893) (lf 15638257893)) (lf 3342661)) (node (node (lf 11476983971) (lf 6862972516317008347180) (lf 11476983971) (lf 11476983971)) (node (lf 5436416071) (lf 137999044542490) (lf 5436416071) (lf 5436416071)) (node (lf 16040911023) (lf 855768595756974106) (lf 16040911023) (lf 16040911023)) (lf 3473789))) (node (node (node (lf 1812045835) (lf 112159246516300) (lf 1812045835) (lf 1812045835)) (node (lf 26941189316623) (lf 9298077849736501100602) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564352149) (lf 138003609010238) (lf 14564352149) (lf 14564352149)) (node (lf 2072701) (lf 1044953867785797692) (lf 2072701) (lf 2072701))) (node (node (lf 3422773267) (lf 102258876825628) (lf 3422773267) (lf 3422773267)) (node (lf 135252682260630) (lf 9372081008709192351820) (lf 135252682260630) (lf 135252682260630)) (node (lf 140202699579551) (lf 747674509326467084) (lf 140202699579551) (lf 140202699579551)) (lf 3293463)) (node (node (lf 1946378261) (lf 1144052852273938460) (lf 1946378261) (lf 1946378261)) (node (lf 35738356228145) (lf 1022413881966198798) (lf 35738356228145) (lf 35738356228145)) (node (lf 811083) (lf 140752387686414) (lf 811083) (lf 811083)) (lf 3473751)) (node (node (lf 11745419427) (lf 1144008871808335916) (lf 11745419427) (lf 11745419427)) (node (lf 1663051) (lf 124805576097828) (lf 1663051) (lf 1663051)) (node (lf 958563) (lf 122060555894810) (lf 958563) (lf 958563)) (lf 94560953008133))))) (node (node (node (node (node (lf 90119) (lf 95666571690012) (lf 90119) (lf 90119)) (node (lf 2751782949) (lf 963864884700430380) (lf 2751782949) (lf 2751782949)) (node (lf 6107553867) (lf 1022435873675477028) (lf 6107553867) (lf 6107553867)) (node (lf 974899) (lf 122056797028388) (lf 974899) (lf 974899))) (node (node (lf 9597722763) (lf 113258758144078) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 963872581281824826) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832836757) (lf 1022435875822960708) (lf 14832836757) (lf 14832836757)) (node (lf 1711436586065690684) (lf 17181687868) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14161207443) (lf 102261024309276) (lf 14161207443) (lf 14161207443)) (node (lf 11511308769138242289688) (lf 1035941170838765646) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 139652943691934) (lf 76971183144972) (lf 139652943691934) (lf 139652943691934)) (lf 3178785)) (node (node (lf 4093878293) (lf 9371720695450234617886) (lf 4093878293) (lf 4093878293)) (node (lf 4362575921) (lf 1022435872199081998) (lf 4362575921) (lf 4362575921)) (node (lf 1941731) (lf 990876590349172756) (lf 1941731) (lf 1941731)) (lf 3293529))) (node (node (node (lf 1597603) (lf 125353386082332) (lf 1597603) (lf 1597603)) (node (lf 15637749925) (lf 837765194645454894) (lf 15637749925) (lf 15637749925)) (node (lf 121509793849485) (lf 124806381404208) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121147495) (lf 972874282441343024) (lf 8121147495) (lf 8121147495))) (node (node (lf 112709673787531) (lf 1135032459349426276) (lf 112709673787531) (lf 112709673787531)) (node (lf 8781505959783715651750) (lf 9372062984415078187066) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610110881991) (lf 16846143568) (lf 122610110881991) (lf 122610110881991)) (node (lf 9445881521099734106334) (lf 972885277557784644) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10256777031044749778950) (lf 963882476215304220) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 94905178124557991190806554) (lf 9372062999808240975958) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 107598678076773038304280612) (lf 140752253452300) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522861)) (node (node (lf 105014032031887) (lf 86867458916382) (lf 105014032031887) (lf 105014032031887)) (node (lf 11953940559313576148996) (lf 124804502519828) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693613) (lf 122060555845652) (lf 7315693613) (lf 7315693613)) (lf 3359079))) (node (node (node (lf 1237127) (lf 927828393717252126) (lf 1237127) (lf 1237127)) (node (lf 11745452171) (lf 9150548926545760272430) (lf 11745452171) (lf 11745452171)) (node (lf 122609439694991) (lf 1022435875017654328) (lf 122609439694991) (lf 122609439694991)) (node (lf 66527500640313) (lf 1153049059767681072) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 113810124955787) (lf 1134993975837704220) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879702697) (lf 138546787336256) (lf 11879702697) (lf 11879702697)) (node (lf 9076770979996205891734) (lf 138004280361064) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3383707)) (node (node (lf 729113) (lf 117653784674332) (lf 729113) (lf 729113)) (node (lf 11658900734477227884572) (lf 1022395190134030348) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 131407143297191) (lf 7010456380421731205134) (lf 131407143297191) (lf 131407143297191)) (lf 3244349)) (node (node (lf 6509797393) (lf 1134993975838195742) (lf 6509797393) (lf 6509797393)) (node (lf 98531217821735768226848774) (lf 1022435872735952918) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7449927759) (lf 120956345876502) (lf 7449927759) (lf 7449927759)) (lf 3375481))) (node (node (node (lf 1187973) (lf 113258757996608) (lf 1187973) (lf 1187973)) (node (lf 97318390243469) (lf 927843783054721082) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 16846127164) (lf 1728595) (lf 1728595)) (node (lf 1153058410315186392) (lf 1044942872669356092) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 401425) (lf 95661806960668) (lf 401425) (lf 401425)) (node (lf 12416508055) (lf 963882476886474828) (lf 12416508055) (lf 12416508055)) (node (lf 16711884953) (lf 999880490532110348) (lf 16711884953) (lf 16711884953)) (lf 3326223)) (node (node (lf 50031738707979) (lf 138546787385372) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015911243935) (lf 124809469067276) (lf 105015911243935) (lf 105015911243935)) (node (lf 15638241481) (lf 122055320633358) (lf 15638241481) (lf 15638241481)) (lf 3375437)) (node (node (lf 10773348923201055662084) (lf 837764094731173932) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 7047028805) (lf 124804905173018) (lf 7047028805) (lf 7047028805)) (node (lf 17248936113) (lf 120956614311962) (lf 17248936113) (lf 17248936113)) (lf 3408255)))) (node (node (node (node (lf 548875) (lf 112155286536197) (lf 548875) (lf 548875)) (node (lf 3288670245) (lf 1026915279752134700) (lf 3288670245) (lf 3288670245)) (node (lf 13758980291) (lf 140752723410980) (lf 13758980291) (lf 13758980291)) (node (lf 111830139851395718072385586) (lf 792724797909237798) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403045515) (lf 1117010364392734806) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155303) (lf 9298122885732774887482) (lf 105015240155303) (lf 105015240155303)) (node (lf 120960776290452) (lf 1044959921273897028) (lf 120960776290452) (lf 120960776290452)) (node (lf 139105000063196) (lf 1153029269497610302) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 10182728842672787832836) (lf 1135009369000722460) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 2039993) (lf 9298194954321929224270) (lf 2039993) (lf 2039993)) (node (lf 193520556769360) (lf 1044912086343712780) (lf 193520556769360) (lf 193520556769360)) (lf 3326241)) (node (node (lf 2080595991) (lf 9371729702649489375262) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 1044959917650018318) (lf 4765294659) (lf 4765294659)) (node (lf 1958115) (lf 990888684977258516) (lf 1958115) (lf 1958115)) (lf 3440987))) (node (node (node (lf 303109) (lf 136348502523932) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 963865983540789294) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464516) (lf 1022425978875985968) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7986798679) (lf 7969849220534656024624) (lf 7986798679) (lf 7986798679))) (node (node (lf 918813498284261508) (lf 774706000279355420) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959233624260750) (lf 1117004865827602496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441649815) (lf 124809335472216) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304359002361) (lf 140752253911108) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 14429642899) (lf 1035940071326973980) (lf 14429642899) (lf 14429642899)) (node (lf 137451504222362) (lf 138546787385434) (lf 137451504222362) (lf 137451504222362)) (node (lf 1062977070778040516) (lf 1153002877996924942) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3260721)) (node (node (lf 122606218043535) (lf 1116979577060065310) (lf 122606218043535) (lf 122606218043535)) (node (lf 15369543875) (lf 138003608666132) (lf 15369543875) (lf 15369543875)) (node (lf 1941733) (lf 6789095455934860443670) (lf 1941733) (lf 1941733)) (lf 3309929))) (node (node (node (lf 335879) (lf 1035914784774340638) (lf 335879) (lf 335879)) (node (lf 1417261) (lf 1035923578652721198) (lf 1417261) (lf 1417261)) (node (lf 999912930287337614) (lf 1044959920468590648) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13872496543862660726840) (lf 140749836877880) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 7600770206283894702214) (lf 94562295316508) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 797232803100295312) (lf 136347495694400) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53332287348809) (lf 140753059471464) (lf 53332287348809) (lf 53332287348809)) (lf 3260681)) (node (node (lf 14563877015) (lf 1117010363385823260) (lf 14563877015) (lf 14563877015)) (node (lf 35738356244511) (lf 1022407284762116108) (lf 35738356244511) (lf 35738356244511)) (node (lf 1908841) (lf 1153012773601722382) (lf 1908841) (lf 1908841)) (lf 3408193)) (node (node (lf 10625612833327407104016) (lf 1116979577060327454) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 7896134315035445444742) (lf 1044959918186889238) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449731119) (lf 1153025968278323222) (lf 7449731119) (lf 7449731119)) (lf 3473785))) (node (node (node (lf 1646737) (lf 125353251864640) (lf 1646737) (lf 1646737)) (node (lf 1062946280693907620) (lf 1026922976333267002) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1761491) (lf 17181728828) (lf 1761491) (lf 1761491)) (node (lf 1024123) (lf 118753162035260) (lf 1024123) (lf 1024123))) (node (node (lf 11879456911) (lf 95663551791132) (lf 11879456911) (lf 11879456911)) (node (lf 16577454247) (lf 1026932871938179148) (lf 16577454247) (lf 16577454247)) (node (lf 1558312547386998810) (lf 693631312455745548) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3277077)) (node (node (lf 102815008776331) (lf 1135032458745249820) (lf 102815008776331) (lf 102815008776331)) (node (lf 17114325167) (lf 1022398488803180558) (lf 17114325167) (lf 17114325167)) (node (lf 9150634525732254580904) (lf 1153025967741452302) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3211601)) (node (node (lf 15369314469) (lf 9297996777246626889772) (lf 15369314469) (lf 15369314469)) (node (lf 13490512069) (lf 138003608715290) (lf 13490512069) (lf 13490512069)) (node (lf 140753462198504) (lf 999903581216161818) (lf 140753462198504) (lf 140753462198504)) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 113258757996572) (lf 1204357) (lf 1204357)) (node (lf 7046832169) (lf 1144008871808598060) (lf 7046832169) (lf 7046832169)) (node (lf 927853687049044106) (lf 1022424878693253158) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056419) (lf 91264834306086) (lf 2056419) (lf 2056419))) (node (node (lf 13624369291) (lf 125351037239301) (lf 13624369291) (lf 13624369291)) (node (lf 131404458762415) (lf 1144016568389943354) (lf 131404458762415) (lf 131404458762415)) (node (lf 48934106488855) (lf 1022435875957178438) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884832141374) (lf 1044939574134571070) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10268876947) (lf 117653516058652) (lf 10268876947) (lf 10268876947)) (node (lf 1531963) (lf 1035945568885276758) (lf 1531963) (lf 1531963)) (node (lf 1876195) (lf 990896381021896716) (lf 1876195) (lf 1876195)) (lf 3260709)) (node (node (lf 4228112407) (lf 837756398149779486) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 1022401787740766228) (lf 13624713411) (lf 13624713411)) (node (lf 1859787) (lf 81369229656084) (lf 1859787) (lf 1859787)) (lf 3318163))) (node (node (node (lf 1351813) (lf 139646903238684) (lf 1351813) (lf 1351813)) (node (lf 3020251147) (lf 1116988373153087534) (lf 3020251147) (lf 3020251147)) (node (lf 1062970472097415308) (lf 124809469362224) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2040055) (lf 1153030368069730352) (lf 2040055) (lf 2040055))) (node (node (lf 1171471) (lf 918821190502694940) (lf 1171471) (lf 1171471)) (node (lf 35737416622097) (lf 1144027563506122816) (lf 35737416622097) (lf 35737416622097)) (node (lf 118211661586583) (lf 140752723837016) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304291885304) (lf 14899970128) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 1677910037) (lf 963883575726948380) (lf 1677910037) (lf 1677910037)) (node (lf 68723839311931) (lf 1144039658134208608) (lf 68723839311931) (lf 68723839311931)) (node (lf 57731273252903) (lf 6789077437138304417806) (lf 57731273252903) (lf 57731273252903)) (lf 3309881)) (node (node (lf 999886538786652302) (lf 918821191845249054) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15369609413) (lf 1130488178931875862) (lf 15369609413) (lf 15369609413)) (node (lf 16980484325) (lf 1153006177068728342) (lf 16980484325) (lf 16980484325)) (lf 3506539))) (node (node (node (lf 335889) (lf 95666572099630) (lf 335889) (lf 335889)) (node (lf 33538124849165) (lf 9371972905825460846638) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092016033906830) (lf 138001460478012) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303956299961) (lf 140752388030520) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1187857) (lf 94564040146972) (lf 1187857) (lf 1187857)) (node (lf 12349374612) (lf 1144039658134208576) (lf 12349374612) (lf 12349374612)) (node (lf 12691792317210438467608) (lf 639588118269378572) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3195149)) (node (node (lf 972878684850667668) (lf 125351037190172) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 69823350956063) (lf 124803965485068) (lf 69823350956063) (lf 69823350956063)) (node (lf 66527500738601) (lf 999895883829346318) (lf 66527500738601) (lf 66527500738601)) (lf 3195205)) (node (node (lf 2617548835) (lf 9298194927933650157598) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489704943750) (lf 1022413882771505178) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958063) (lf 140752387751958) (lf 1958063) (lf 1958063)) (lf 3391869))) (node (node (node (lf 7379454317793767374980) (lf 138547525812288) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1062946280693858444) (lf 1144016568389730362) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134419) (lf 124807321092158) (lf 14430134419) (lf 14430134419)) (node (lf 2072827) (lf 17180524604) (lf 2072827) (lf 2072827))) (node (node (lf 1543675923) (lf 1116988373152940060) (lf 1543675923) (lf 1543675923)) (node (lf 135252682408102) (lf 9150621000632472748108) (lf 135252682408102) (lf 135252682408102)) (node (lf 16913244364) (lf 999883789067042828) (lf 16913244364) (lf 16913244364)) (lf 3211543)) (node (node (lf 102265185853578) (lf 1144040757645852700) (lf 102265185853578) (lf 102265185853578)) (node (lf 35738356260921) (lf 1130488178395004942) (lf 35738356260921) (lf 35738356260921)) (node (lf 892971) (lf 122060555796494) (lf 892971) (lf 892971)) (lf 3359063)) (node (node (lf 56628003282983) (lf 1026915279751872556) (lf 56628003282983) (lf 56628003282983)) (node (lf 15638012101) (lf 1022408385884373028) (lf 15638012101) (lf 15638012101)) (node (lf 140753462165680) (lf 140747823775770) (lf 140753462165680) (lf 140753462165680)) (lf 86863432089605)))) (node (node (node (node (lf 1335435) (lf 6442680327) (lf 1335435) (lf 1335435)) (node (lf 12416524455) (lf 9372080991117006307372) (lf 12416524455) (lf 12416524455)) (node (lf 12249124497688531386436) (lf 124809335062566) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389599349) (lf 1153025969352065062) (lf 8389599349) (lf 8389599349))) (node (node (lf 80999653353768227677749252) (lf 138547525812320) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015105872015) (lf 1135009369001033786) (lf 105015105872015) (lf 105015105872015)) (node (lf 12618104419007622332438) (lf 1044959921408114758) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141304358953151) (lf 8560262132181328658494) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1237015) (lf 126450682822684) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 9150611998930776129622) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876069) (lf 990910674673270796) (lf 1876069) (lf 1876069)) (lf 3227943)) (node (node (lf 34636696838159) (lf 9371783745845017919518) (lf 34636696838159) (lf 34636696838159)) (node (lf 8338874188302428700867) (lf 137998641889300) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1663147) (lf 140747420958740) (lf 1663147) (lf 1663147)) (lf 3375461))) (node (node (node (lf 188423) (lf 783713205641134110) (lf 188423) (lf 188423)) (node (lf 12550774955) (lf 9150503890549486485550) (lf 12550774955) (lf 12550774955)) (node (lf 12322920481182758551622) (lf 124806918275128) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16577781975) (lf 1153040263674527792) (lf 16577781975) (lf 16577781975))) (node (node (lf 81605370723245044590043142) (lf 86867861291036) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11215908654132681342992) (lf 1135024762163740736) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 135804116066455) (lf 127558584336488) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260675) (lf 140752254074968) (lf 3260675) (lf 3260675))) (node (node (lf 204821) (lf 1035941170838618140) (lf 204821) (lf 204821)) (node (lf 35738221912093) (lf 1135043453861691488) (lf 35738221912093) (lf 35738221912093)) (node (lf 131407277777063) (lf 1153003977508569102) (lf 131407277777063) (lf 131407277777063)) (lf 3473723)) (node (node (lf 4362330141) (lf 9150548917749667250206) (lf 4362330141) (lf 4362330141)) (node (lf 56630687948871) (lf 137998776107030) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980484269) (lf 1153018271696814102) (lf 16980484269) (lf 16980484269)) (lf 3359091))) (node (node (node (lf 1187975) (lf 1026922978548154426) (lf 1187975) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 9298276001523035996206) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 101553310987325458780586000) (lf 16844980284) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303956185305) (lf 120959030247484) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5435957263) (lf 1116987273641295900) (lf 5435957263) (lf 5435957263)) (node (lf 1343636) (lf 1144050653250650176) (lf 1343636) (lf 1343636)) (node (lf 16711885015) (lf 6124985642184786214924) (lf 16711885015) (lf 16711885015)) (lf 3211535)) (node (node (lf 32437539397643) (lf 139646433181724) (lf 32437539397643) (lf 32437539397643)) (node (lf 69823216607263) (lf 124803965648908) (lf 69823216607263) (lf 69823216607263)) (node (lf 136904835916005) (lf 855761998687207438) (lf 136904835916005) (lf 136904835916005)) (lf 3162439)) (node (node (lf 1017906985415508131) (lf 783720899605282860) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 5973286983) (lf 1022421579353014298) (lf 5973286983) (lf 5973286983)) (node (lf 17114718415) (lf 882790193923850266) (lf 17114718415) (lf 17114718415)) (lf 3506557))) (node (node (node (lf 2885787659) (lf 1035940073407561804) (lf 2885787659) (lf 2885787659)) (node (lf 34637904994319) (lf 7896134307331279798330) (lf 34637904994319) (lf 34637904994319)) (node (lf 14832787653) (lf 1044959920871243838) (lf 14832787653) (lf 14832787653)) (node (lf 68727329366077) (lf 140751984590908) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10134659219) (lf 918836583665713180) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 963883576398102606) (lf 1515577) (lf 1515577)) (node (lf 140202699514015) (lf 7010555458514021908492) (lf 140202699514015) (lf 140202699514015)) (lf 3162395)) (node (node (lf 1946378253) (lf 774706001621647390) (lf 1946378253) (lf 1946378253)) (node (lf 4362592313) (lf 124804099702798) (lf 4362592313) (lf 4362592313)) (node (lf 811051) (lf 1153049057485979662) (lf 811051) (lf 811051)) (lf 3490135)) (node (node (lf 15503515811) (lf 918828888426643500) (lf 15503515811) (lf 15503515811)) (node (lf 5302231115) (lf 1022421580024102948) (lf 5302231115) (lf 5302231115)) (node (lf 958547) (lf 140752253567002) (lf 958547) (lf 958547)) (lf 94567060045852))))))
set_option maxRecDepth 524288 in
private def p31965 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc3c3354c538c5e1264797853895ab1f4c36b4aa3914e199442f851f09ce3f6a50cc1b105f527ae09882fa9153011c02482fa914f1844438c30f0cd1217e2c8885f10df15942f7485f90de1644629885f045215b42f8486f8b2221862b585ee90bf3f7c42f887115aa19ec6388861059a21ba438c5910be921be537833b13ed2186437887100ed217e42f8c71070e30f242fcfdf0cf6229c6388341066e27ac430885f1f9d229e7ef867b1546229c4548077059a28641998c7098a731c4629838518e23f8433d8a6e9fc32b5419e891c9fbf184418a866b02a60b6a7eec5c50c563e627edc6110cd215842b5856d0cd619e42cd85911986333426f84870a023f6c03b8f13008a11427edc59b0b22017c07782cd08a20f4c16e802703e53f6638986ca9faf136c367c05d0d9e1e127e8cfd10d993f561f481470a1a136c2328fd38f063f463e287709f9f0b3403b4fcd808a0aba38ac7c50e293f2e0aa80768f27137c26241778c5a11a427687930f3a1d043f683230af61a6a0bac177003a05d277ec5cd0c5a3bf27e4c23506760c8a7e3c2c51f8b175c15544f386463efc2794fc385fa0bdc082814d02653f062d583410d0d3efe3a187530f293ef633c86390bb21aa23bdc7cd0ef53c1633a81611e093eee3a987428f571ef43d54fb9879a15223f1c7e30e721a5633886950c0e0c7a7dbcf030fa93ed62c4858506e23b123dfc675069e058c7d783210b021efa7d9c46909d53ec633a816309dd3ebe1a78ece9e6314547984fad8c5617143494fab81de033a7d4c3bf0a713d2e3cd8f4a9f4f10342174fa587ee01da37fc7d10dfd3e8e3868fa18d9e0172399c7c50e653e7e3c387378f2e1cda7cec46909353e6e2d985ee9f331b1c34947b58f6a160a353c5d30d4d3cae31d86a68faf19bc31686968d831b043eb46c78ce61f8c3f386c70d821f543c68f2b0aea1a1a7cbc1591f053d0633984030b523d027cac2450b413e4e1db842e9f2308fc7964f8f88de13127c6c7e50f153d2e33984ef09da15e47a546998ce21a627c5c3cd09513e262e586988f3719bc3f187e70d8e1b043ea878d1f111b0e361879a9dbb19ec76e4f8989de13b42ba85ff0d013e1e125816f1f0b0d8c1984f2d8cf63cb27c1c67b06c60cb27c0c3551da53dae2d58f6b0d253dfe238847300513df633d836b0d593dee33d83651d893de633d83650d593dde321813105f9132632182fc8987132430a84c29eeb17542d04f73882a104c0144f718ce21a0479a8f6f8ce218ac2e286948a7b145429e4f6d881a3d0a7b5cf350d0d3da635886a89ecf0dbc3544f658a3214741014f638f661a4a3d8c6c70f62160a344c6891ec3160c3ea87e50f613c662da8f1904de0b141014f5f8d861e4a7aec5a91eb719c47ab86811eb31f54363878b0fc61d427abc4070b9619c42fd85ff0d263c042754f558fb21e327a9c411081e00a2780cf010f193d4601281729e9f18747a6c097073a042401447a98f521fa27a5c6050d253d2628d851d00510cc633d83309e8f18b434947698f7a1da27a2c46f098d3d0e2e08f169e831f9c360878d0fc61b1c3ea86810bfe13aa79fc6710d293cf628b85b70a613cee6d181851a313ce6065824506ce0aaa79bc64302620be279acf270fc51ea63e687a89e6708e41414f31877e14f2797c7ab0f7a1df2796c36306553bf6339823906b6058477e869a9e5719cc27585ff0d091a4e33886929e531e2c793c7e50fa91ca63de8728860f0c1c02e87350d9f1eec3674f25872a0f42149c0490a7e0a4c1014f238dd63c863e987088207040c30e4ec98c8604ca056c5d7016a02b42d9808d048e1682254c6411d91128625084a90c393c7e01a815100ed3c760ec81f28733012c1cc840d079d3c6e28b851b07713c6610e821b04dd11162228ec707a60e542174ec787de10ba222c4451d8d3c5e33d823f0b4112e60aa83f909713c562ed840d0b4112e6024821f00ed0c0e10a8383060512ce25c84b30c393c4e02583f300ed3c4608481729e1f146433c86390c393c3601980ac8e271f4c389475f8fa21d7a785c66f1e0e13bc190878b0c023c2636387d50d113c1e33787390e821b1c36187d50f2613b427785ff0aea1a22782c3250f7f1834278473d8cee16dc34645738ae61a243ea86c70e721efc18f857f0c1d15ce2b985770c1e0c7c3e187cd0e793b7e76f858108453c0e3f287389e031b043f34eff88b20ffc2104edf8b5a3b7a77ecee306453bee0dc8295036d3be628b852e9def1be43e286e09deb190c30e4ef3856209723a8c6710b96101c349860509d51b1636287509de33b2c3cc4eef8d0e15dc18f43ad875a00a2776c1ed00ed3bae0f88ee98a2e0edc2994ee78cf60caa770c6711dc13b6619086011db13b96338815b1dc33b8436387d50d0a17ec300869706423b8e3f3873b8fb21cea770c6710e721f8c19086070d2d3b7e04e825e9dbb09141954edb88b2143a76cc3230aee1a0a76bc6710f161e3436386c10faa1f9c34085710d253b560b1823909da1834193476d8dba1f443b64ed38ce21a5c3f386c10f1a100c2d68ed30c1213aa769c6710b9a08c434a87b38b061f9c3ec87b29da3187c2d486829d9f19cc0b183229d9b0acc2e6835507161a543a68ecb8fca1f8a764c5190bba08042a64ec787320f5a762c63d0d5910fe1ff83bf087d) (ReplayFast.packedGroup 6 0x3f560cb8d3e9f93101c2754fc38d961cc41614fc189a219227d9c239064d3ea63bd84989ed703bc0694f6984621e8a227c593089d3d9e1ca83d29e431544324469b8ce21a6a78cc1ab02e53c460219024910300ac44044f38cea13ca784c66f1ed53b561ac8ed48ae719bc2b94eef8cde3bba782c0452045314e28a8c529dcb100c7824ed99fc63f0a0bbc67502ed3b360248f18815b00cc05647e58cde3b623ecc6711d991f4e0748fd48fa318bc7d4432b8cf20caa222c04b08891f3619e8ee4887f171c21f47cb8a2a40623e2c6791ecd1ef60c38cee8f7700fc790428f80920a3a3dcc6711e111ede33a8fc88f6b19cc7d947af8cde3f023d6c6791ed11e9e0448f10864719d419145258a26149229cc5150a71079601781e483c700bc0f143a580620e921d3c031074d027e015809e814300ac05040a38056028a092c03f0249048e01f8122824f00fc0934121807e0482088c02d022102ee01e80ba817b00f405e40bf807a02fa0fdc04103f507e602081f8822b00b408a43a980620ea20f3c02f03cd044e0168112821f00b408743c380860f0a1e2c04307890f0602183c0878f010c1e346978ce21a5a29dc5150a751e863ec87a08f3b1f943d347778fca1dda009c7bb00251d6e3dd875a8e2f1eec38b46db8f761b6a397c7bb0e5d1b8e3dd86e28ee71eec3b947638f761d8a35ec7c50d791d863e287ac8eb31f143ac471f8f8a1c7a37cc7c50df11bb63e286ec8ea71f143b047278ea61c9a3bfc79d0efd1e8e3de87b48f2f1f343e5475d8f9a1e8a3a5c74b0eb91e263a587888eeb1d2c3ba47658e961d923abc7970f5d1cc63cb87308e431e5c39047198f2e1c6235dc7d30d751d163e987568e371f4c3a247018fa61c0235cc7d10d711b4e3e8871a8b071ee42c146d18f6e160a02ec6d300b91b2e368805c8d931b2c02e46bf8d920172009c6bf00251af635e80128d771aec00947438e861d4c3f78f3ea05b0d740b183210c1a19c419185810c0e15ec79f878d8fce1f643c684f09f1319c47c4431f8cea0c7a193c675064d0c8633a8320864b19d419246818cde1a02343c66f0d0d3b463378ed089df19cc27744eb8ce613aa276c67309d913c633984f08a4f144c29345298a2614a27fbc6791fed218e33c88629f5701147d5485f8a32217a815c5b31ffd216e33b885a9f8f08ec7e346a78cf21a9a795c6791e553b260238ec8852708741494f2580963c9279cc5e31e7140a62e58f469e3b086c78e42038092080a1e9c04b07a50f5e02583d687a3012c1e843cf80960f3a1eac04b07a91aae33c86aa8d5319e435446ad8cf21ab2762c6791d8907ce01b81f2816700cc05940af806602ba0efc51d03bd0e7e28d839e81a3011406840d5808a03522a6c5190a9904ce023813281a7011406940cd808a0332067c045019d02c601980b0816b00cc05a45318a2e14c22a5c5190a95152628c8548877300e41dc432d8cf60cb2197c67b065d14ce28b85328d1f19dc347468d8cee1a32345c6770d1514be2d7852e9ecb01247b24f1b80723c6a813c1631e0e3b3a35cc6b9002540961ee8feea047033404890218126168280fc3d30a3611de1cd861c88eb166412582490c3a11d423b8028a03b39dc2868e7e813316642cb80991e91286650c82f6a037393c1c48e2ca033171429d5017808a01241544fe78a3208047f34fb986c63dda72bc6350baa14642b08fb88987012c2614e1f8712395a189cd6f04fa387a188c3130621405631a84df0cd5296e2e685c514b5404e23784909b43345c0c28da0a02310540638098a01f05f40c28cf4a01b053c0a6866aa01711fc30e50098baa10342294311862201da803cda7030a3492802c6370ada0c4433450038032006c0b95001a00226c456881c11245400680081bf0386259a800c9d10392231a7ffc5d50be93ff631b831302520be2430c5d510c11ce633787388fc719bc3f14ffb8c46168c341c66f0d053fe628c8fe69fef18c443147258f7a1c927fac3bf19351a1633786849fcf1584319885e9e4f15842e885f09e1311a427647e38d063c9c3f1476b8f7a1daa677c17d030a33ba39ccf090e71128e251861c85070acc1414cad8b2a17d25b6c035006e2a8e18782dc914f081c61048839fce0172440c05d1fce028a43fc5d7048a0d8415748638ba61aa242fc5d10a950a0e11882828f171e2c3f287990a1d14be28b85650a5d216e551885b006600e42cd843316da220242dc863154600cc01c88a70ac2217c2cd85a30c4610cc01980390cf2216c5b6888290b700cc01c867b16da21fc42d83511ee11e963de87a490c72a8c01980390b3610cc019803910c62db66568c93083a2db27f9c6790cf60a541ba4ff188c6074c3b987bb0e191b363e286cd00b93fbe2318fd19fa201724c5c98b06b626427ecc05d1fb2078a5dbc7a30f9a1f6a5bbc14d00ed0a3e147820296e72edc5c68b770976063c5b94bb7832a06445db84bb17dd1f063c086f58fa21bd2307c7d90f82183a7edc1d11fb61be2375c7d30dd53fb67ef81d49fd713dc6614fe980ba027c7f3cad50d953f9638581d49e4303dc0914aa38b222a8c2fa46d79e421b5a7f1c04700920bf23e1c7cd0f86183a3c1c7c50f053f8638386dd8fa21b727efc7831fb71f143854aa395463f6a34dc62b0b8a11441dd869b0f5214e27edc6111e5f)) (q (ReplayFast.packedGroup 6 0x114c077844d0b660b9489a91431ecd453e18791478cee4532893c7d318bd1e1e02985b30baa1e1c2f9912703663fca893c5d5081a114418785d50b661e1c2f98053224e44d617282e110bd449e11486a3081a1adc33b85a10516451c03783ef059e099421947878cc21a8c2d986b70f0e1a3a7e8c0fb02413b1e04080bc8f0f19848a247618df204822adc6410a99014e20685d50a32145c30d861300a61984116856f07e6114422681b322a9014e2ea85b30be644d4029855b035a10348948045018e186c0d38f490e3f046c085455b8baa16cc89a85f300a6146417082290c26145c28e840d08a2114c89386a307de3b1c21991390ab619148a2455b881a175422885190c26449c1f783d908a610642ad40538a320b8420684190872454c8ab84530d461c7c3b0843322b23d9c35b8495097619148a7803f027a014c1f684d987d232a2029c4d90f0e1e143ab877300a6015c2308c1b041a32a2029c55900a632a23b0cfd122a5014e230805500a61d827e8d157081a44a4114804b01e2114c3518fd1061a01da7e8c3c90a091d860748fd08e3f08a428b851d0832328460e8cb5041a0fac5c380df08c21dc438f87610ab2191435b91592272301c0eb81faa2b313d421a51578c261464206844901de0a548a180cd1ece021c21951538b321034228844d01de0a54351837520b20cba89ac40d0baa44d4228844d0366454c30d861322ab1a8c17184c70a09454e20685d5226a114422681b30d4616cc7f985f30cc2454c33b86b6a2a706cc35180452252168414e837505ca0ca485e85049fe703bc14a8ff31e09454638c86ca8ab710e40d891510fa6306c6428c0519522e140a38041041a00c429080db0d961d5c2ad5151970e32846438c1d196a2f1c01e80df0062083409c8fd0a29f1f4c5e2514d8cf21ada8a4c1c912e144f6172861ca26f08a489b5135809614d42d985d5061e44f42f9822d07e615bc8a491350cf21a7c80f8f8f85c63e3a8a5c6270c3e192c3e787c90f561b0429c85710d0544d62ea85b3227a17cc29a830f07e608b42b7851705ca1adc33b90cd2269452628b91478d461adc33b82e5096644d289ec30f0b6610342ea913d01de03c422984350d46451627a86b6a27b14d42d985d5227a1034351869f08a60a548a18f670866021c1b880cc9ecf0fbc7b351438452012c2069129079201dc0a68f8ea28318ac7b79053227f1e5c3f4513d861e1adc114804b0b661034894830d00ee13d4763513b83ae078a89cc26703e544de132912ea26b19dc899c04b203d44c65648b310392257a897c29501de0b3a896c6231ee144ae0108f0ca25300e40198432a24f146c30d83d309f6114c0d684c4a24b0d14891c5ab0d0d448633d8ef4a23f3cd4342511d8bb607fc2a6511b821e446637586f6a22f176c2d05115811205ca889c08f02e5444607680b4a21f173479f510d84263e82885c61f0d0944261b2832ca20f0d841228330a20b189434b510382b20cba195c369065544063168696a1ff080417e50a382c6428a87ec5a90d0d43ee0828132a1f3181487bc57909d543d618782daa1e71fb43ef86990d2e15c4878c5fb0d0143b60b1834f21d9428e19b834f214543be31e83650d5143b619b87e4a1d716fc3464f2f8c6e3cba874c6252181437e3ca8f5f1f761fb486f50e782b208bc19750e58bb6438e31f83cd0a9143861af8696a1bf0d7434c86970af6181c19350dd86be436286dc5a30d0143662e686988f8b18f42f087c4a1af0c3c16c50d5847609ca869c23b0555434611d85a0a19f058c19250cd88de1872865c1f105bd432620385cf0885431e2018fb0a18b3c0427750c39ee61682860c681217f3cd434b50bd88ea0cba83dc5db20f515f62be84eaa177021c01450b98b561a0285bc16102ed42d62d5834504b5410e2d49042a1673b5c7a550b183e214c2857c79b0d2d3da62e78f68a15b092c19850ab8f2e1932854c6ed021d3e8e7d181cea14f187c81e50a58b3e09ca851cf07064142862068502865709141954f4f80de0ee2350c6a10d3e3d3c78b509f8b0213c284ec46f091d426e79484ee9ba337440ca8d72a13307c42dd8532a12f0ccc11a8322a12b178c2d0509385fe1932848c3451e111f361ae87cca11f0fac10c8fd19fa21182846c3570d2d422e7af87ed0d2d4226312861f20ed421e2d186230d01421604880d4a10708fc77350818492092c7bf507f81163c3283ec1e904dd41ee1e6844c8abf157c81d50798b560d0434150779dae13ac2ba85790d023cd434950759d9613ac2bc8692a0e73d7c2765071899a1922837cf350d050e561ca83cea0db40f422c9025a04a1f7a835c18f093541a62ec863907e20fe42a450678fbe1a02832cf5f20c71fb47d650619eaa13aa82fc3a50e9601723cec79d0f8d0ece2dc83b31df1417612282aea0b70bfc16c5059811e033282bc6c10f911a261ff8688a0ab055427450538c42154432550518d961c840fc504f893241363bd878ea097023c06a50498d961cc4160504783e20b62822c7450749410e7948682a083049437a86be9f2716e47c9503f811e033a81ec5a90d0140ee2dc83b71df140e67948684887f116421f50378c3e40d62d490231e521a02819cfb7064540c62de84f50d1540be25384e8a04b1b0c287502388d2406620184ea8d1319bc11c833d0d11) (ReplayFast.packedGroup 6 0x1a1447388f70c5213441c2864ca3c311a47fb8fbd11ee23d41df9156a3bb477447c51dfa37a23e28eec8ef23b718b42349076a3b33d7c3f69028a087410c81151d7a0de1a4a2fcc62d0bf2474445886930fce3d544778f970f7117e68e888b10b6e15c42bc85f923ae23ec31688ef11e211a483b88f90d6a239c47b91c388d218b4275878f1ebe1e5c3f691c30d2d475e2db84ff0d6223bc47588f923ab11a48d745f9a3a222c42fc88fb06d613fc7de88eb0b8e23d22fcc8ef0b6e170c2fc88f108d241dc47c85b10b8a23d42bc84eb0f1e3d7c3cb87ed0d2e239c8e188f723a715842f751c389a20dfc32645f98c5a470a2fbc5f90b0a17da3e8c5150fa1474647391cd838623c2877c6b121dd46ee2e990eea35f1a04871cf291f9142c62ef84ff1ef93fa631484d11fcb1a047b8d0570c913c563668fe4900b18dc22d48038b7a200627a868e8f3b022419844d588de448222ec5191e29116e33d861c86ef0ddc2d185a90b5623cc4748eeb11950dde47385b708b60ddc7b8445b8b6e1a0c3ea8ecb1f59020e11182ce80ff1a3c35888fb0c4a239c3ce869700fe47442db87e90f2e192c17f82d903e223cc2d291a880ff23ec473854f23a201fc2d290b111e501fe2a7879d0c4a093c478807f08ba116422d88eb0baa17cc16582cd0d2e1fac3f38f55010623b481188ee81071da42a78671100a200c400880711de100c8d784ef0c12438c47a85510aaa171447987a31df2020c1d083b5084601dc04f8135110501fe312807f0af2135434b479d86a2239411f91cc89ab153c478880510021fac3f387ed0ed23d54361841f08420e841f38ef911e6155c47784ef0a1e01f426a407f8a9e189433888f1100a20043ce91bb07420f9c77c88f30a26155c477869308061fac3f687a308421b0c03f850f09ab13540e68fe8a37746ec3cec62523361d9a29cc6490f3a14e2081c10305bd474627a88e8a39f3cfc2bd831ea39b0d2c77351cb8c7a1a9a795c5d31e5544fe89f8f3ea38743bc47d45b78b6e23c2357c3f7077116de2db88fb0d5e23e430f88f70d66470a8e4cfc9238f3d7c3ef8686a38b3ca427651c391ce16dc47d86af11f2187c47b86310d4e1abc47c862311e6187c47b85b711f617fc8ce84ff11de23ac7e48f5f0fbe1ebc46591c18b7607c439ec5650a611abe39e88f70d5e239a8dbc3bf18a51abe2db88fb0d5e3fdc1b8919d838622c28ccc6b10d15418e33c863d0c391cf631088f30b6e23ec358873c8b6f17fc8db919d11f2470447b862111e616dc8cc88ef0a6240642ae8f5f20c623d28e0d19d11f246fe35a91bd8b621a328ddc41f080623ba8cec61f0c4623dc479919d0fce1b042d785650a6207c446587af11cd467631188f30c3e23dc8db85fb0bfe23bc7ab86971f5a1a4c80c88eb069623d42e1878f0aca395c31985490ef623b41dd849f023e46728dbd1b711d146e611a88caa36f46dc47c85bd237223dc31091991dd223ca8dcc6b5206146de30f862311ee23cc8dac3b70a5d46ce2a7903aa33317ec2ff8803100e187c31088f911e619dc28b85b703d64664472868f09ea23bc474840309d63d7c3f686971f5a0d2c47a8ee704963dfc8d8c6410c3946668cc88ef0c3e23e431088f30b6e17ec2ff86970fce3d5434791af89d646b627a840311d146ae31e82f69dd7170477551a98fd61fa43d291a78f2e149c325905b83c2416a8d2c1f10b7609ba8d1c46f09d11e863d087c8a34309dc13981e9048200a28cfc637233b0c3c17c519b9d961a4a8ccc35111cd465e2dd90b096db15b45b68076a32b0a040fc519381b60e140c881cea22f0f4c1e78399222d4646083861ca31f021c0768f0d015e1d3c066840d0bc645ca8c6c5dd054d462e07b8110886f16142c98432886310dc2c58430a31310b421385a0a2e3092419743db87b60e3c087917107491b4e37a86d3024207e40c682790199461e2a084ad07a54616070802b007e03dc36486eb230706140874fed81f205f4087405b80b6016402b8fed09ad460633283f90ade14cc33284558b5e15ba227c44f08a945fe2ec86ac9d831434760517d80e213a28bdc4790c3945e603584e8a2ef083444051758b0a164c21a51738b8243428b8c74b0de545be1f086cca2db19042ee82010a9545ae2df868ea2d3191c182516781ee043a8b2c10f22c7003404f516185d618728afc089015d457604a8172a2b701ec05e80a115aa1b7a88cc10f2232048a8aac7610dc11d3e04380ed019d1a567658f030d291d363a7874d0e763b2c34a51478c260bea89ac675226a1e8c39f87eb0d2944d6301860b22533cfc805cee3063d3e967b991169f1f08940f94abb8c6e0bda3c3c19502723b1c07d86e10df2048a23bc0391f490a761f4850d01d23fba029c5d50b6644d42f98661228e175420687870b66014c22691350be60fcc14e82e51f1e11dc1e94a8b95762a2c19b8b229f1f1e1c7c7429d8baa10343c384530b66014c2d0844d226a17cc1f9822d0cc2012c8948541201603b478f829d22a945662e68a4aa2af18a42688498a2ab02440768f0d047a454e7bf8490853b024414e80ed019a16cc21483710d1e1ada8a7c6210c4a192c3e787c70f4a3b2c29285711e7d450e5db8524a26f181c18f500b8866402c21a51358baa10343c3845300a616cc2f6914f0b4244dc21985d5081a))) (q (q (ReplayFast.packedGroup 6 0x1047ecc1d71fb145068a0848722c945062cc832f228145965fe8c5d18263184017821301d20fac02081d7028e3f628a0c5170302483c5e98be30a422a6278dc715173b2e740c38181172d2e765ce817d17b5220628b8519124224742a8891e8aa731b406485bf0d1a166434786b10b1e146428e824f0cfa17cc13382cd1d9a303461082070082075c2a9818117e21c5627a915e8aa700bc65480e905fe145c28c8553242233148b48c9f03c60f7438987150d921d1c0e583488aa7246c4b2896312c225a41bd9140819316fc34685990d62186c127827504e600dc11282d5059a0b142a980c902aa12422a9c5bf0b3209d4347868d05aa1ac417f84f507423c6c1ec83f50aa520b690c86c88aa74854440892f240600b409f81150dde1bac2a9882981c203a45af45538a2e14642a9896d104a25ac2aa8fa08aa720a44b9882d0aa63e82414c5510aae20a4364492fa3f22592440c51718da484448d896512c225a41bd914e8193147428c82030b2e10cc90a80c917622da46478ca9184204fc070841d07c60104440892f03ee23a2064d21522ca03a41f580c916ae2e7462c8c13083a04fc0209176a2cb485c5d38c8516be306c09f83e701c24592064d215242e03a41f580c917462d6c60b813f22cb010410686cd0d921b645acc6eb22c9032690a85990a2e486c4b0891d125a209c286837b0386107422c807711822d845ac8b67127a3cb41f882e30191486e1f580e90a3248744b28973124220b44988553243548761f580e90a3247e42a88557123e20a4497921b839610743648b4924331bac08a5217805a00c45d15215a4122d5c0c28b9ca413061c90452138032017c05752119952143465a520f8a2e060419a8be317a61484565520d8c361242905c08701a148260c48b48a40f481c61c82091841481e10b820d182145a61f89168a40b32942868cb0a4072ea42868ba6972b2e9424b8b94a3fb038403e91fc8f83048c3e084d6a3ff05fc8ff52018dba02ea8ffc0e100fa063c8fec09f0daf1b5c0e851fb8e0e1bd409051f98a2e14644b1855112c147de30d848ca3eb039c7e14bc3808600fc5e151f387f215ba8f8c077014a3d228f7cca30a1a32ba8f5c46909d9477e16685f4a3bb0fe465547578eae1b2a8b4c5190a36129c1e94cab996e143465548a98c2622a2697c0351a5d407e30985190a3a0be417d836d04050ea602e874b07513fd63f3873b06412fee5fd8521188535fe6248389186935e63c284da98a31b348ef4899862219aa443c2e10cd103262c785970c3611440d9817506ea042c0648f4888af184c2c785970c361464023804500962264265845711123fd44434c3b98a20e2461d4bcb993632c424b8bca88030b142f843a38b4a0e8c20084229aeb06fc4cc4d7182ba2a426aed031125534be08088ab81123d2242cc1bf13a51bc60df89ce8d9f101c27743a782c22cb2088c6b10d4d013e2ef84ff1d89002601f80091a7d013636784d68013010c6b88b93172212fc0208d4f008635c45c98b91009e00240a6814f23ba35746ba85450c8e35fa004c04f009a00240208d4f008635c40238b9305e60b9c80f8d5d0a8a35fc32384e91ae9013e02680090082353c0218d71008e2e4c17682f31ade407c1008fbd10b222ac1aa8874809b00240208d4f008635c45c98b91097e47aa004c3a7008635c41f98d7f07e235d40208d4f001201340278d2f02221bc439b82e722d235721d3c0411a9e2e4c5c882f30c3a12046bc40518016013402884d7074e47b63ad8784a3d7011c17982e70cd2151480f44bf896e12fc30e51e98e121bac08751df8e16074a8eec07307a60e6c179861ca39b3b2430e51c381e23c32707c2811c1d455e2349156a35b0924773519b8a66089c77c48f581e210ca2fcc6570c3901fe473807f239a22c203fc8f511f601fc47685b70bf223dc8cd88ef23b6477a8cdc07f11da16dc35a91dc8bf323d447d88f100fe23b42fc85b70c8a0d8c8cd91e90d6e16c434788ef235a470a8f4c37f1d49466e2db88f511f601fc476862d11e21344326807f11da23d447d862d0f8e3b2c34985790f923d5419688ef02b23cae23484f091eb17e4479c5d31ef50dde8cd87c680ff0ddc47b86351e5623ec03f88f90b6e19ec8f390cd11ea145c7d688f30fce168c7bcc6c10d010dde79588fb00fe23e42db867b0c4a47a42a78f790fd21e5c32591e706ee23d27bcc67b1e563de447d51e9a3d61b0485388e90c4a16dc8f3903b11ea23cc8f48faca3d71f9c7bccfad23ce23d2795c5f90ba618ec7bc407f8bf201fc47d86b11e5501fe2d8807f11ee1ad434651e189be199a86dc51709a9232e28c84d480ff16c4346807f119616c4338867b23ce200447a88e911de14542e28fad080616b43f587e70f463d54117910309dd17e62fc90db23bd474e2e891d2a1cf06ac28345f9a3c223ec33885f911da19ec8f388f50a2a17147d687eb0fce3d5486d88f90b621ad447b807f1002232c47488ef0b5a100c27790e70f45436e8f088fb0cf617e447691e711ea3eb43f386c108de16dc321845b0a2e436c47951e98b4615448d451e78a3218fc86651e5892210a424751e38dc61c128f0c5f911da13f48e888b08bf3474445885f911f6174c1b584ff11e223bc47591e121de23e28f0c4690b6e3f243c78f5f0ef61e5c3ef91e10d66) (ReplayFast.packedGroup 6 0x3fde3598ff6a4930fc41e752478352463a922c08701da02ba921c0ff035a04ca920c74f06ce482a91fc2271e25215623e916090a721544298076a2df010c8b7523d802e006c03b4015802a006403b4f9f834a3e7a5accad516b1468e035806f234548ee01f818f1f4548e601f8137019148de116856e8a97176c2a55235842200bc0a280e91e213fb609f8feca46704240bc50fb811602342d04f9f895643ea184c4db1f3e0c22918c52d077148be21d80bca45b066c76340c9805a03220a1c02d02860fa4064522b834e41628efc5b523bd43ee0a790faa45303b478652278bbe1ab214cc61f0d050a3614682990b4148960d290fa84c3009c1e5820284b309642bb82609fbf07447ef84d6a447053c25581328d9701041f085370d961c840fd510d805e04f401f83ed2219487e09c80fb031e3f6c090521d896a041c099521b889240fa90bc7631f4200141e04c5181ce3142048c091051a03428f4d1e903a1482600f80d0a3f700c41f28fa099bb020405d47bd8f7a33740c08ce0a3e32324459835b11610c6e18d818903022d328b2c26f04ea03c40575141892e2f3a78dc38106f6309a5decbbd184e0e2461f4c7796be14345b04bbd870a0e1c61248ab98f2143463b48a78e8e06042a94881811e3d223c3c0db0f0d1d1e5f4850d17cd1cd690988aa8e37036c5c240698b7e1a3435a80688e2b3b2c34b45298c360e8424840a3883a03940514393826e0d2607b8120860f450464783e319510aee8b288a71819079e0a3813f175103267d086ef021d01a6127867d01920e4c03483070e2a1cd40f38529028a1d1c1c2888118722fc410a80e706921d2438d872f0e120aec8c981cf04f22e3c0c68b4781da200604380cc83db47ec0e741e78b7e16641378b9d03da16fc2cc81e71002047408d921323e11cd60648c4b0e2b0c1c1c980c90b7e1a3c2cc827504e6088c16d87152436121c5de4715a43a0c6e5ed817f16ad0c1e2cc85bf060e0c6c13a822304e50c6e2df830700da1c54347430781920c1c00d80190b7e1a3c2cc82db090e400c0bc8ee70356481422b43078a36145c2df868f00d248641c980c90b32079c1278c41168e03bc07882db02023d24243807924120c6c0a2830718da31841f68734968f16fc34780690b32079c03b8715026a16fc064851b0a2e1a3c0349219072616640f3824f05b604040a98f4900f2023c904831b060e31b462c8b5718c22dfc1f6821900620384323803d1e350c1e0c4838516d22d6c5b08b4707da0864183431b987e06245aa41e7806e00cc13a4069872603242df868f049e0194034806f07b20c6c62081e718960b6c0808f49090e01e4904cbbd241231b42a9892ea41319f41c283490e921b6c4408b6901c2027a5decc4f188e24bc2868c4483cf3104127920918da30fc10c81450e6a099c044915f1a5e2ff47a48429242e041462c8c5d177a1484074803f03cd1cd60a28219242a2d5c080802b01c23d24243808f18c22dfc323803d00ba3e843c4873509b60724184520998820624625920916d22d540808219028a0e147a4848b090e023c5ad8b61168e0c1e0188647007a036c1834c418b3209cc69782da86370f640378393019216fc3478599049e0c6c5ce8c41028a487c139917724460e140c08bf117ae2f8c10c80e7006213d4057808716ea121c01e922117d1488e0a283d900d201946368c2718b208641c480e70062488c7a480ff177a00fc7e1522384320f640438b7f090e00f463092219f42191c39a8308a43f0c6c064921d17b605fc6258b56a43b06240c08b4d1897099c16c4c41987e06045ec431b8b320cbc03a8393019216fc34686130a32147418d921b187e313c35882c51102080c1bd8c41189628641ba521b8b320cbc1c980c90b7e1a3430985190a3a093c33e921b0d620b14440820306fe0e1462a8375143231a290dcc6d17e20e1463685170a3a0b641a491390e922da436d91f581c2202e03e809e863716641ec8393019216fc346824f04de0784294867d0d620c6c3a3cc6d184e0e24440431b8b320cbc28885170a320e14440831b17e114a661f8c25189e0e1c4404393819216fc346868f0b32145c28c824f0cfa153c35885ed04e609bc8bb81e1044e0b6c2b7806507b20fe41f98d2f072630fc6238c25188a2f641c3850d0302246a1c9c599065e144428b851923ea0e4c1c2831b17ae0854405921a8727309c2a9838912350c6e1c283491242247447e891f124a1d1c31386210cea0c6418d8f6f0eb21fac3f491a90f4a1f0c2d2852907260e928fad21d008647d410a8c2703022f5a90ecc5b03022f928fac145243606046138c59071247d290dc14517ae2f6c5f1838323eb00c48fa521989ea0ee28bbc48b05b545460d281749e373e8439a8304819316fc346861b0b32145c28c80c9045a15bc2f683f907ee09bc16a84908aa731742868c60819303242df85990d1e163c28c851d049e154c2f98267059a3b3478d892f1102072c0e681c3243222048bb837b0e2a454290cc48b05bd45468b2914122a14596109820d17ed4546907851722ca305c5fb8521104a079e8a881e6a41f00c40178c00a2cb010435f86cb0dea1c6489d8bd317fe0b8c7e88bb8a2830fac1f38c849e373c6c2458715228207140e3917703022f4c5f3916517a945de5fe8c5d18264596017821307d6)) (q (ReplayFast.packedGroup 6 0x18ec27e8f7ca6e30d3c191536f8b664c2a4ddd27f137613e44de527f831a13fc93f536d881a10ca9b5c3711d894da61b8936789fa3b129b2ce9b070238f29b1c1b50d4606da9b0c4ff244d4c6e04a931aa6bf4624139535d823e126a9adc335066623622a4c5d90a9143462df806921a10dce31d85e106e54d663e7864886e713f41b986ac931f0d344c753198b5641e4159823126321f729abc55d22d94d5632189ea95f3154457c53538c32186c94353518c260d8c7c2816f1fc605b47a444758c8611d29a7d22908a14d3611882b326114d2e87d80b2a693176c2a453478afe182c18f534582c6056c4af53438c6e0c3c3364987930e06fc47146d7831e1b5a9a0c3eb0d994cfe31985488d1316a42e78688a67b173c3d1533b83c2096a2a6c04900961532138c59f04e11c063808168a6730564883533786ca420a99acfe103a11b5e03e80e102fe1b5a999c0f906094c5628a9314a6630584995532f86da43fa996c36d1e6d4cae1a6823906454ca62d38524a64f0cd411a93090702425a992c5150b8e1e8a3d8c5c70f614c8e27893218b020c8a98fc08902f14c76320820105f54c6e8a98178a6331c9412e531782c2272298ac62f0f854c4e19a895ca58f08f496353118bc20dbc762530f82b6058c4ae530d866a0ccc470530b881a10d2984c09d0b5a0972983c07100d60b3a058c0f101614c166cc81851a154c0e11482cea60307a413a4397872e105a6e0cdc9032a359a6adcd5b1b814bfe20384f0930b0cfc4c2442b86ca0cc42ca8f7a884b109421585a0a5fb25c40df89d499d3061c0c48ce8a5f7100c27852f9a1f602ba97bc23f065d4bd68b2808904e94bce07880b48a6335940ca8dc6875b16e477c83ad0a614bc61b08edc9ea300847a852ef86ce3b72976c05d0eea117a975c21f04053ac61df8eb0a5d3053c099518d8402463287fc64121fd4b9e139924521a54b96023804503793eae1538fab055d4b8e95d8330a5c315d427843ad83d60eb296fc7ab0a794b761ab87d6a5b709141b38330a5b310342d99009245210d2772c3570d31160e20185830f463eec3c88ee4a0c33d1c23490610fcd4b5e7af84eea5ab022405952d38b6a17d283ec23d20f9077e0f481dea5a3053409952cf840219048b682f70a9e0bfc32552cd81fe04ca0efc24303fa077a965c5a30c46149a964c2b302fe0972963c1e903bd4b160ae8f4aa5874aec8b852b58faa15ec95a52c1847616d42d052bf82c61a6434b857b0af2181427952bd895245b41e7c3f3079d4aee00f802302e54abe00f823d22c91e76059808b0f391c9e39387e0a4eb41bc79f523b866a4aba8f6c13924750c260a4830896db15ac5b64fa58a323e9285ec67b21791a6e28a869aa3d30f948f64305827e47a209dc13b06091b2e10686ca9883161c62052178086485a14ec147053911d633d84749dab19d476a5155833645527edc0fb1fb549a63129274a4c704e493151fd82fe47f28c2c1392309464e0a29192a30308b48c0525b81be49a2917c0df245d47fe09c91fe8e6b00cc39a5183827e460a8adc0d922b5414e3139052a487089c92d40178236005a920c0ed248148c60a59242a4370fdc918513b840e44ea900c1a9243547d60bf91f495770c3c55d47d18b8e1f428c3c3f9230d4476320911ca273088c89c47cb8c561f2a3ddc1370f750a3e10e828e8f5b174c3d6472b81ba0b04900872a91cb01fc4725229810e48a2004c03d0011482e076920a809f0dc4027517f8c7245fa1cac3ef0729216e2c4885a9e4b0fbc7924f1d806e3c7295cc5e301960aba6adc1951ab54ade1b28ee6a1ab0b1486a46a78c621a9a95acf03063d0ece2b383b2a567058427750ef8ba643ba958c6b521d54abe1a881610e860c8a956c46909e54aae1a592a98c7a1aa2953cf011e7d4a962b8857722513f2e1148fcaa4b70fdc92d44838906187281fc1a1207e178c82c503f834240fa951cef903e54a8603a806f0bae0b3a048c0ef01a2024481042a3848e0a8c81045438442150c329856ea53f06a481f529d8baa17cc2c58452a53716d42f9529980621d64366800b07494a5e0789278a52b03bc82c476d8eda117a8b1c10f049e458a949c19119b94a462c2859504dd4a3e397870c812b025c04a85a0a51b025c20b528b814e00a2944c4a70a054a1e2ea840d0b6616828f6d1ed07491a9e35986a6a50b17841b986a8a50716cc2069009051b0a34782c0ef1e09107e1ff841ea50318543355155a45a03ec8aa51798dba1bd405e800d02410ab60379178854b0ab42ca82a4a4ff26ec27e8afea4fb3b9c2c6868ea4f70cec483527981123c3293bc5b3045611dc21752758c3e475a939c5d10a9149c61df855118a50d2607b8348a2cf04dc8b34737897604ca182c3050e6e0482937c3cf0a960f4a936c07b24d93ba62dc8ee8a4db036405046d78dae0282935c3f100ed49a6040922ea4cf1d9402e52659f421c340e8526382fa063c0e852619f4209de37d812084db09b42c68276a2a7042430e4017803a006c00b802322a5497e37b86eb24bb04dc8c5525b8a5a15ba8f6d1ed09ad49661f983d2a4af0fe42745255885202ba929c07d0141494631d84f9244d446e1ee83c09fb704e40c78fdb02451cde39b86fc869304dc88d834887b710741ed524f80f6036405e524da32204ca925c2f10c39) (q (ReplayFast.packedGroup 6 0x4afc8968b2d15e64bdc0ac91e708065084841508ba11613ba95fcb2d0ba62d042e88b390c561754584908306964bdc0ac8407257d44b68418965225a2d041b589cf037e2b3a896c67b23ce44b459f806927b144b6841834b27b2146428b8b391666168c89653d9a1064bdc596834b02b208fc33d92871e862c241fe92bea56b4bc452851e78c5618b459c91e716313ece277840309ea2bca3a1c60d0c0a0d6c3a18fb2a54b183430285ff066e0d4495293d9256a1a0a9f2d3e512220d0c5545479806e00d416e4fb79f6e4fdaa3bc3bb22ad51d60fa83bb0ab549c62e39270a8e71034226547189fa0dac9d6546f80823f62a36c1c3038224627cdc5d31f3551ae2a887d0a19f058c867860d09d951a6234816309e1519e30684f08a7318a41df85c70a7151963ea8ffa9f8318a47e0546387e60f427b4c5131ed143562da90d4849b076c12654618d6e17d2a2fc33d1249517635b940c873301bc1cc88f4a8b7153ca2cc3bb0a91515e19b835124e914e62a885389e6707d479954558baa1132a29c0e701c2097283acf8d20e950de7809436a17f189419b8351217d3fc60a380e91fe13da62d38f68a8a315444ac4a238b96173451150bfa17e3fea524d16d1491513e0b08f4aa89b0d5486c511d8c5a253a191c359064541ee1ad86989c370cf44b2463f9c52359413e8e1a825f0f3431f907b223a04bc7b950f39ebe43ca89bc6990d2e15ec89b544b84721aaa785c33d1e1551262b785f6a52316d494885f48efb1df424f544786a22b3aa22c34112413b567c68f031da9510e19b932b1f6e0a62a20cf29271950fe098863e9e670ac4799543d8b6a0b142fa543b8b663e52a1cc7d5046a1ec2a1bc5cb0d254a9e95387b8a85b101ca1647578ba621ba2acc7570ab150d6226943387e20f4a153c1fd04860a9aa18cf4121e61a5c7af8605203121be2d7886ea0cf1e6c7a590af0d323d7c2fd857120cd05ee082808f02f550be6be81951bad50b62e59060a8570eec22754298d624dd2a13c6370cd950961b893a6a8471acc9ba4a9b8c4a1a4a538c5d326d1242e538890b153545d68ba8485086d1e4e23787928047007c0118178a84313bc1a5908aa83f032c27d836d026206f2485c1c912155076226845101961412a0dc5f30bee16c435b541986ae24427ecc2071fb1498e03d80ba99bb065406d92631fc23372729c3811ca5505e2d994158d6e17c2a09c0b325aa092c19754118bce43ea382c0130e0a05a2a07c24508b950362ea8f9aa12b091484a540b88d23f22a04d37b0fa92ede9658bb7210d3bce04d8ef2a3eb220c8fa53df8bae08ec16293df04e5501e19a833311c5501620187a29dc70d74771537b8ce64dea7cac67b1f29500e33b861ca69b0cfc9a652e384924b8a986c3372619464e0c09192a77318ac9dc54018b664db29a8c59926a14ffe35891bc8d4319ec35051a98c4246a2210c40308414ff62ae903a8f431e8482953fb827e03228dcc2392371152631c85488f8748a47b3936c8aff1e3c3ca87c31f7615fc19253f99eaa1ed224ec043007e127220fc459083d4d7e2d885d70cee01a48b582c504764d7a88cc0f722314fde11c831ea7cb0cd419b897c8c7f18fc9f253f5976e1a029f9c2c5253510062da85d708014fc62ea8450a6e717449b95071a0760edc2a790710919430e2ea90c2a7df3bac4b047c1827a1f029f6c5130b4a19d42e682390f454f8e0f492aea1a319dc8685389a7124f8a058d1110162105422953eb84764b9a95fd0c527c540b64918161158d3bfe0bf8efe9dc740b477192bea7d308ec2eb82c5054d1fbe7dd87ef0e823d7c2348f3f27cf15e427853e5879a132a9f1c5cb1e7d290e2e68a42a7c308ec15453dfa48a0aa2134c26304d21682521c5cb1485432605c90c8a7bb08fc16753db867a246a9ecd2a524e943462f190d0a7af05844e053d59e6a421a9e9c5d526f14f462da85f0a22706a48894f7d8b32165433d8f7d0c76454c8ae53cf84523c7a96fc047008a06d22bec7db0faa1f0c7c6857c8efb4b7c3be53cd8e860c9a8d2c23b23494f2e773858d0d19419683287b8a79317349e3c7b91e023d1a9e2c09502f14f0e78e82faa69319049a4512986b6173411c9128a67b3c042764fa383223e8a355c40726791aa631e86a90d56177c28148638c7a218a7d4cfa90fd14f062ca8272a77f16bc77c53bd8b5649a29ddc5b504e51ec628a87b0a773171429e5033a0661a129dbc5171e3a0b6242cc85912d14ece9cc93b3120d4ed61a88ee0a7670cdc4b353b1a5e617d29d7c63b0c3946662d89198a75b174c35653ab9d961c8a9d4c037006a0b7a9d3c5d31d894b360a592cca74b0d5488753a181664b541258f84a72b4e549d053a38b621a3a9d0ca15068623629cfc55d21c94e7606582a483c70b4c16886b90e22078a9cdc16321be13b29ccc343066a2a7a9cbc23b0b6a0b14973539586820cfc4b353938baa17ca38ac7150f8d4e4684587b8a71f190442f534fa69e4dba10dc21b04054e0e2e69382a71b0d0c342538b8686241a9c4cf011f914e1e1aa8a26a70b06f40dc808f01a14e0e2e58a40a23f17341aa8343223e3cfa7cac5d71f294e062d5834124e94b062eb92c0a6ff0d441a68a54a6fb036c90f537b8a2a101c3d85379a50640aa9bbc37125514dd631e837110c54dce2ae85f29efb) (ReplayFast.packedGroup 6 0x15642cc85170b0e1464187827503c20b5490a897d12e225dc4bd87a18f424b2aa3ccb69179e47fc5f850578532415c829531984e607ca5eccbd707122f6297ecbb5032a2dd28efc221040545265e98bd704a62d32147c28f05b142f60e08ad2989f0fe45284c41843a3d925c8c66d0d6d2df62f68c6e956f0ccc570479f80de01b4528456d986a30241298b62851f15b40f080371152156430985170a3a0b6c62082b1290e088c0a580ff03e62fec7a482c51eca0bdc147813106ea42f40478b9122924bf40ac92cb0f3e1d747c687db16fa2b243678ab696fb3fec1c2834316fa313a8a4cae113b606fc4be4c418ada078445485590b32145c28e9495225a31041978bbd0a2e2b5c5708a7725961d743ed945f1ff53bb692186cb87f212422b6c56d023a0b6a2b6c6130ada19ac33685ed0a2e1474896856b006e22a416d811b1dd915b6454858f0b0e15b42f99487029e13945fd456d806e22a4309858f0a2e161c28e856b0ada44b432f91df0bea01dc80694868587085407382c28927186c2494559a292524c309854f291e19b432288a90b1e161c2f99487029e1b2c9188bfb0ab2122416e4fcf86824c625fdc5170a3a00dc1118fcf03e515662c785870a9e17cc45485190a3a156410e8203059251e403b455997f6153c1838558a463146428d84af07a51b2e309854f291e524c272866c851f146428e828f290e22a4309851722720b6c07f92cd24622cb404c45598432483c0a2949700821b2c6028c0301d214dc2ac46cb8a42075c6428c8301d21b2aa4bcbf70a42305a8a4c51715ae145c8a452fda5fa2b5a61fcc610c8e30faa49c6b729252be657c8afa9ddb3d242c3851b2342029477654958b0e163ca0a4a1b943a154450d54938a9e52462c3858f0bdd523e2a785870b1e17bc18786b6a91b145c1a18970a9172b742a88ade90b34dec42c5489924a4dec4b454878c26146428e82f9051e451aa42c02f04223c52a41c1af244552060c38bb1090e32fa9fad3f50a4951fe0768076a8c708847b254478a32146ca315149a2922cdaa1fc22303e54f6617682aaa7730fd424751f596b62f8c070813f23e94eb60069182910304144404b918b1e165c0398133079211425bec5190a3a080c309858f0b2e145c47d856f00de0fcc9158451128a2df405c8b2d11912df65be85ed17214dee0e181c911914cfe4bd89710aa225da990c58d0b2a17c297fcfad0f524ee288fc61f223d3ee62d582989d7f3afc2868eb887a3009c0ff83d09e6f4bc41b18fb91e6e087c7b284d4a5c30cdc343508988d2422295ac9e3013a23f2935c06100ca1a9c274863b08de132a91fcf550d8240642ff903ca3cf17540258045081a1142790c6271e41473e2e58a9a8bb3176431c854ca0df158499f500b806e48fa7d9c3410b560d5488787e70d821a1a265c0470096132a7b0c0af016a16d487d4e1b809649aa6b6c673239218243554b41867608d41ad8b3f8b9a1f8a3f7c62d0fdd2ce62d583450d052cce19e8ee0965b0bdc0d182fa8de307d43d586f0953b061468249cf832235b24b2c46925fd1f2e7b787a90f95227635887c48de318bc44e43a7965a1bc454e896502c2273c59f83a71ebe3ecc9d14b1988de50fa579c3510c5a11a419a816109e21fbc9904acf869a38ca18ec4690cea4c5418e937a9427144c2d18f611ff5273e56789cf14262bcc5388b18959f1bc454e8acf066e0e9c7af81630f7e3eec3f086850d0e17fc97047398e720c92579c3a71ebe4f62191c2390645294628c85170add284e52885a90b4616ac5798b331dd6284a528c6f1153a386c5a086f1153a511c5a0900b0b8a2ce42e68a5126ae2ccc311906ea0172d0433e86f1153a1f8c11c823514a2284c2da82c50bae5182584c3510fc71f8c584860120152c2679f85fb0fc50e9e3f686f1153a2b3c1d385b516122cfc87586b116820d447b78b39239e181c9d28a5126be08049ef51cf96122cfc33b8acf074e1fb487586b116821bc454e835112ca0cd43a091e7239d2c263788a9d159e0cdc1d387df1ff62ccc3438eeb0b522bca368c33b0b5608d43a087df02c21a0c3008324874f284c3688a130e821bc454e83330fda0e9c528834d27ee4cac30393a516824dd44e7815b12c90e9e3a086f1153a1f145a08351212e0e9c4b246d18e821bc454e83330fda1f7c11a867528fe294495a8b410d622cfc83c85ab1ff617f43008b33063e4d5c9d68b3916122cb42e384070da14ad63788a9d06a24ad2a3fc6f1153a0ccc3f687410fbe0d349fb86010c0e41e49d28b3f0d622d02a3ecf5f0fda1e547dd947b86a244da9f3c517048e3dfc83153ad8de22a741a7804f139d44b611381f28de351f47c186f11659103e207943a9137372c0ca8d688de32b3c44d8b4112ca44b41b586f0a25b226c5a0863d225a2cfc44d87ad168144b64b28acf11362d040ac912d142618f49d687af0faa3e34276947b09de11a420389baa0df41bc95a489b91364ad43f38f5502b23d2c2778b3f0806200c57952b59f121a6434b8fad161217343168b3914a23e2c58c4f319d963e3423493e71e8d22762e38f3091374ad444d8acf06a6273c9a883551682418c1a5889d21023b9aa3ec9cf159e06fc4b2547b82ba13bc276840708d22c249288b18a7b3502c0278b08a57f0224014512da25a4cdc5a0512d8cf6))))) (q (q (q (ReplayFast.packedGroup 6 0x30040f9824f18b20de415f40d38dee034c29bc2e705c22f046398319832e0e4a06ec5170a3232141f48307190e199491b40d3982e3bb4645813f05c631cc38e802d0a2e14747bc8b7d200a323c667905101a6075c6008037044a07cc8418c5906322e0406e80d920ad0c6602385190a3622045f18319121614dc641844903f712ec1eb40d3a32a07ec0fc8b810a6e09e40d780d30892320a802cf7905c631cc0a6804700821c7411691dd1802075c8ca81f9170209e40d780cd010e00545ad83d9200a1b228eec22d0a2e147401b807707b2321436480e501d6415e5ad913918592df6104820d185a2df46474f79829a011c0378f79040e08246008bfb18593de606b806f0082145c28c86c9199e323c18792369ddb305c02086f7005a184c5e082fd026e03dc1c98125092a414c616820919163de4776819517013de630986170a3201bc06b91331ef21b22776c0e7031e1b245f18c8524023bb2829c195170203bc14a922b031e2f8a828c041041a1b22822c041007e305c1738bc0a00b03946424fcd8082300490781d720a13de66428eed87ba320a667c3d9154e0f849188c8296fb17b46484b6b810e470a5a9c8a718b2093c0c4809e967b163c2cc93d928c52bf60c7819116e127c64f880490b1e16641b38fcd13e100d601a851d0a36023c080802895f34d1498b88c8835b06b40854ae18e0e073a56bcd2f00be49e255bcaa91929136626c83ed07d6328226cc4d919692aa6654853718352a9e1f383ed190d287e12a825717f127c645092da93d734bc19748a182da05bc7a44837a7ca29dca2f8ae08f9f06ac19745278a4e287c471833d13e1149e2938aa9068a2442293c33b156d0a3e28e8517051e01a429386b5200a07cc2c3868b0c261f3c450866a8f9f0c3c29347a181e2005478645278a4e1f3c3d0828f00d220dc4b4858f0b0e17cc4f58553280e24449a8937a93d7184c28b851907f248dc528807104424dec4f584e88f9f1f3c55385ed051e1e84293806911c625a441b937b26a224441998c6c954f1e843e78969199e477452b4a6387f2295a456c18502fe2e5a3d0c7cf0a4e22b43d08c39070e31b23d0c527115a2ef429387a1051e01a428b851d225a14644c39181039201a430d8a17091a13d419f80b514c22bd250dc58f0b0e17d2456c7cf0a4e0a3c0348a1b115a295e1158a509437149c3e7828f00d2163c2c38a1b0bde0fe46558a1720624bcc57a809d16d5286e14780690bda22b60e48a17067e31b2453c5170a3a50fa3e7c519114e22b429385170f9d22b61d385511679229e45385268f43149c2c785170b0e1464037806d0ade1e842f9806f0a32145c036851d051e01a40f985970b0e03c44538a1b115a23d457c8a570a422d6c12b8c5894af30145a7841d180122b62cb85170b0e146c90c84350771229e28b8519166e1f3e0e4933e8f4301bc28c851700da15bc28e828f00d207cc60687a101e22da43e78a57142d1f3e03785190a2e01b42b7851d00d207cc9088cbf090e0b7a3d0c06f0a32145c036856f0d951566602850d180d149e3d0828f0ab22b4c03485170a3a2b7c28c8ad729161b2c896862113fa169c56e887b124a0b6416f82ff20a61f3c3d285270aa6229c12882571a5e2d4a3d0c28f0ab201a428b851d0a321b2c89683f9246e0b62365c58f0b0e17ca2acc5590a32145c56b948b0f421b2a450c48705b91e86492948118d91b2e2ac85190a2e2b5ca45921115a5156628b8519045615bc2f683f919562b4a147c28f061e1564570851715ae188c2d1851915ba0a3c17f8adf20a63de43e44559a42a1adc3658559199d1b2e90a86cb0f420a3c30d85170a3208b42b7898707f22a9c2f68491115a34bc2cc832f27ca31ba365c7a1051e1564365830f0a2e1464531822d0ade01944508b7d154f163c2c3946094c731b41a1883b11431664697832f27c91b2e14786cb242a22844c3c5170a3208b44c34a5da3ca0ee2501c58f0b0e17cc33085f48d971b2c450c7a1051e163c28b85870a3a0c3c16f913928291b2e14786cb0cca4832365c28f045a1b2a3d0c28f0a3248541858a0305aa1e8492186ca8f43297414788a1242a280c0f082ff0ab214646368337291a242c3d08aa68d97186c28b85190d9615ba52ec5870b32147428b828f114248541858a0303e609cc86a82d5061a156428c88ad1552298c5fd834d14ba0cd4776924315f93bb65d88c7f05c60dd45e78c2f831a0d2257ec51d0a2e0a3c1858a0303e6161c2cc8273061a22b45fd82d50c361b2a52ec61b0a323bb46364a03851e228490a830b0ab2165c28b85870a3209d452e856f07ee10cc5018a1f15522bf41998a6196ae316420e8c5c9407165c2c3843314c22ff45ab8c5918ba1074501825316fa309a530c337068227c252ecb69181a31b412b8a1f066e27c24c3c3f70add09d62cc858704e9228614785591142019c9a8830f00de166428b85870a3248dc5b48a5d130e0b341394a5d80da145c28e824f03e6303452bc25718d92286978828f05fe156428b85191142093c981921514c20acc52e8a5694c3145c28c851d18722d4c1169463225a15bc1f983f707f200ac0708c1117f20f646178c2d186601041038c31071e051c364841d208929762d38a6314ba29841a09056a42b0c3c14748a1a42a20dc0e488a0a42b4d444c3828f05fe) (ReplayFast.packedGroup 6 0x87a5b8cb71170331cc5f54b718b0e314434782d506f213648f7858f0be62f4c5b88147195d2dc62c78587006e17cc07882290b320cbc34782d517022dc415d8bdf008a49141d88f1e97bf2de45bd8c8316fd2dc607582e7243e2dc25e9c599065e2fc45f48bd317b6051c017821319062f5407582e116ea2f7c01e837b1e29320e01780411fb23c541a08333121d14de023853698a30de42c785170b0e14742f9913905b12f6600e80390b1e166428b85870a3a17cc5ec913923860ec48b24bd9803a006c2c785870be6470c07882cb00ed087e6578c09043e2f221bcc0370a4a047428b851b006e0fdc1dc841923de1464657814706f23c947b38439092a328c5ebc3e908be3f4c26b4379993232bc28b851b006e0fdc1dc84190a4a47bc309861b06f22f5c3878be7021a34bc2638bc5092e22225ebc3df0086051c0318205045a089c1158d2f17ae2f4c5ec802f18a201340c68495092e4b345da4379995e00dc29291ef06f231ce0c08c648e1f294432287d286f305641ef8043028e145c28d803707ee0ee420c80390a3a1c3c6398a510c8a0de402380ff251611da639c205045a089c1158c45180a31cc618470f87be010c0a385170a3600dc1fb83b90832146423287d30ee21dd432287830e1e15bc92184d703a2081424a8497031a1b34966802f177131ce1c4802f1e2931660c8925a86f31f4c5f38c9506f22f12608c20718210b0e1c482c29887063c5ad4c2d828e04e45e34c17892e0132600c043008230625f1c147028a311a5e0c02f00562d3a5c0c03d006e14640c88b8103a209e4383870d0dba3b1c21c8f2517463e840178c0524b6300a5d1c2051eca0aea5c0c191266a4a4a38dc0e90e352df62c78597241603340d9844c96d732d48a08c9e96b703ec3e046618cc2261a5a9c22d1e3d2a9e654843b193d1c8609b91188dcb1c843724a5d86761a0a373c61b0a2e146c9dc83b888c71b9c3ba846293d700e42c785970c3614640258f251ece0264229848b0976042a398c4970f811cae31191da8e3b329421d8c9a835b188c0d647138a2e146c04484291e9e4952086c047020a0432292c61b0a2e146c1fb8a5c86f3125c7ed412789ae1e0437a81268633184c30d80470096131a128c0452175087e8868d78833f0e24628418384fe1caa01bc037033e321a01bcc85192200dc0c186b30a1a0e9a01bc1831916145c64886a318e600dc2a785ed0d6230b4642819f190e14341c08acb15a218840d6c5a327e900de647819f190e060c6458c910d4631cc0d686130b321ac495b8fe318b200dc27b8c88806f321401b8ba30b2e161c2198d2f0a1a0dec5f191f902c229b20cfc0371746121c644418383061914147821f033e0c6464885170a3a01a48968c010a9e17b46168c5904a2233c46d838306f2453a0cfc19f0a4914de07f8f488a4b060c32283198d6e324210fc21f19110a762cb842e843f00dc5d18487191e060c32280371746321c55386471922310c82282d51802483c1099145191613dc034821f063212542808439053a321218cc147009a035c07080b516b5060e6488c8903061ad401b8ba3090e13dc64384190fa632120c1c6b700d2067c62c803717461664417892111be0ccc0c1890d13d62d6a15fc0ff29050956309861b0a0e14040d784c6835b00dc5d18c89090e321c0d6821f8a1a32120d6c1ad1916145c28c8b2916562cbc31185a31922421c3ee87d50f4a3b2c2928fad0aa20a3c1d386a31fed06b601b8ba30b3201a40cf88d718b2060c5ad8ad7065e24141998918833f01a401b8ba3035a2d6c56b819f17c506b60c48c58833f060462c4035808a00d20c5ca07013a2b9a0c1c25704aa30044538c2c821b147428d8033257d00de01b810d05b503ae10e82911ec9027e03e80e3013d037603d809e81a70a5491540678dd63fb201bc0d30e260434016861b0a3a146c06e819f182e01040758037185a082409f818b18e6087c13c827d170201140338183006603b40438029035a03320c1c067033e305c01b8c2d0412010406e802d16b6060c8fa4067806e30b40cf8c17005a0104069871301d6082409f80dd031631cc10f827d1702011413c86eb0a3a146c915808f00ce03b40148b5b01ea460a10fc0dd0d9a1cb4160838718b1062e104804104f60e0482441838a2e147412782531f1e300201bc0371702060c5ad807b01a61c4c0cf8c1701d6010406e8c8515aa00b409f8b53030a300493682070d9a1c2c370821f0332062c639421f817a11640e8418ba0a60b8c5e041838a3a145c89c8c01033e305c06987130dd6316489d824f238602245f180f90306044a01bc0d30dd6011409f80370066021c7a480f518b2061c0874037833e305c069871301d600dc06e813f0dd62b545ad818522c6300410380ef04520b3c13c8fcc806f011411480d315aa145c28e803703e644e41278b5b18b2062c5ac880b026e2f8c4408bc081d7321428b851d01d6037c0728c2d17022d6c89c8b6b1802093c89d419f81ba321410f8f65033e03ac06f8c2d05222e0206ec3d901b9067e0cf82e7178204dc1708c73208a00b47d086fb0631067e10f8f6504f20b8463982e71782145c28e85370dfa1bec39886e3057e30b41488b81033e498c05f8b5b087210ec89c8c831802511c1098c8e857f087c7b2827905c231cc28b851d041e)) (q (ReplayFast.packedGroup 6 0xfbc0f382e104060b9c15d81f322724b9a15dcb99180a2ffc5dc8c030a1a03dc0cb873083cf145c28e920722720aea02cc00500b6083410f847703ce306c286805883cf087c002805b042611dc10282170612015c17381e68613166428b85870a3a4c645fc41e78a321474101827905c203ac03c8b99169e2ffc5dc8b79032e498c77b839280f3145c28e90d503e5016603c805900ae081428b851d1736481c5a882bb177606140f9824f16b247fc3848bd503a206540cb8b7b01a6305203cc05900ae081428b851d05ce2e6c5a882bb03e6093c0c28b590e1207541738c1306f60b8c60a405b843e001402c8057040a11dc08c85990a2e161c28e9211176201e40f9824f18da061c02d8b6904e62d6438481d103aa0dec63f82e3179e51e40ca8b8f01a703bc069405b843e2ec408c8477000a00dc908807918da061c28b851d0a3610a489c83b91872481c1f7838700b60b9c5b5407980ae00dc15d8ba3181a0b8413c820f05ce31fc61c8bcf032e03ac1c98b8f0df633743718bf124c61c4c5b4405d996a084c6034005806e046424580051752079c23b8079078e00dc08c8ca101d213642928be900ba1c4c5b0405d800a00dc26c81e717523284074847700f20f1c2928be9005a32d464b916f0e16017401c8185230a07445e3804711020b8c5c3819918f101e602e80370232001465080e908ee0bfc26c85170a32146c79283ef08720ee424584190852079c5d4845f16c20c240c28771103e1b3202ec005006e046426c8519240a01e45b0805d1ece12ec2458bc7230a480a02ec47705fe01e4184800516c2328407484d9078e325c02e8419001b00dc08c848b03ce480c364818515aa028400680c880bb00dc08c9205194203a428b851b0772122c03981e724061b2402e8185230a149456a876501922f1c3a3800d00224894050849508b2446a03cc0370232001465080e908ee136428b851b091610a40f39203077201bc1f783c70a4a457c3a34005806e04643c480050a1a11dc01b811909b20de41e381470a2e146c03c802d0d92017456a86eb0eca0f641dc806f110a14943a383c522be2d7a1e2cc95230646140088bc5078a0b9c55b43d9806e0464286841908521d4c5af4079800a00dc08c848b2405001623b8037023213641bc83c707b2051c17f85170a36001420c83b9091601cc3ba807906121b34026870b092a118c5a48b95175a48944568b9703a2064c1718ba088c70f1c0a382ff06123f5c02680730a4a125423191f9030a2d7424b8b4b244a2d9a231cb4d115a47e203cc119006e136423b83790a36145c002841909161dd43c183b900e601bc1e381470e264914057801d00f2118c01685250d9a01345f28b750dc2125424b922f176a06340994463974a2e5c5b7843b08c631623c1c3c7028e22145d3802d00991dd638d92451051001601b81190f12046401b84d908ee0f641bc8005078e051c17f87830fe60c2402e8775091611945d347f581de4a7a3f9c037091610a45d38ba5087649145b747838232136423b8379078e051c016805d0eea013423288848ea70614376d3ad0141136e0bf9252861300b4017802b06122d221e3cc0105ce2f0a002c147006e00e428b83c70fea221422f87710eea1bb43c184db0fe600142458ba5005a3fb402e8be5007a2f0c4408b82800b1d4c8b780050786154444b4885892a051c01b8c950086125c6528bc5029a48945f3852509162e9a292c17d0a491fd601b878981ae1c6c414808724a90f1e0a384d70f021d7c3c480e901ce1c6c64a8c31078e03ac554478989ae1e145eb921719290de601b81190a2e146428d8f2507de3d9c21c83b9092a122c20c842906f220a43c44379823200dc28b851b07de0ee4214848b240a1434901837916bd1e260a384d717ae1e245af8ba70056061440f805c87b3051c01b85170a32146c654921101d20f6479283ef1ece10e41dc849508322f5a1ecc147006e046490887f516d20f6465480e909b2327c021802b0d9a1c2c0e8818d0d921bac23b848b009a2ec424a8b6b2306053407a81328feb327c0218037023232a40749211028e13642458bb1005a01343648b6b0dd604347f68bf08a4b03e40644477806e45dc08c43d9806e06142458bb086f300dc28c8f67097646145e2421f806e122c08cccaf194600dc28b851b0b0e04642cb843507720fbc1ec86e723de051c10f84d70f0a0de40748b63005632640218fa10432084c62482d518110de601b85170a36161c2cb843507720fdc65f421f994600dc28b851b0b0e04642cb843507720fbc1fb83d900e61b9c65f821f0432084c62482d50576300c24b82e717710c265a782d516a9087e1bc91ef043e00ac5e082d516aa2d5c323838506110de60218c98843f051c07491ef1f421e1426d821f063647bc8fc421f9932125424b8cbb244a2f2208cc0370072186c10f80d701d2039c38d8c31008a021c7a48379091e011401c80871e9204645ec43798a4a08ac08c8476843f186c10f848e86332fac0be8baa843f0de42c7859716e200d40868d2f00960c6490984510832087c5c78b6b154e221210fc04b021a30b426c91ef043e1fcc3ba878908ca328464a8bc5092e135a3f9c03b0a2e1fd42a885550fe601723fac03b0a2e146445287f50aae017210fc58f09b247bc2c385f3021a30b428b851d2272) (ReplayFast.packedGroup 6 0x14e6310853896eb18b49534b718ce6512a5b7c5b527bd2d462ea8b5096d719ec84a411986be046252ec5ab14b91d0e2e6874285ef178417b4b6986823ee21f7c36107dd2d7e06d9292881f146c2074b5d81b2498a516c46f14592d6604a8f188afb19cc2be4b558c5a41aa5a8c40d269d1cc62ea92828d5716cc9b9419f8ce61aaa007c215033d001e20e92990db20284003800f0e612d3e133929680b703a402d44db883a136a5a5c37f1c9d2cfe19e9032912f0dbc2f090d285ef0dc412181fd112e0aba083c2fd05ee041c968432382b60c8a55bc16321be3ec2554c5850b161142516c04b008e137c31a84c69407051c0a2864c93d70fdc1db856e9003503481585b3081a175428d8519000a49641d08451280223d44008987858a48a2271d3a9281a40ac11585d5081a4024226937901de0fcc789861b0c262944271900d0989112ea06902b045616cc2ea840d26de10bc07883a1000a3db47ca82ce888f112c22385a0914b06c40994899829a48748b04897a62218f40d782fc8ec711a49c446e38c8643321e0c6e30ec602f400783c0910f1aa4282488588921d3a440c6430982131c098850690530efc8ab48258196178c1b3905c89b7038426d48238c6a478240fcd9f030a34423f9c021004a05e23f1c3891ca51efe1f283a48f1304f409147838e823eec7af87e109e21dd62ba86868ecb3e3478187be8cd34ea403b8fcb045619a239ec5af0e791d4e9d4804716ed02fe06f843b017d1cc6018841d07c6417a38dc7dd0d0d1c5e2cf84328e273fe42b086370d66221c7fb45838ce6160a388c5c108651b4e1ad86d28e1f08fc7c246ed8c5a475a373c5d120dd1b4e11c8b3e8ccf0cec3f146619e063b2c1ae91368a6714346d242178b62085a294c24506c2463226cd47d2031133e31985610ccd124e311903c88ef100c8304463807e410222fd1cf1e6a429a214cedb1de2473a1f7c245220e3e2c100864125723b621f0cf8b12150f662d78532878b11a48e4437989d2124218ccfb10b02433a184c6b30f890aee670817f1b05094630f8fe8842f1ad434541ed809201142cf8593055d07960b692da835b046451d834f145904661ae83571441042e0c7813903d901e623e861c80bb3eb42e6890b1f16239202bc26520fd015600283a1092500ce019851d0a36094201cc005074247da01bc52900090036414811901d2145c28e803322721c6c04380eb183600dc01c800d0a6e0b7a01cc51d0a2e44e4602913b049e4a5a006c0e90232001428e851722723014006852119521c6c07580450066021c7a480d70c26186c08582fd0456021c01986130c36146428d8295019a2df40d992591e26054c262403781d2147408c85172272301438d80eb1836075c0228033010e3d2407a805500ae035c38887170dde00dc3698bc4806f00cc01c400d81d2147408c85172272301438d80eb1836075c0228033010e3d2407a8055001a1c4438b86ef006e2f1401cc10d0a6e2e740878ba6806f015402b80d70da500360eb805703ca093c8e14005835a00dc0028489090a003437385870b2e10d2006c037000a01e402e810d06123fb4377800d05761b7c24283f524623264021814f008e04fc016803919460f7462c8fa117120814a3f405d806e01e409f802d00ba001424283190dde328c61a8bc9007e32ec660916919320f747d08217042a32fc3308c48863301e409f8037000a12148c58bc8857700dc00280790dd63fb424284890dce106410f916705760c240868bc8861300dc002848517d50aee0028b4d16963e7c5b3421f95aa1bac37641ad80ba046607480e7186101e601b8005091212145d5405d806e00142c3848509121b9c2cb84350a3a145c89c8037000a122416f405b87ba3e8202cc3e11f41003601b8005090a122418c4005806e145c28d8119000a0fdc1dc848b083210a4006822b00b201743878ba9030a2d8202cc037023200141fb8517001a17b4655851b2432153c03c400d806e00140068a03130d003602c80370232145c28d800507ee0ee421488290832122c90c854f0b1e166428c805b19422ea45b08c47183a30cc0168185042a010403c9205001a0f7464b8f251ece112427d8b87055227ac0ba827d00fd01e64b081ad12cd016e01b8119000a0fdc28b851b077210a4245841900b60174387822705b901765af8185174d016e002854f0a2e016c0d6896100ba01e202dc51b0a2e00dc08c800507ee48644b3805b00f31434618405d806e046428b851b000a0fdc1dc84291052106428c882512c2208c902850d188a2d7c10a800d07be133c64a894b1e4a112425d84fb170a2f140ca88c080b700dc08c85170a3600141fb83b9085220a420c92190a3220cc4188967240a14346228b5f042a00341ef84cf192a25447928449097613ec5c28bc5032a231a02cc119006e145c28d800507ee0ee42148419091648642a780390442294402c8a0300ba1c3c6228b5f18622e9c1c4818500b5017601b800507ee145c1108119007201645288a030a360ee4214848b2432153c5d48b61030a30cc623838900b724740d6892280b3088452894630092184c2f682c91131001628b85190a3a00141028059196a017410b820d1866307489c80790405016610f8005040a11dc01b811909b2163c2cc85170b0e146428e851b00b6084c02c84290772))) (q (q (ReplayFast.packedGroup 6 0x21c631b8870993b06546ab40ed808a03b403b4c8d81b603a46a94c4d9c7a143471c4bcd832e0d225d7cffb0c46450a5cdc2b1070e406a2eec5dd0a990aa6123902105512b860f48ba68eb704fc0e7412581ee04923aac03f17351d2e107804c8de706546ea4525817a1b745704059808601621c9c3ed244104ee2d98fa680172ebc666859b0b1219ec33b8ca70a1a32cc65e84f7090a1064646843307c6002c64e838f074a1d543a586f50de63fb45f78175011206340bc810507262f32005cca707c61064074867b02763c2c32f8663198e313410c800b17de041498f400b827e3fb429286ef00161d6c1d2413b979a03dc33c867b0cee3c645f781750d6e063409d8bcc9e332f340be8f13831e0d225d7cca7175e1434659848719793c2e1f884af1def053c274413b8cc6313432f8cc70432191409d4ef18dea0e4a777c6790b22162433b86b71ddb197c2f94edf8cf2141276dc6a30d6d1b362c385970865039607286bf0d9a1b7436c924f08b20282709ce130412388a05dc1cf1fc202ea76cc10127893b3e9798f0d0b7243ea760c145290936ce10c93408f7b42b401442bb857606243de4cefa18a2a6a15dccef0575351e6d981951a8d34ee0c98191031e34ea69ec191031e34f275dc8fd116a058c48c4eb9930225fc0e488ae827b04f48aa4eaf9d72349c20e8eae9ca7356421d8e369c37084410a8e04800f0f8c003478b89a21e2ca054df7922e408c48c4dad8b5608c433784070b9e36b43d187910fba3f242ff90b89b5b18242fe91ae9b4f3cd485c4da58b8e46da6cacba90865360e234904f28151eb631c87ac9af3058c7c68f03213e3b3a55bc403156d35c64f88b6a8eaf1acc3ab4d418a3246c2333c2350ccd3436392872917be338e12e915b05092d062d58b4099c3040488a4cdf8d6243aa5adc3e916b533762c8859b08a1333e2cb858f08a132d600e812d0199000601f9179017a000435f4caf80960fcc5a94ca98dc64b3264fc1471fbd29261a190750faa2922579d47d15e5326e312908c992f04e40a3849a992b35040ca8dac8bc7178ca0e4c9195f2267a647c17d1b4d322e0da81b901961402644c50d1bed03be0778076990f321445f93d7133132166428d71120d32160ad816312a9320e024822100ed305644187e71f59003e0a2800e953b2a740c38c1498ff3b0475d4c799a1a06146cd425784ae148446d47938c6a1e4a2c1c3390b0531d60b093c6940b0efc5024c7388064ab252cc16114b1005600a923d02f131466da81951a91160e11a85ad0b05311e2d68bde91071cec7aa8161256613b42c08882988b44b416c48018aea17fc27544e389c620049e94a9d953a3652551cabb1e3a2a8a507c35d02c6419a4fbcf1d21ad236e4fb8a0f0392236a61cc6b1206130ce30e848d07420012618c51b07ae31d260ec16d0659305e08081728ebb18843ae91a6982b06246714c0d8312337a604c7d525c1301e2ee824506c2080488383ef1f56023c1574b09868208d45844b5d844e08b416e4b458b52471c8114b2386963dba511c20114452c4632186411ecd10860bf8420961f03a432686491406423a52fd25126c204ca0cdc909067625ba0b5c0fb033605aa52dcbb51f092966839832694931a1c34285710bf63e62521c3270d2e1a647af90f881b3036499a8b5c9447176c2ad83cb01960db41578247048600a4096932e8e830d6c887470184460b62193c327237e290a190c60d06410c9e52d87ed0e021d0486c83268e831d0488285190d32173451184d5148d1d068828f6f21b22962380ca5b0fda44147b78279064e1c043f6910514b609e419385191f122c440e48abd09aa29ca193c7ed220a3dbc3a08f890d2e1a64303857b064e0584588897294871fb488087ed220a290c3ef8f6f1f121a5c34c85fb0ae217343408a5e94871fb43ef8a4914b61a5c34c85fb0ae21a045214a5b8fda4402524c7ed22021fb434c87ed0fbe15c452490f10d2d29263f68f6f16461fb47b78a5b0b962c3ca0f89d7038225d2521c5cd0ac2292472b8fe714852c464a0894f1f1623da52fca5f1689288e2e68a23144a395c5154a5f964a297c7c58b108e03242c9788a588dbf1c0436f4b3f82c22cfa602c11d02ad300e237812e980316c435a91d297ff0cdc783932a97e319dc7f546e5974e1872097c6410bb6153409741f996be1b940fc4be9881a23d40778f6708a12f962d687250ed2027476f4bdf8ce650121cfcba7073d2f661a1868697af18c43354bd5811205c25e9c33706a23cfc3f3873b0d821a143008eee8f531f443d49028979f17148db469b8a9e1a6a191c33d0645220e30683248b773ca4a0540e38b7608fc97b81f11dd64bd204fc0e30412220c04f4537a75214da4f8d3a913e122869d488a097934ea49f34bc3a752386a097d3a9025d2f069d490c288eb4ea423a4bbba7524d421d6d3a907592ee69d491a0976b4ea48404bb1a7523e92350d3a90d4102669d48098975b4ea47a64311a7520c425d5d3a91ee52ea69d48f52974f4ea47bf44b9a75212e25d2d3a91e2500a69d4802880ef4ea403b4ba18cf605d25cdc13d182d2e669d485b523412dd62e68b74972f19e49d74b9583323f525bec3e91fe12dee31d947096f3058478541e3805e078a02dc04300b5087e070821e821703ec0854a138cde284a5bbc02f28dd) (ReplayFast.packedGroup 6 0x26c452c93c706b617142e58a3915b6288c55a49e588d218b419a930d06a24e2419389431ebe16d4811893326de04ec05483ab076227942478ae105bd279608d811d0052411483e4767866a254233fc5e91ce22f4c33f83411d7e1adc3b38a85152e279c31691c11526188c2d1837b21811d9e5e9867f1d7e1adc41b83410ece27948e08a89210e1f547658a431f5a0d545458fe714491d9e0e491db0c463eac8e089088cff29a45358a772112476c539862314de19fc5a291b514c919fe53b8a6b14d2476c3118a6f08d218b483a8767211229cc33f852f236a47041d08a6508064ad42114bd397a60cdc7384bd397a639c673c850d1ce12f4e19e8925067a246475f8bd30d6d3b862b0934297a70cf448b833d0676476c31188cf238224722f4d0ad2176430c73c81470bd22c6c54f8b2f168618b4234835127123a0472f8177216e14140d981631aca036c99a8ec68bd342b485d85e9150e2a84548862d08d241dc83a86230faa2a6487e91b514f117a685d8c67215a430c7418bd3166225a40b08de717fe29542eb93430c6e17a498d4bd39dc22c4c316934317a615848204ee186a23b84867c35102c22cca862d1b512c1430e55c8ac308d22b4c3168ad123b641d431187d5159643f48da8aac9dc3397c7408ee10a0a06c40d98dc726fa359285dd3b314da4f6c56850a5866e4292856c6b71d060e9c9d9909ea14b0cd44b350958686425284fcab915862b4c8448ad0a12b0cdc483508f918223142a888c294fb2a0c22c8a7c9eeb16d47ba508d8b16164c2fa428d8baa0a348155081a45202cc0468452a0e713dc8379229201141be27b8485280136ee6d784871f990b0e6a585f483a70b0c07381d2886f02ac21b4daf9b5e36240bf8ce69b5f06140be8cf69b1f174482b94489a1b36ec1a48d8e833f067c6864d439b5e06546a1506b96862ebc59b505d87f217ca82bc3f90bed30ee1fa8430886f16cc21b44518b1e161c2f8866518750a361468450a0a70114025844ea0a307fc0144dfd9aee06446fe504f858e0b2403b504585960b3403b4fbf9f7e4fda4c4c35106aa2622820c5c51655200634388010d0940ce2eb80c121a51dd69528351148651f43f384eb0d821dd2817d02b0cbe40862d99392a0370d349fb4437886e17d25b8cffb0b462dc43ee500f808e06da7accf571eb21a12802d0750f313fc644183510fce290a7f5c5a311b5353e2cd931a852f121c761428b85160a5c2d04313862609ec13f8d4e9f6316242cd84329a7b3ec46c84c519a7a31425c6cbef03222e325c9c7bb07821bea3c3cbf517a21e1c5c94fe9820a445278fd1670dd2049637a8124979305540a78f1e8487090c5e44b7d8a1a2df25d7c5a3175d30c628c8c30812f025c0bc421f8b62474a0d0c185043d05ee0d0817a9f73069c7dc4f8f9f1e399a092c13702493c7e31e8f1e9fc31754a394fdf8bae50f270fce1f1c893f6e0bf8b62835b2d7403b4119835a04641ac835314ed3e961a794189d5b1f8c7d28e329ceb06ac8cf4e678b2e163c229416b810205aa728ceb71a4a10747564d0f9a1e39d4733800781c2001a718ce311c420e047284b478e9e2d1c9229229081a43427ecc51b0a32165c2c7943483a74a3c0e94fd799763f3465e918e9fab0cbc1ba4fd385e206da6ccc047036e1fea6c3cd991fa606046c34fd3830e36666cc817d1bcd323e6478dfc9f9b34940bf8dfc97db319c0c08bec94b7296c22d4f799c02063c6eb4dff9a4e05fc6ff4dbd81123de2675c189030e33aa64ecc9d1b7927ee19c833d261a27ea7e5cdbf032e38ca7dcc29f20953ec60c28d029f433e846d44faba61a23341a0890e9f4f05f40c38dec9f4b0dfc7114afd95fa4bf27d0c17d1bfd3dae238926e9b6f054c92b4d4b852a3daa5cdcb9b20360e14711466981e219a269fc06500c213a269acd351a9606546db4d358322063c69f4c95992a06440c78d349a8f351c6ed4dd39b2205f46ed4d7b9bfa063c6e94d2b9a5622bc2d588c69a57231445f88bb04a2231a685cf7b02e91bce3798d7a8e2f163438b4cf599ea342c0bf8de699eb060467a49ef866a0d0c19f89ee99b7336c6954d019a0206146c7429d8b0e0a723ded1ad183a1ef268dce710312346a725c37b06fe392a672d07d00512e3e8078d8702fe3392553caa7171d367678b931a9aeb35d419a8343133935d64c8833d136133a667481c91ae933a64c881c114d92d366748d0f030a36725a4c07522f922b64568b4902fa2d3267ac18919e93e3e8b48cce909b06fc0e4884c9f0b099413585a09eff161c2cc82729ef304040bc4d979b2e05f46f14f738b1642927b2c58527813d4e9828189030e33927a6c36b03793d261f883d4828305f40a04651811248ca327c64f0bf6194266dc18519b53bc677886e89c630e241bf8e309e4b2eac2284f1f86ca0be2138c58b04e10e7e1cf80289e33197c92b4e3d81e202620a0c75b1e463fb2064c141019138e61f8902e9c072d1c27f920a9bab18f417c452581021492699c03f1a65104e227841307a532360738c8c9aaf063c0cb8dee875300bc29083e7075134ce020803d1a65354e6ac81951b7d351e0c78dbe972b2e546b781951b9d34ee109820d1c0520b6016882c872708641c940ef808a03ba663cd3b1a8e06640cb8d309967088c11482d6994f038407480db19ad)) (q (ReplayFast.packedGroup 6 0x246c00784e709ca413c36688f0816346fc05842cb85964114077900e8d9b0d545ba44578cee13d423c80b5248a01a422b42d781e2200c8af40b185ae003c05886cc973303c44358b6d208a5034979486ba3ce484a058c5d509ca139c829904520e64b640588cf48d9b139427382d7001e1b341ce8dbb0f4208a48e187a12452008411192491cd6381c7268e731ace10ec91a42d785ae216c00784e709ca21ac5cc906f200e32ec5e7c47d1b692e6694b80f122be21f68f3904490d71394273800f0d9a0e7494b886a8d9b0b14822889f10da22244518895068618b49c18f9885af003c2f586550cc6139c27282d720a641141ce90731d010b5e0ac82d70d9a401c24484311ca22b9c43e8aeb15ea413c9c193c68d9b312c94b42d7890e11e424284f705ae10cc3668fb108b6454c04b42d7a52e099c16b486b9d02114624381d399ce31e2007c1d30d6a085c007891b1c3e19942fb400f83a640c400784cd090e36bc92281bb036e047c22882e31c3d114655c8ad315862ab431684691a9e40620e9c00f031a21ac42d81d31236387c228865d1c0239140738079266636aa0e9c86b001e2e6481585b31e4e17dc266854f0cca074a5ccc637173121ae27384cd0cc63c644358969123625244b389551c6218b4234834b0d2e1fa47a0877b1256126481083bb12761b9c1df896290d719542738f19001e2e6443585b308f23bbc2f9858f0c392e6627b886b991e32ec65e807888af06ec92581b6886f3fec4b0400f801e246c74d800f1236198c1c2400fa37e003a0e9ce1f15722b4c5618acd179e2aca007c00f03a60e7474341d3801e063412785b5086e074c332932108ae09ca0e9cb9b03a6051472a44578112216c99093d10b1e36d47969232886f139c21b85f70cca2db45cd886c801f139c0c686631e32115c1ce800f090e3a02007c39d1d020e742428e2b1b3639347328e85005a0e141f3886b001d115e32a866321762e6433d82db00f2115c4504b998fe643040808179003202245cc50c19ea6015404481791dde454a85dc663215b121c16d504195722b4c56190b714d939062438d9e9a3f347c74141d39c82074c72a4437890a10dc27b4ce78312061c673502d9f4e367c7f5c4871d053f6691482ba9a9f41347ce418386fa08540c1459394da2b4c1ad8a328b17162c2c985ee979f11a45e74547889e0fc47ec87f324de50cc2a384530b16353a7eac59b08a53eae1df8d829e9f2954569834d15412eae5d5839e9d6f2cc40b08aa0870b0e1472683891c553a5e10582151c213a3674588048d9b00141d086cc9d172ed41984e5b8c3630ca710c8a705bd09b616a826c9c17184c33645698ad2159c03b419d83b650fa0c1c081033a060a209c4131d1a4a726f7c58b0b2617ca209c5d508a64a742b084129b9b15848ef4d139d2e382c72d8d1304ae3a2a6dac6370c390e161c383851c41273e6da8193139d36d66f781991a91355e6e68d571b69196e32d861c9d4716342ca85f29d373a1c1c38e449b9b064c0c78dcc8a4b06442924e938322063c69c416b82d6478c9164e8d87e6113a6f9cdf31c97392c1a2833d13d1392e50a8339153d38365228a532112292a56dc35f15b537e60f482d89be7259c93d88d896fb39745be8e5a9b5318a458e40039e9e457a000d17900021afc37080030ec107e646f84d111a9075e0eb828103f136761148752821703a40854d779eca3672693c6110cd934960c48d269a3f061c6d446538ca6187268dc0e701b635521c9cd151d1a3a7c12b8e0c829305241c94bd3a822470a584d1f106ba0d7c4724ae18b563faa56dc61f21d10dde31283770c952afe310864a8d5f1abc2f940d98072036255ac9e91416281c1a8935b216d2a4e18790d71e3a286238ac30f21ae18dc9e140d9a74603621bdc38506f61c543264a8ba14a4e2a544c5ab16112996170942693f727ec4f7c9ef1f5527ee53289fb13c60d1453a4a6591fa233c19d892294730d0446847d3835606948cf46e584464a8a32bca2114720cf447345e9847a00a2222d28726de165413292d281b317a43e980d9082a3a042828e832186105433d8f8302de06ac72f91ad1c96195c37244158d6e3a0a06cc7d301b20e769ca8ad113ea0d1448d40d98b6a17a411f87d3088a19ec20a85011d7a3b0c0a386b714ca0dec1c383851d46390472a85e70cae3c5c06c82c51faa4a341ce861c94cb2b0c5698ad1155a3d7455940d9831a14042da824f0cf60dec1c38ea31c820d9c2f382cd01223d846bb8d2523fa062406c895512d22dd44a444158bd208fc33d8f75082a08fc1978f91258605cc5d68101091d1f4e3e98e708a4b036c29246df81023b1c07d86de8fa727943e985e9088a14143b3850514ca2a2497981891a36143468f4a65a5de2992544c5010a0a3ce4532818903022a2c2868a889517347c96a8df89513346c96a8df294cb244c48c8917124a239c2e684768fa717a44f2850506f61f4c28683631d351f4e1b18e92888b17a453284190d6e111475e86450fa63ada532c44b144b140476149e79eae476a222c5b30cf614042ea928726de3db41258b51238611142b0902093cb3af42868eb68ecf4bdc0d590828cff408c7af83268bd319fc3b385e9121e072453a47678bd219fc738876726262b1a3b3c9e50ece2afa4f2c83708d24e6c4f28923205a) (q (ReplayFast.packedGroup 6 0xaec18d8078815b02d4056829d090e2e72132c2cf0da2417475185210b0e02320f3c14f02a63f640da41d7801e05dc2da85d3284a18f40eb8fc7058a06bc82e841709d1075e0078177097210947a4863d284a16d416585d30cf20ab469f8b490da206bc0a7852109d2495c217905d04ce09944508b7f17fa31546208c1303ce075a450cf6100f246246c346d1836a48245914521835e04b404c807922f62e3a217c5b50ba6380c0da814f09d2495c1fa905d1df2099c6f18d451bc237ac6ef8dd90876148458244258c7a41a4274814f082f055417c408d816a3c348c484250b6602342174027804e16bc0f585a11dd2105a25cc6d102de003c69f88a102ee0dac33c82ad16920e9ca12863d03523e7c17e82f900f2055425c933708b613a45e1854924f211e45d38c3b1b420bdc1678a1119b6340413f8a3d14a640dc52546d182ee0dc43f98177001e0ab41d385d326d6013c31e86d11f3e492454586270c522c5a368c177001e0e9c0ac85d30fe6008c16582ad169213349b5804f0c7a06a47cf924916722a2c502927f16262c6c5438a07080e4b5c3684a05940a2cbc5858b3b08d2101c1df8499209a13c2502c61f140a2c0c5058ac316560efc5b48e590fb60dfc8554b399f8e2a2c591c20305f92a2e2ad927309720be2508d27f16262c6c5228a07162e187c59c82310b565022502c4690c3e13b43c78f5f0ef61f7c24c8b39140a28420bbc00f074e05dc4b48949164616c454589551236067c34792db1731067e4b48469120e0d4488287e71eaa1a3c87b819e95172c8c2d88177129225a400783a702b2246c4aa8a8b120e2eae34792ef1733067c5c5c5cd11e12a2e1a891050fce3d543dc44f389e62a2a591c177001e0e9c4b3894912d2115e844895482ef003c1568177164619dc2d8868f1006121c22b82bb0a0202d405785d500d243ea591c177001e1adc81684f3059522b628a86888e3b187c7b8910a84c318946d44177801e0ab45a4817704c23cb42a3c24527b909860bb816f02da003c69f8b490a8e1c742d8868f090a121c38785d51e724174274814f02aa09840d581d284c346b4014826117551c761d386b7213e415c82a8b9a8a8f003c1568f9124f105de00782ad02ee16c4346868f1006121c8af870f0e3a17b445681ab034e151a456c177001e16c434784850d1a1c742f682ad1006457c243802316922a7420a82c525460b7a38ec00f02ee16c43478487055a200c8af870f0baa4174274815505b5151e3f9844f0a8e1904a1945938e3a2e2a20ac5931e9d05de00781770596105243ecd8f0be905de00782ad090e21f40bb8e4b24f2207a0bbc87d001e121c0ac83a709ee0b2c6378c71103e109c9608177043d21f600786b68e1f14040e9426184c20bd222bc48708ae0aea279d2f70739087e75b8b1d16862cc48858469238902ce11c834d09e5003ea1180b3001e246c4b489490c5a32f426686b52062255449584690806087c27589630f1e3d7c2e2877b0fda3e749d28f3f023e23c41a58c8a833f13d44aa84771255003e059896712d22524316800f031a139c272870f11b216ac43e850112aa353c47885cd0462246c1ce93a50566067a43ec00f0166139c387896711b213944a4882112d2241c6f9850112aa246ca3e8b41204623c4495904f205d1c3e0598cbd10fa1c3c483487d89ca139c0598821208a25a44a4862d001e1334280895510fa1754234892b20461e3c7af877b0fda12643a083bb11e21b9c06590d31646258a32ac7df1ff62cda059c0b3042e2f3c35a8487256216c465e800f09ea11e428085d5276222b2059cc65179e19ec0078b99016616cc28085d5205e4dbc5a891c322d243ea059cb9918ca2f3c65e800f0caa37fc91492f30166395428046558caa4e845c7847d1776116a5ccc4e509ce31945e78cbd001e3934732850120de2e648174e65890e11e49d088ad915a2012726c48708f231945e7867b197a003c32a8e4d24524e842d985011f1e2f4c8174e4d915a116a632cbcf197a1c3a5e7d1bf179e003c2808e4d197a139c6328e65205e479c9b7840d281a03c493b4e65997a003c2808e4d179e319467a92f3245202cc72ad08d27e217dc01085612865319672586551b0e319c6328078979f003c2808cbd1caa2f3c43ec4e509ce21f48174e55997a003c2808e4d09ce197c27285d519ea21ac822929a9ca33f6c5f54e4d890e13dc83784e709ca40bc8f3904519661e822c9c59326fe4e1a718cd9f02fa37b270fc62d0c562c5a63acac3157231d45364e0795ce4d345224ce7962618b46734e0195862ae423b8aac9b772a1c53c90231521312e5138a4b216e2912058c7e70d8e1b040584bcf89ee33047d08cc3179d05de0bb8c4b14d9366e19e8ad09acf0d447fa86989a9f3ce44128049209d339e5758a0b14964e949d5934c997b003c7cf8e7498f318b47cc8f310ae21f545ec4c4b95222a1c3668a2682ef05dc9da8b1b188f2cbc77e8a5282ef0c5c5618ab90b2605da165d39915a20cf453640b19ff62ca2007c6a7001e02c44a48955189625a431688211236139c2728c790596413c35a88d911e2300481893a5046217344b1892b0fd614546234c7992d218b4410891b056206344b382cb209e23641ce88f10b564e9411885cd033f0d543f591d70bfa067a625c159016225244aa89691042) (ReplayFast.packedGroup 6 0xedc835426596860d1416e8ffb04c90b765988b43068a16ac14788a30cf61f743ea87a50e4a3e3412e90b52816026c0f08b0d28021cf4943936f07422cdc12582490c464ca45d3848b0a9e0b742fc940c872f02c458e81e503da2cc42348b43142e0d140ac8ad309da0e5c7af83a70fbe2da21cbc4ed1ebe46d432a41ed81622d0c0f2828f163a030497b80e302b22cdc5988ad30b46188c1a186830faa3e34795940b07fa2c342ea8f4283cb02c458e80c115ea2b4c0f28a1725de29549a6872316623e342348f9725f507967c880c0834f003c27b8856816315ec401857b0b66003c52080c10cf6069c1ce839713e209140f28367081e50ec96d928707fa10440f68159082e10540588b1b144e2cba058c5ab097231e458185cb205249a405883a70aca0eb220aca4d140d0e5e3dc8397112a10545978a5308d208c415993a50fd61f9c3928f5509d615d412e817f0f8510562d58bd910ba1f521cbca330b9a10520d3c00f1482420c3b380e325ee0d2c0ac81a70d2e40243f38f550d820e5c4b283430161259658d8b2f12ca2c2a3dcca151416277c2e68f988af7003c52080c125de27dc7c88ce70af6281c5738f81148915ee673885d08d21c8c2bd8159065e0cb4117834b0d2e1f9c7aa9019147a27fc19f89e88af71ee49e38f5f0af617343f689df147a1a5c19f8a10949b285463c8a0a912b2c6c5038fb31489215e84192f706960d9c0ac80d9111222545ba88569483189470f8ee1074d289e23484f11ebe1fb48148fad257a2c1a20bcab91566476420b49e98b9a0d5434c87eb0fce1c947aa89e90f7211a483090190aea4b244ff4a1187024c22502c4692816406457149f79466173470049e99c0e281a450c9f103ca0d9ca1d91ad03da2ea2436c17f1f9d21763168ecb0d261734525846920e91f0e3e187d52246294c9e48b2e8f8718b47658f3122b21a4a3b6c0df0eda3b1a368d2eb05f913ce1b18bbb1d1a18dc7f14417958611a427883fd080e35c4559441595863e6456843979596421c568418b866a2bca060c0c11006062c5508a6d150e18b46dd8f5f0fda4e94513885d1f5a40a44858a231501062e060818b163a3adc598846915a6200c19a8b3115ea4bec3c887950e4a3eec993932b142e1b4452a418b8182062c19a8339100627d463a86d10b9a28ca0c5c0c11006062a130c3bb0bc5062e06085b109e60e9c1308677072e45ac20a85d706da105c1a88ab518f6062c9a58d16882b105462585cd0472380434a923b156a1c8c9a68aea872f03042d884f3074e19dc3e185d706da1b4420b835111420e5a0c5c18b013a42dc575441790da380420b85cb14462aca450cc55216e4d2c0c58d048f87098433b8415189641042e68239274a48ec34a87eb0fd222545758723269a2ad4034848d16524fb42d283fd07fe1d7458185511eea2cac120823d174e3502246d0990916432a1cbcac315d6282c1a8809d18aa4d2c68240c586da4b049f48fc703da07f406280cb174e0e5c24646d18b62175c1b682c527d515fe33a857e8a43292c5228a4102c22592279c0c1001e109635a8f2e882f2b342e28e0087eb16cc80487c31fc105de3098e5a81830b2c279817715422a1c3168a9f06da03041d38425082d03061b6885d150e003c31b8fe71e5e4d0c7fe890b0bda153c2b28b6d0f52030481983f51501105e20b890a89e705dc1658a2715422a1c3168a9f14da4e947d987e713d21b047fd8a9923823bac1d38ed114f1105e7d686c71521104e31685a323ad087e2d485a314f24ff454c4177859605dc58d821f06da2d0c2098ad10d6e0d44731441386da227c58d800f0c6e3cbc9a18fe71ffa153c2b28b6d0bda2cec3d480c120662c2c1faca930825087e5a182cb188d05de0bb833d043e05dc00793430a9e159459b8bb703c2435a132d1b5166d087e10f83a682ef0fd4132836d1c3e0d2c19e817714963f7452743f584ca003c1a5836d07ea3fe42b08a6484cb099420b83a704c213cc2bb85710b5616a42d1909f247602b2279c33d074e0984212861f09e61714a2b909e89e72c5c8ed8b2a884b187c9ab8201259e4fa43e486c1084912e657f8f59162510967fd86830b56236a20bc265001e467c55d8f2f2686011c094856516da17b481989f682ef0cf43699129168208e42d485a30c0205da132c33d082e387c21283a70c3e099452785c5085e105493a442f8b5616a42d189df147a3bac52642658c3e0cf43698b4106b60992212c00f15764d0c6e681d921ad105e0078ee1074e0fd41ad8e0c87eb0e9c30f833d1c1a1b4c5a08265847216a42d18177967e02b65058aeb1dd62ca2007c0ad1292003c0bb8955074e18a4266942509fe24ec1328fab12c50996007817704ca41a45e484e884cb05dca1480ad02ee252400783a7099a259c30f8371284a099427f893b12aa11a448d84f3208624ac1fa842512c50fd62e383bf24e2314c8d9896084cb056400783a7015a05dc2e989490c520ab4266942509fe3e7c49d89550fe6101c234924909e21e3c3bd8499077e258c31c8a8a83cf18f40ebcbbb14b502b6056942902ed034631e931a815b05dc00782ad169212e4056836b0ba6013c198858d048a092c2a380d120ba3bdc0da40ad82ee0dc425c8177001e0ab469f8b49009e075c0f384e924ae41a41fa85d30cf2509431e8265015a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f3c77343d187a21df23f7c23f20fd060e7278e2d1bda35a40c18e628fcb33ac40f47d78302362a3e1c3b70921025e2458101012e10ca1e4c4dd07920fea142c5cd05090c4e1898e331c220a046ac47b98c6a4a0426347b18b1a32b23d6c98724151e0e33b80f125e601a47b0477d8a8a477a1d4c21307511db611f93ba8e9715a481d427f8a321744256427b84f609fa39cce151c4a09f46af4723854a4fa4914454b8a9639ea333ccfb030a3632256c6431e6e4c6a251c4ad0945195633386551d6a0f9c75345fd8bfa365a333c3e90ccd05fe0bf8de48de304c43c9466787c60fac755465587ca0fb47544639807e00f469c463387d21d2a0bfc17f1a1109fe13f8d4c8c17182c0c0818919e1182e683817f1bc5177603485dc8c0714345ad45fd8302061c6c245f9a35a008a2eec23f0b7e3d947b985a08bb73bc492e45cf9c1e35422e3c48b0865015e0788057231116ee70c8d63050239722c1c5d7272d15fe0e480ac8afb1adc815457b866a3fc20c5caed031629ea2a6c2350cea1ec22a5c50d1ce509467e082510f9215d49fc453d8a9e0eec2a4890a8a43101c67744b98c82153c939445d88d215f2221c6710b9a08c47b1443d819610be1b68fc6884b187c7b844178cf614642ed86330a9a18cc22e8bb50c39105621d876c881f175491490092101101628a85c917bd0f2e32093490a960f2c82843ada1e61b3a1cbd4370d9d0796201858306720792190c7ef212d0c76797919f099a4d720f6c5cb066a07b216ec56510e107b6203816103d907962fe81e4859734440bf8dec850f17547b092451fa909960de81bb025a4c7a10fc641043d090e31684691491087e2ee8a2283db51f4a338d6683cf4a941a887830fca3ca40af41e58c12180c305857f09e1075e8e781a79e6a442a08fc625221d031619a9330816718dc797807921e902c62898b70815b02c4027800f1276252405880ad12aa101c08f8963080e11a41b5863d284a02cc062411f86d63fdc1d3895508d2208428c86390f5a259c16e903712564ff44b08ffb0faa3e3427881591d16116a056c00f127625240588907015a258ca1483711fee0e9c4b3861f123642944aa90431256047c2d585a327de236208fc40708d2187c14c87db0faa3e3418e84f0815b02c4a14800f0162259c1b8800f0162246c4a48ff7074e255481b892b27fa25842d185bb25c1009e8d6836b0c7a2eec7c3845b1fc62e9a007c00f285202c2007c0ad001e2cec01380b106d62c6c59784690ba6013c31e8ec51616031420380b382b20694278839705f9009e165800f015a2cec0588a9f165e058458d862f113e174c1b8804f1fee2c2c0598965074e101c1df85c70f221dac3d584430a7a51ac05b81f5166a090c157400f816218f4058800f06d60b74058800f06d63fdc1d3861f216207b40628159004e2c4c57f938d080e426a013c0b1001e0dac7fb83a7216203140ac861f03da009c234944109d903167f181d6804f02c4007836b1fc63e1c5dd8ff7074e42c405685d30cf22cac581845b22162e9c5da87dd004e1eaca358b28801f02c416581e70c3e013c0f6800f150e07fc589400f834e02c416580ad03ce187c02781ed06e2174c7628679001e18a414381ff16562c0c1df85c7018a079417f82f92356047c0d781f50efa3f1c23393b720c5031633784f715d605dc062938d0b520ffca1c8a0a83ff510410f41a781620b2c05681e70c3e013c0f683710cf207fc3148287034e0bfc17c91ab023e07d41328b2b1606292c1df85c7069a1df461884670c390a1e5488a8108d251047e441a78c3e069c0f2826582c209945ff842e83cb2cac58183bf229615442a781e4834f4e343ea8f8d140a14840d38b2b115a2baa0ffca87162629140b08bfe83db2b0c81c81ec83cf508c1d340ad816202b431c85190cf2013c30e847103ce4af416580b2815b02c431c8519015a116c0f3cf8706d6176431c81e683db2ae4a058ab2815b02c4a1183a7059602b20afc321264502b631c85190ba619e40c6804f0c3a119c30f81ff08e24af4342861f0fba1f6c3ea877b1f1a3c0c10f8521162622444498ac316060d3480d86292656325c9a382d105a6057c34481ed0b56168c05641ed8b9e08e433787a3080a1aec37b8121093e51d40f6421f82c209942ba84ee83ff2a1c548821f050d079e0f381ff174d0e5e378879085bb420c1ce41ffa2fe07fc0d282fc850f475454042658d061f547c6816109de13b42c0860d0e7107b634187d51e061f6c3bd87dd0e5208e459f8287268e4fdc5898b030f46181c21e849e83cb40ec59441a79606067e0b091ea81672c6c54f8b2f14a62b44585816108d2101c05940b1816225a44a481a7033e16c45d5419f8162252400781a712aa246c21283a70b62067a0d3c0b112aa07944b489490c5a246c0d388d9073a07b43ea8ecb1e624e940ac92db11e107b68918966834f02c44aa81e5129225a40d381ed11422e2a0f6d2f702b24f1a0f2c0b112ce079446c85ab120e20844b4891b06a2199c5a085c50b9623c44b18a2312750796058890712ce25244b48955123642941a8947d0fae408c3f3892b0d8203067758436816302c440181e4816307940588b1d01822d0c0f68a170b560d14598839725b629541188ad3056609941d386b70c3e0f147e78b0d01365034a00854f0742) (ReplayFast.packedGroup 6 0x48c78c8d02da4ffc2e990630c7a1b8c186847308e2140c21c886b06f21a8c66382fd1aea04f42d9928721f6077209ecf6109ee0ab46e38d651bce04f473c43798ba61f142fb92d30d5240ac92b89fb05c213dc80e85310c7e26321b3c0d10cf200048c785d30cf237541b7863d0dc60bec16c86a303b2140c2fa85f70efa2aa20b6c16d23761a74351845b21063b9c93c805f17690cfe33c869d0d46454c591416d8ba619e46de885d05be1a745a78a1481a303440b6827f8cee1adc638818117e9007e07882d905b6099c08e91c30e96007c89c416d8dc605b4000827f14a6015a041c267010505b6371816d055f200c2be850082db1b8c068816d000249140da827f055e0cfc01389e8867f484c2d885010baa43ec9a5907d13bd0abe13f800101a205b416d84870902003c6a082d9055e1adc2d885010baa3d849a585f300de01b40f8856e855f27fc0c0901c84ff034400086e3043b361c10e80d909120ab428085d502763d8210ec86b0a01015e07880571ec105b6068816d14b619dc28386b713d2121c3c3421b804249620f9c03f007a18e40c08d3082db03442828bed0dc50346000816d01a206ac3e787670f3a165494b8a1510061ada068c00102da338416f8b4f0cf6491c2828507112a290446584b3155203420b6c0011b7a0b7c5a7800102ea05b46de87f3263e042401181f30cee16242c8946083e706ac04481f30b62200c96a80af219601bc035800304fe0de20f9c4f70d6e40ac8f284a10a0105b66de93a30d6e347a06bca4519e9034692185f28003000467a82bb148a00041658cf50d6e19dc15d848702fe1b8c2828097801e14343054027890244f2000cb1d0b8e00042e993ff09ee16cc0138a450bf232cc04b90831dce0b7c2a3943f0b3e23d204bc67901a1009e00085c7163a29149ff84f70bf2025c84182db1dce0b7c7be822503e61aac3de80270a05025e33c85d309ee16cc0684001963a171c2fc815902da040424391131646063410d80970cf6420c7738edd0b1a122c240821d05ea0b5498183d904fe350403780d7246e14040078439055e0d9c00081c9067d000632a81c5031200042868cfd0502335a000cd33163634ec676800119b10d9e1c9850d1a250abe0e48b7d055e0cfe51d8a2f1462419451a42af8b76143470b82811ac1025e080809709ee16c427b868d0cee179c9e2421b963a171c0b681011646444c2fc821b1dce0d9c79b85950b3e0614280815106160936a0d80f3174a4fc210dc1010bf2293c0bc8019012e13dc33b85b10dc62a620c2c2f905b20bd4320821a82db2c7450281a9049a1f9435b85ed0cee16c42f38095196617e413f82df0e1e003c0c290831dce05b42a392a30b3e017c9f883cb1ecd061616f82db169a32cc54e85f902b24c6c174864114424a8c58893f107fa167c15781850b3a199c19a833f13b9288654e82c503e209a41fe81850b3a199c19a890b145615445144667947628dc5188a350b8a33ba2cec187031230341408cd2830b06140e48a3b146228d460a8a20830b199c54e82811a52061466a424d8b3a1f9435b85b10cee2c7450281a90bf20b6c13f82df06160c3438785d5049a3b9c2cf941b01e6402c9f8424d8baa025498d82e9054a09342d08def01e62c5a2cecb1d140a06a43b385b51ee64eec3f9859d1aee16742fc827f15161c3a502cb2302ea141408491208b8f28147a98b1d165213f400785c7233219e431e8079004e2cd64fd8e708b8f1d9c2e34b299ea6040458e8b2382ea45747734b1d963a040459181ab174222545ac85b10b6613da591ca050d46261a502d3a314092c760d58ba102ea2254961900305b60b7c5918b29163a50fa594c1ab174209a45d6913c964708940d5817506522e849dd81f3163b16bc5ac810922792c6e0c48d22962f008c00a856703e52c4e2cb85c0815314dc05484f69497163c2c38a4a960b184c30d86171ca23e7c6194af5800a0e842cb858715e710cc27b4aeb80ca018c5284ae38c26407c11082fa956b06c49664a999782140222ac5d308a92a2e9f888ad24b23a8a540c9d313320d444d44a6b82ba056c5354a79935e269426889a894cb42349f84a5b8dc61412256ce990a1a3a8213fc4ad04fe190c2eb86d08f0f10e476f84950c32184426384490f0d025e2d9809694a717542804a499492003a47ac3b711e907760ee8028949f16542ce858d1db1293625e90cc843b167410e828903ba35041014a4b8956282a524c2ad1d7d291624090628b8f040433c85d30b6a4f122e0c4f70b82171a520c4a1202528f674b8e12944f16cc2fa4a23894e4fc250ac5f525a616cc96a4a118c4a447a505d05d1ded281e6a18191031e34da368c6d105f1281635b89879a4a3a0a4b2c98712c927ae67481c1039227aa4ffcc891bf527de00f8019003a09045e049f199d227ae0b089a693d31adc3eb49df974e44f23ebce311f4e1f5a0cac1951a89261e0cb81931b6125966e1818f1bb911562fb84550be922b6751854127e105fe0bf8189030233ca450d401081a3d9c14648578b9e13da165c857059522562e985d50a0d224e32182fa8f872e9c3e1426b84d603c476f92f921423e123ded02113d650022e7d40109164dba0b7c7bd02de00a213dc27b0b9d2246312913f0c9921768a9931e90af06040c48cf886cf0d9c1228fc48f9f)) (q (ReplayFast.packedGroup 6 0xbf476680eb25e6094c0f98419090e2ff4636821d075103ce00283a10c26146428d848701fe297c0fd83fa813f00d404f80a980d23882051c80325e5027e01a85170a3a0b7c89c8af4813300d4045c0870bda161c3468a5707e6298c0868599195600dc137832f011637cc62e8c5b17b6026418d831281334bcc914841916fe321420a408b8b0e1a3401b810d1626145c28e9139058a3104127813c806b1b2c11080a904fa4ffc0458487006a035c07980870b1e165c30d8151045a32bc126827e811702a428c851700d2147489680050742035c8c08221015209f418d8599065e021c28c851727fe0a3c034851d225a146c91b83f30116046c0148099013e45241358ebb2022095204fc8cf11b223341a888aa81170f1c086831b001a001401886130c360b8c1708c2d098e022c04f86c915aa141405180ac84fb01a404385170a32035c91b806f09ea02d2051cc77143e028a054c221090e02a4365426f9a5e2bd2054c0871436088428b851d1db609bc6228a1b010e3b6c110861301523dfa137c5991dce003408680870a32145c00280310a22161c16a923704de0fcc4fd83c7184e316c10e855317fa3174135838f12362b445658a6d041e148c7f7905f0d124122054c0a905f108863658087006e0fe452882210a32145c5259237228d09ae78d82af1855022e0458c1117f1095e1a8890c84a708a44fd92f1059d04b66ba812c82ef03c428b851d227214642f6861b0c26131400283a10b32146c9e783fb07ae3b3473382fd00a6491209eccb7181e308c006814716ed04b646388b3066e22d2028cc6f03022fca026c00500620e84026804100a2525c61040c798d2001428b8cc516ce095c60540a5986a307c13e8b88810f0c3c45480a5061e021c27282db05b2054c5fd40bb9f5a247a052c0870b1e161c7768a1a810f185c0bb8037010e0c3c309866b0d6a031c00283a10b2e161c09e8af2810f0c3c70586130cd617b42cc830f1c16145c2c3851d010e09cc6224087861e382c28b851d188a0d9c1878bbd001a00dc5f18e0b018e16642c3826f044e021c0528747023600cc13585250322020405d8439039e09e4a23870728c61b7460c8c591835029610582091849021e006830f17c6382c063810d000a00c43a391ed04a614dc0a58087014a2e94135812d1f450d9e1878bbd018e246a129cbc50a1a2f1a04fc005006231845ed821d16ae2ff46138c1307ca094c020809e827b34bc09e920510410cfe90882570ab10c4e00283a10b2e161c219892b1be62982157cf1b070e315213fc8810a01028e002880b01462f9a135cb850a1a2e1a10ec14718c104b6021803d1705043600283e307ca3282063c0c709be031c086812d090e32ea096c12d043a031c08684871ca22c1473a421d818e04340ed84871701076e00283a10202121c0ed410d818e043433182da83b70a7439a412d821a1acc282410da922031c32f810d090e3302086c0c70cca0b6a06bc5170a3a04b2063c03701ae031c01a830f1c16184c30d92051cce511c260800f259a2f2c2c98afe818f0c6c06b80370c26186c0638d2f021a012c2658bcb240a2222063c0d7006e076c70586130c3648140ee800f09821314a238537018e399a0eec6130c36077429b92cd010e1304733944683bb4814309858f0b2e186c28c851b098a49642268bcb0e9e31444de41db806e0b5486b40d7806e184c06b813d061e19ac01c86b515e9060e11382d882db1f3c801413d82022b5c88a87671b79035e18d830f1c16145c28e80d7025b01a462240d78c260c3c70580370a2e147406b82d92272046c0198ae3167a286206bc599065e153c28b851d01ae0b640f09139177a04b40ad8a75176e29ba096cd750aa626a206bc599065e2f6c674833d2001025e5b0818918c1022e107820917ed007e000808b003e025c06b81b10659025e0d2833f2375007e04593ff0ba619e4000804722a2025c06b84fd001e04b4831863d00f2120459a85b521f62e9c83e81e9258e4abc173801e825b011c6c3805709ee16cc8c490fb141647945d381db05bd035e33c813c812f035c15d408b8002022c0d881a5065a000404581a504fe025c000808b025a04c4000808b034a05b4023821d0902458400f82d904ce4bca0b6cd8700ae16142f3868d13d104b6000812d149a0aba096c001011604c4000812d012e022c0d781a50362003c10e848122c218746a081c905e61c8c0b685b10a0217547b085f3269601bc036848d0add05b635b81830626195a096c00101160694096880313d104b6000808b012e04c4000808b034a27a42d8804705b64584096850108e2175487d8ce52695025e000808b0262000404581a519ea0aec243809702fd03460f482631781022e000808b0cf604f2045c0010116034413f8001027b32a444c82da81a304145ea408b82ea0aec67a814b01fe121c2408ca9259a1cdc33b88571101000600080d10ba605b40ee813d25ee0cbc196941301161a8c8e18a2683bb0004068816d27fe174c33c84ff09fa003c0ee826b00ae1eb46c393631f3636dc75f426b800203449ff816d09fa07742d9867904d60114701922920fa4b042138ba90236361a135c0d1000205b49b1937483bb174c33c92451ec213dc9b18a48827b000406885d30cf204f40788f610b6643ec8e186e304d504f61b380d10cf2) (ReplayFast.packedGroup 6 0x1ac447c461791de23942db88e7066e1a143ea8765284a22c2309c8f126ea182e8ce88e68bf311a46bc45f58cee12ca2e3c48105b510be00f85c7242610bc96a85f51b0e2fb431b80b3096601e435980d88beb007c8df84f6885f007c8df84f70b8e4914217801f0bea2fb46c386370a460c3c86b847d143219b40f48dcc8beb1f4c00f45e98bce094a2e3c01f237e13dc3e98cf48b834d5405645bb8b561a0a2d0c62d1e8e11a47d4459d813e254c314897a8aa706342a98c8e8b3309042f443c19a5a06446c440df81be10ec1e045978c3e3f92063caf91222031c54b44538baa114a2c9c95f128a25dc7d589528b1f16d412a4587a87e0b7a2c2c3370da515f604982528adb3cdc55e4559a1c208c43d94553a59a31421f7c95907de23ba013c15d02c22672002c005004d14de00289f680af001402b4531800a2282068c00501a100060028000803f001400f44a3800a128a143c005050d0236002808c816700140594523800a36d2222c005088914760028bd28a370014329428d800a0a3228cc0051f090a2e002828a8a2f00149264511800a4be226dc00526951356002931a8997001476742a9800a0aa2260c005195112fe00293c4896700143714447800a111a250c00516d5120e002943a84d30014134445b800a4582226c005172d01e60028078884f001442a4415800a3bd21fdc00517810fe60028f6c87cf00147ca43df800a500a04ac00501290f5e0028f048797001496042a3800a0a8a1e4c005090502460028090878f001494343a9800a1cc21d2c00521f50e4e002924686f300148a94377800a44f21b3c005097d0cfe00290cc863700148c84313800a4732183c00508b5040e0028102855f00148c7429d800a445a147c00522e509fe002906284fb00147f94275800a1a82137c005096509ae00284a084ab001478b4253800a1682126c0050c39089e0ac92da84433cdc056421d800a13520fdd42d12a107ce2d991d283cf1f1c58740e5866e03920f2c6931f5a18b44a641dd8b1a16542f741db82c207920cec5d727e505de0ae930f152905be53589f082db0d44482413d92e61ea44a0407f87de01fa086d1ad02dd041e31383010aaa192a079c6250c3e3b5c96240ef81de0d0c4c240ef92fe0d144d840eba85a271a072c7651811035e0809112818f057464840a988ee2682052c0050cb5028e17693e106e9027e312911c813302647d2835d11f9026645a83511165022e002924a810f0014402406986aa0d6c47e4055866e079a028c3370ee9013630a81068073098c0ce4037807a039201ac3df0ea900ce0228d98801b18bc3b14005806600141d0829d006600d402a80331946054c01c8cbf010e001428b8519009a32ec8b48c99001a116420e8b6303b6491401b8ccf127e25042a8893c801b00141c78033194632fc1f3800d0b1e161c1d285f30e8a1d643b786d908c210e421d8b890fea49145f584db16c501360198ca3197e0014028804d083a2d8c0ed8b80809b021c1d385170a322bbc2a88af0807300cc0068087000a00c41d085170a32298c02683f9007230d491b8c83040a089c6248d7f183e0514020808b1f864124034856d04f2029409d920a811700cc00283e3194501a60198c1f008230d400280311f864124127856d2222029201cc087189d00de0198b80806b00e4019c03300be006404c803700d23c340458034806f00cc01b8099810e2bac02580470c26186c28b8519099634fc5e5888f111622342a88cc4811700cc030805f00c601942cc831b02da005201ac0450096333c0438aeb0a2e14644178827105600d440b4037806e021c01986131db63f8a01bc08700662baca4840358aa22a9a019c035006600dc03488a70116028c0634037813e022c04c8033006e00d40439205074e02a406b839d187e31b206bc09f006a00cc04c80370152165c28b851d05b244e42e040a9a40a021c309858f0d6e1ab417180a9073a31a2054c2d502ee09d204fc0351995022e045803380661b2a04cc487006d00ce01b8487006e00cc28b800d006a184c034851d225a013400280310c36481406b8caf078e130405692cd186e32946588c0b185a2f2c319403395ea00dc243858f0b0e17cc01a9205006e34bc309861b03ba02b4260811b288e00cc7334037806e02a457a80370a2e147489c82de806f00dc3654051810e24ba01bc0870a2e146416f82270ade0fe401b404d810e1e7a01ac03500a201a445382d90b0e0144346803500d2229c026809f0132001428b82ff01461ac4147848701de03ac2a940ef810e145c28c83a712c2258c8fc86210b8a0dda075c33f18ed025e46c891b0666241a028c09f006a165c28b851d00a20b6489c85c1114d014604c804d2922027c1378035010e0b540a882291db61adc02880ff01e64f3c0778e3c80a3166419780870c26145c28c851d05fa3b3407589fb26c62bf48478c6c809b027c01a858700a201a434680a30636121c0068097028e1ac40268553031231da026c035114e026400283a1060e04341648c411746013424a80ad0a0904361478035090e229c16c8099000a0e843098519279e4c0c1fd92f1077605d48a881ab015a0bf41e481f525fe2b34583890b03da2caa028c087013e026401a80050c26166428b85190a3a09bc18d913901e20b640a893cf00a23b6c35b80f3001a))) (q (q (ReplayFast.packedGroup 6 0x19a05ec0711c7e00240148c59017a38dc21c9288811f2e6c45a407180b2002401480f5117d016606480590226376a02cc02919c236440c38e2c8053035402c8dbf027200a46ac818d1c8a06a46ed80fb00e21bdc09040719c86121c37580291ab239140d480711bb50166014805880cf1c846df402980ce376c0148e43024e121c6c8808f185d049e71d8e3f011e036c0c6850d07d2327c24a80ac811f019c6ed80291c86023c2438e3f1c7604e40c6850d07d2003c24a8126811f06342ed8d9080cf044c0998dbf031a019c0a6870280cf06340998dbf0272036c0cc81cf01f602040b4812b00ce08347118e2d06660b547028dbf031a03fc37e87192276023a106c2ff173506660998dbf031a0662103c13901b60dc48aa820588721402101c481011504ce099812b80ce04ac0ac80b7187a38cc0da82811c220bcc72181d589020932033c12b0102056406d818d1b22374c07c80671b7e01c437486eb0dfe1c2472281690eb606c456741998e0e1bd407f40679b22066403386f68333063407f414d8df203fa095c18d16be1b8437c812b01fe36fa095c12b16be1b7438382e71c46464c716412b816e04ac1b682a4826706c4722412b8c26044e0c08e2c81ff04e47e840d59c7e035407ac50d1c75035661e80cf896602b202cc0591ab1032668181891c5901c67f68d9080b306bc722404184320162014cdbf034a3912004cc3d031a00246a38d531c8a00a415780d71a7900a672180091aa6063461e8071001236fc6a38d531c8a035c6c880f71f9600a471d80410e4e00fc0678e4701924fea067c0091a8e354c72280d71b22033c01480091b7e391471d818d0e4e051c07b91670dd61c240ea850d1c7e05543328e39090a38dc1ed8e34819f00a40048d531c8a351c71d8041031a1c9c7e581c30dc6340c8898f5101ea04046c880ff0192391c08986ef019e106420e8e352436035207fc0091a8e354c6df8e45222604046c880f51c760104393923881ab3814103808e819f1dcc23240c9841a023e1708e10805300246a9818d011e03245cd8028819338ec2868e3f215a390a047cc3d005601c61578d02805306340048dbf1c8a354c6a3808f0e4e051c0ea87070ebe388c71d8041007e3b04702870b008a3f2c61e8f151b66081451e8e4703b20a7c7dc82030efa10e417785351c6e0de41e1838d005101061f483dd07c638fc71b8e350892129c1ca40099c8a063400484b501aa30f4095831280430bb451e40099c76063496680d5026605340648e3f028e14341f48041004201c40048d59032206646ed8e3305da28f488a80fe80e338fc1f4850d01d2053471192cd1b2200b4035807100e6051c61e80cd019e10e42248e370952010c15382ed05360bcc7568447094a086470d8e470a5619ac2b744a581d2364401692ed1e2a10649228d3c854f38dc51e8f108083063406a813300d6011c0208e33032606646ed8d59011e40fc82c82a7005101060648e3f07d214340c680d502660534966814705da384451e80410dc603fe0748d91005a34f45cd8f1481ab04146ed81931c660bc461e831a8193063425287231c8a38cc7118f9f244612ac6ed801d01ea03fc17681911b22374c7088a3d1ab2010439380c901aa1f1428440c9889238ec71b83dd01911c9e0748e3a8e4712941718e32894b064c6ed8f9f1c89051e61e8147028a04e409f8e3f1c4636fc6c892cd05d6129412646e3831a30f4371870f855e3562371c18d016e06446a98fe91bb514de2da8536845b08b45d244e18256190c27084c4807b083401e469982c2296419386050c1a3d7c95985810af24f320c5c931155e0cd40c58ae90d321f9c4418aec83172abc18b818a8d330d4434c8f6f1f12173457b8ae51f1628fa365c90b02c2058c46145198b6610342ea902b074a14648e1408381e2020a364c33d066e2032355c021238501a6034891106b60d34492403d80f600f4070802b006e4992350ce931b611a2635991d310c219e4899466ba01a145a333d25f0f75068e0d184c084b716ac2dd872704b510962128b688987011c261444d88de1132331c4fd0159196e99d82d88caf0ff424146559e063b2c2a6c33728f509be775892a83ff13f427d81d702622b4c5868b31074e467c1b68a5503fe2d0c19b80b1166e47046d68a1683ff0c3c33b826f04d61ad43dc41d78bea075a0f6c4070b5615343ea8a5c83af07b427e81d716862cc4569833703fe25a20ebc4fb03ae2c0c5858ab3219e24ea329cbb30e422f420ebc64509fa12cc35b81d718e20cd46cd41d792ce246c19b81d683db13ec27e861f0bea2c2c5978b4315a207b44b3463f95ce2aac0e489268afb42142be80d48c731f8436287dd0e4a096c319d05b0715185e2e8885f1e6617c2085cf5f0d861dfc8f5850f02163e72309c8e70c1723bc30b860b11ca16dc47d835111e20c9c7af805111f2408c81888e88c1716dc47d88f111ca014447c86130b6e23ec47888e500a223e430588eb0cee0d44193877f1ebe12cc476902322ae23a41dd84f522d62d4230dc46f0c6a0932305c60b0c2f23b447285b711f623c402885f511f1184e35a88f68c1723942db88fb06a223c41938f5f281516de47285b70c2623bc30b860b11d6101c8e888b109fa23b423488e70c36187619b903909d5182e478804f0c15185e30986170c37) (ReplayFast.packedGroup 6 0x640228047007620ec1b8836f0ff605c46e082ed0d4643aa01dc317105e2034102834b006620d433b87f10076011402386910c4a0bcc17f82e507be119c189861306ea173411c93a522521f640c6874d0d2a1f9c30087ff07161f1c7aa8a030c9622448b582b5056e0fb4002882d0d7e20746c08d291f9245e2189c20500360064022804706da1fec0b881958d423a4c0ca42f3840a0bcc403836d0ff63b8c40e42f38c4a203401988350092011c9d287e71eaa224c40c880310260bbe811881c85db1ffc406805f008a011c0318613059e0acc64a42a78092011c140c637061e0bea102c205003600640bc8045008e331c96f87fa840b203410287fb25ca4b7c0ac881d050220bc1538ff710750a9e15388170b961b3c7af87ed0d2618b479b881885030a0441d8625054e0e5c40b42a78092209427d86130d9a2062152c5cb0a410a062ec84fd09fe20ac4108819102e18bc2688faa840b0114023829b198d00ce1028045008e00cc14087fa806700cc41d8205008a011c14681b725ca20ac0ac834b0c5642bc40e4281a0063142102c2810ff60a9c40b82a504090a9e019883b051a20ac7d682a70fcd08160198204854b00cc41d8f37103a20243648f588503012c02482a5050220aa152c03310763eb43f382a5054f479c409923f10390a96019818d0a0d0a6e0c69002851b012c02482818ba2156a019c67d05020a34019837125bd0a3633e9425050100ce33e8821050217644158033103218bc27f81ab103a205c7fb83bf105e13446c142818ff6400c0228047050100ce00d8019008a011c01987fb02e60a066638d3518a21acc76d4033803600640c68b7b09fa05e40194243803600640228047048605c43fd8cc70d46314213ac5cb1511090e030805f008a011c0318065002a4d8a106c5ab0da6184a0f9d0250d0d076e20386010c1a18720e7cb49055a0b3a0d0d0230f1e1deca159156833311bc24284c4829b455c3da83bb07fa51520a3c23b058a43543a78fc4826716cc35986a70c6219e428190a10d120a32095c73f0fd644da093c12d28f622d207ac92512323b8c47e4097924a246447e8ab71225016607a90eb00b2241c46c8235012e246c2fa8029069e02b44a480f5206225546438c73125501662fa80ad01ea049c02c8968824f03d46ae891b0bea255407a80ad0d22141420190eb11b216b44a4802906ae3a943168cc908860d84478411183ae044207ac677019e03d2089c7910fd61d42088cf37120d03d6358805512aa19dc4b488031256100c07a8c87120e437c79584b3129103d648d80550d6a2554401892b12d20e9c64d87e71eaa406423480e1843a252206dc18f1b9103567eb85528193314426083c0818b37a40c381891b1233dc26080c48103337c04040c5855e3142040d0ef003e30e402a81bf158627d46748c8702ea19dc556809d03b6170c67b85b109b501c696185bf21064bdc801827480cf3edc341405580aa274c03386a7074e26a403889810ba622fc31e93111ef604444c6899913a216ac30f886d2885019e038805513a619e445f801f0c621acc3ab91bf13a2019c335871480e301544e9863d138222fc038801f074e26a402a89d30ba6044435689d10686442c3ea8f0300aa274c2e988bf06de3dec4c680c5133101c64d48071138226f402a89d30eae272c35386b30b6a19e445f8503010227441a18623208626dc28c80bd83e614c2040c05519be274a038c05513a6019c66f89d080cf01544e989c10d4e12544dd84070eae272c7fb834b117e168c5bc821d1331015645f805500ce4ac44e889c11352433c1218999010226f2033c055117e019c4cc89a9066a007c0ba8c871bd1019e07189cb074e189445f89a925e226342e693a50fce1b0403389d122d6087427a89bd136e11dc4e040678b460d0c14c4055930201544cc8067074e01c44e880bd139603244c688bf068a187c33d8c07139a171420984b3137903264c086251f6626a205ec981117e01c44e88345074e16ac05e898d0b9a49a205ec5af130222fc03889d1068a0e9c30f86910b761f54765805513320f9c35b858b0aba3eb44e64071874e26044d480bd00e2263205ec625117e4e943f588030e4a4d344db408f84620acc9d287d90fd60bfc392865a80e30154978899880cf46fc4c089d10b5622fc1a280711396019c38d407180aa266404080711379020631a807d88de0c1a038c9d10c46476c4e04067917e14bc39e91b5074207845f289b680ab019c4e88317190e270402a89a880cf0c5c4c086910cee26a454084b3190e270419089bc80b30d943544029815a22fa010c3670991002672180711c7e121c6c88e3b0012340c07080590052121471a83e3083a06843b78e4500ce140c21c8460801300a461e82af1c86356402c80211bb601c471f8009005230f471d8e45222a0424047808100fa19741264081805210e49448e5280fb00846ed8e3b00e238fc014800900b239142428e3507c63e7c6df8175090e364406d88b900fa12542538b931c6d01f628282ad0bbe457c1fc9278804300a461e802101c2036c05e40219c8601c471f84871c8a05646e98d911fda1ba436e86f50dde00b40148c3d1c76019c010807d010202f63878d02804300a40a38009017a356428184491c6e016c07f8dbf110e0b8c010406780e238fc00484950956)) (q (ReplayFast.packedGroup 6 0x1f5476581d50c26513445a41d5811e231c05088c901fa1f547658fad180e230a047c08f115e45ac87585bf0cee07b49af90d5058a175c5b785830a22469494d806f05c2150c0ea82da83db023c45790eb0d6a22d405088c9118a189430993a50fce3d5433b8803116e12cc45d90231179053687a84c1233d023e0a688b500aa19dc05088c9011e46fc25988c511761674268837a811f200c45b85ad116a19dc05088c903da22cc97891bf0966184c2ce808e83db200c45b88b50cee028446481ed0b8a230c6a0846709b222f20f6c235100622dc2d680a1119222d41a89135080622f20a6c803116e053446081ed0d6a0b720f6c8030bfe028446488c503da17342e2861326ae230a0f6c8b70142232445e90191e022a6a0a6c0a1119218844628c011186171433b80a111921884462861b117a11dc45d40fd916a03f43d788ae81fb22d407e88b70b52053497088b2829b03f445b80e30926230207ec8b50f5e421c1cf40a1916a011e02393ff118e0d040969337115d011e31e80a1008e0dbc2db4047829a22bc45a93ff118e011c35988c516d21f84362861f0c7a02841a58231056618cc12d40a1808e07b491384f90142230c35993ff118e053445785ab00aa22f434387db0ef622ec4628d2b28b6455a050c1ed244e13e445d88bd27fe231c0a688af0b56011c34387db08d219bc05093150c3e0a3a050c1ed244e13e445d862f27fe231c0a688af0b5622f434387dd0e4a1f547c687b50b02514c20584090af211a427687ab168a22dc3fb87f901fa08dc16886bd04fe1b6402680a103ea097429d82b10a9e408211bc159116608ce1b3830683db4ffc463814d115e16ac33787f70ff222e41cb88c3117a472420386870bfe11ac23687dd0faa07b49928f8d046e08cc38284ee872f45fc33c84b30a05053699b814c851f1acc462414d916a0534305863d072e22dc33c85e1051e104412681df00c10e5e33c824d08ce22f49ff88c721fa1f547c69018829b22cc45e8055008e4ffc46386b3118a442c3ed87d50ef63e34781827f2036119c30381db11720e5c0a6846f11750e5e45c804727fe231c35988c522161f547c687db0f2e187c3fb87f909f2187480c88bb0aea134458781f2808f4ffc33c83970bbe01541d683c1008e111428c906f2039011e9ff83970bbe0eb41e084192396015446388b5117a13e445d8439115e16ac3d787dd0faa1c943948f8d0f6a16042bc87c5110e184c023834b19c50f0645a88c7025a0d041fc88ae875b472c1cb93ff118e22d427c88bb117a22dc5a29035025a0d0431188af01c62302128c61f04a10e5e2268396873f230477588ae872f140c8e5400180021662086c00102190e360008f24871700043e140d1800203421b3c0011d150d1600085688623000418840d98002036219ac001208906b600081ac8627000433442f380020e7a176c00116a50a9e0008b6c853700041fd428d800211d2102c001177105c60008bb480ef00045d8406580022eb2031c001175101860008ba680bf000403b404ba37623cc351869d1dce00045da8306809307e4268895b12da25e44a085a70789011e75c81c90566184a022ce9d0a1a3a5201dc0010916046c6ca4033812a05ca00dc5190a6100668f584ef080618fa00ac07905b500060b8803300360064023803b009605cc022801523ce000401992e506960724434943110c9005601d8019003605cc00a804900be439c7bb850080bf00ec0198019003605cc97281c900760d2c025815902e221a41d68866809700544518033039221ea022c03b008a02b400d80191e6e05e2022d003007700cc0228047007606dc000c2a7000100ee0198045008e00ec102804b008a012443f801502e200cc030805f00c60194429883f10a228444214205808e011400a820518a228b42824205866a00ca01dc033008a011c153803b00970004628403b851a00540b8803300c2017c031806510a6213c42088510b8a0cf430f803b107e0bb49de883c807700cc1ad8239167e212a00ac033008a011c00a803b00021acc69a829b00770054019804700021acc9ba8334802b49ac26186a70bb2012c0228047002a06dc628803b00aa213c42884d11d62211c10281a110950056030805f00360064022804700c601940b98f4d0029003e007805482e305c401988770392227a0b8c01b05e600641898171008a011c1b383450d6a34d21b3c03306260cd21a2c03300360bcc00c831302e20114023800118a20cd64268842862716c434784f500be018403182f300ca005418943218ba6094a189c033008a011c21781b685e700cc02382f3237e00041b192e485e70c4c80182f286270c4c8df8033003e16c4347805f006619dc00d8019008a011c031817305760cbc62880050a8e0e144214313a0060cb2179c05f0fde0cba177d0050a1d00ee022804700750bb611d82c50bae405a15bc62d27210ad6118840484870ddc16c4205a3ce211201dc1b718a22122019c03b006646fc41a403b840a00ec404836306c21fec121900305d9090e102803b10120d8c11f9003065d00ee4068033106a0c5c01d83330ffe43ac8b58243056a2034417883b0c4a08141b68613274a1f9c7aa8033106a19dc15b881309660bbc40c42b7806613d441a42b5806620d4102804906ea4d7c5b7403b862e081401988350036) (q (ReplayFast.packedGroup 6 0x38427a85b9076e466c81d8481076650042b2840f023a1e847ff914d049a1a7435b40e1876e04ea03ec4d703a21254007405988fa022a023c1070052246c08f861312aa01f41d3804712d2326c3f3873b0d8243b49788906808f047c30980590052063433c83cb008e0da49718fc71fbe024c98880610d3a0c1a023c67900fa246c0838907212a12cc023407d823e184c03e830912d101f64aa891b0052041c03e8907212a3b8a03ec0e100b2047c30985d70b1e0ff408389550052246c11d92dd08d21f9c7aa910309e101664aa891b0052016408388d9272a01f44b482c3074e09bc4a492dd168a1f9c49591b50d8210da137c26f043a241a161c39f16d101f608f861304de241c12288d91236041c1b48ff706620e9c0ac8b690faa3e34161807d12910b0e4aa811f0c26041c81b8f2b0cae24aa137c91b00b24e5446c89550052041c1a781630f6e3eec3f08b69074e00a40c6831702ea25540b18ee31bda1acc4b4411f879e0f8c237826f120e246c0148353073625a42e68107074e187c312938111b208fc2da811f0fd61dac02c86b70cf606344aa8f4112560f1c49d8507017243247528d7d07764904161917511010f8e1cd8969020e0f3c1d3845712910f3e1cd89690b9a00a448d810712aa3b943f38f410d8224ac8da908712c10e6e137804b120d01f631d807c84df09bc226891b020e0cdc01489691dc62552137c91b020e0e6c4b485cd0b0a2a242d185a911b209bc4b0439b9236041c19b8317008e044631886b30cf23cbc18780148053246c1e7890702220154014839b09f624ec331896912aa041c84a86551eba1f544958ffb21890f3e02a8f370051044602a8029073604441d3439b8052015479b83cf0c26241c1cd89690052015448d835106da31f425943cf879e0e9c01486f100a90f3e1cd8969120e0d6c014805500b2041c322861f0c4a047c2378b410c86138409887e90fce236426287970d82133426e8649207a0cd42a7892b082a1644a0b439ba84a01521c8c0550392023a0d1c40708d21872089c1ed0e864cf2083c05912cd03066a0916d095208dc10f839b079d02de2688629092a19f432286b7124a187c05b93e50682238c0718971018219343e486c1210d030697b90830cf6249417f838305b600240d18f9125e24a540478505285d02de33e86450d6e24946388e7f16920ab40e58859016e0bfc180837f1736398c16c82db002a0db4041811d0912190416792571a1e426499f40b78c3e19343e486c12215011e00c8029074e246c30f804711b208d483c87d51e063ebc4aa40479236187c1a78955208617e449587d50181006605b89511206245c19b801912a6174c023894f0d661d5c9bb894b011e3fec3ea8765128d011e05b89511206245c19b801912a6251c88587d5008e119c13f40479f1a0cdc3b28391008d02de00c93ff12a5006600c91bf12a2240c48b8107129101fe05886128033253c03f83e30032240c03f89470c8a19c42018ab7011e02dc49b811307f2235430985ad046a087c4a685150b8a1ecc7d64019882200621fcc3f907fe2352208c80300ff25244a38951122e01fc1fd40198c7e02dc00c893680ff189430f90b302b2245c028890325b6184c2e6835527024bdc46a4019928e00644a88f411f5a2a6c4a685cd00fd00664a38403122e00640478f8302b233bc2e684108033251c4a4841906ae326c19387eb1ebe18fc05b8947129200640ac84131f060fec48b4413a032182449b86451206431c047811311aa16b41fc823517be104630985c5043e2532089c937087a0ffc30940b7928e252420186910872172c8e782a5022611647ae85010fce05643b5844112a23d5405b81910cee406404784670376022c0db43ff813e45ac48b93a50fd61f9c7aa84f5128e18fc00c8403091a05644a592f727da240a1fcc947122e027c1aa88031da618fa1f1c8030c7d043660e810c8723013c4a38fc9126d078e9d28612820f01444a340859ff61f54781932b0fb61e5c3ee87a50c460d342d18067047217242a8810714262ebc96580850722078a1d5c3ab00010f7e204840b0d710f6e239824c878310342504373a6221f1435883c106e60f6c1f183de87831f141ed83df078213fc35883e3933a070c53a43c18f8a0f6c1f183df113a0f0454743e38d661ac455243df8f8a0f6c3588a9e87b70f7c1ed867909662a1a1efc3e303860f7a1f1c3e306e61f1435985a91336429c3ee87d50ed23e3498884f91326265c1ff845909de108404743e387b62a1420187c50d662a3485387d51f1a1f743b485a909de0f8c53f8eff12050f8e1ed8a69009e070c4ca43db87f20f8c0e483f907c60f6c480804f07f7070c04743db87f21f141ed86b312190fe6483830907db007c98843e387c61f143598a7287c729b41ed8a67009e26441efc1c111f90f6e30f84d120d90f0654a841914fa1e2c54143ad8c1a126a1cfcf3519350e5e27c8c0286f70d2c7fb436792160d4448f425d862e04644c7825c85bb04644c4825c847b08f4980428f85c20b6212ec119131626ca0c2c3750309096e98e837480e3420c875836b00e108de1b6813121fd07563309464824f3cdc04740fd8a360fcc2a284b7226502860f68612811f023c46380fd0faa3c0c76580a11192075409388b283db173483d41d5811e231c05088c901fa) (ReplayFast.packedGroup 6 0x69e27a831713f506660cc81a7008e283c047805103320c5c27a89fb062e06a400c81ad0faa3b2c0f68613283e24520d6c68722462b84469939f014d06a6316846920ea1f5434385710aea41820d3c8d712720cec10691230faa3b2c330808f043e06967d68958833313d40cc88d704ea24620ccc31713f63d6207bc6f901ed065e2af80a6803716cc00d419383b6428a0c8c04f011d063e27d8b1882f301846a041778a0a355a0b7c5cb077e1682075c0eb092a10e428186a702de50b44ed416f81d6125421c85030d4e279ca058f5f0fbe05dc0b786e7072a14bc84389d482ef502c7af87df0f221dac4f3843f1372421c8da89d481d7125421c85030d4e272481487eb0fce1dac360817702de10fc07589b482ef271c37383950a5e421c4e140eb892a10e428186a7236a05dc07589da82ef05dc4e489d50b46188c8ea417793ce3eb49ea89c282df27644e289e713ad020607f808082a318dc0a8416d86ee0b6a0a8cf2f00f22a8a0a1c6230dd9050634689fa81331a4404c41378bd61472092c16f1d75048e3108f20821f1a4416e41078cf6177207fc44d015903e633d83da81ef063c07f4037805600da06fc637152502fe2cf88ac811b1394273805e80fb0ed41a293be80b741fc04640358cf2186a016c62506b6069c887402782ee009c4e34011820e00b480e801118e200d4743805b103e0e4c3eb405b806a016c24a80f91136003a02dc05b005a39fc07c8dcb0022367c09b84d7024a1e0202dc02d033239fa01ac03501f2372c0088f1f1b3d00d60168e7f01f2372c0088d9f01ee00fc01a81431ced00d607c8dcb0022367c07b8305005a39fc07c8dcb092e39b4743818d1136063c0cb84491bda398c01a904a805b3a1c05f807d1cee03e46e580111b3e03dc09b802d01be063444d8197252a412c0b68e63001211240878e6d0dde016c10482151c3a0b8472740df81f2372c00885db1b3d02fe07c8dcb0022048c6cf407d81be09e473b80f91b9600446cf80f7026e31c407481411bda06446b4889b00fa054440f8089032606ac76e925d02f21ba41bc82db0dba055432e80bf1c7239b20c9c175065614120c8c0f91b9600446cf80e9028237b413c80f7026e06a40b6810f02a21bbc0cb872f1cc60a5414f80091c3a0824160416d802231c4157881e82a3043c791875a8283063c0a041239bda1f5c78940df81be39dc0088d9f01f2372c6b4889b00fa0d240e4800e81bf041c0088d9f01f2372c06f812303920d22091c0f91b9600446cf80f7060a01540d487d681bf06fc06bc1c3008d01f607c8dcb0022367c07b8137092a129c0918e6d0df60f7406f40359a960a7c0b68008802300447f58e7e80230044734848b1d0500462668107002203e46e5813907ca01f471680f1006a0644727815101ae08b4736901d092e0e3c62191e91bda10648af40d79d12084c06b4191802203c463882190422082c7448e091c3a099c0ec829309963c7203ec0e7006a08540c88e4e806b13340088e87203a03e46e58139007e47ec3c2870d07ca00c401a807d1cda0634442889a8323083c06bc2d51c1100467418487203a3a1c07c80110832064406b8047113610bc02a41918596011a008ce831a2203e46e5813900221b5c6f64011890e39fc2458e6907ca3a1c07c8dcb0272035c023889b001e12548f480110f8103e607c8e8682db082470e413f82da257a07cc1d1203a0694638814f1f3e37b407c81af243a023c0c981ac81f33e7c6f681a51ad206440da8e6d03d6367c09f80f91cee496c85486e0836b3e7c6f68d69032206d46388f0b043618dc7cf8ded029e06d40838c71063622947318b4b1d060504720421b87e2199432e82e71ed6116a0f5cf9f1bda06d40d28c71156a0afc7318d69084e393c5a581450a4a10ec73b41d1834a011a0dac4b5097a31c412641ad8116398a0d2c1b518e213040d2902d035906d63eb87e5034a3fa20d6cf2f003d06661f48e7682f7052c16d411f81f600fc0c780e924c1041e0748e7681c3055418884e880a71624029806f00d60384083811f1ece0e6481784e881c3014c053806d00de19e433b841901c215bca2e40e18cf619dc32289fb224e318a029c6790cf619dc20681d102f6173c9148dbd081e4fc402984bb01c24d0ca2e4053881a4fc433c86110cee066427d80e1281a06d40298b90833319ec33b8edf092a2dcc4fd8bbf18c6317c3018bdc82f7074433c8619014e10348f28491076206640bd83f501c2141466e81af16ba06b42b7831502ad05ee30c861102f613ec10d8b5d0ea60b6a0bdc619091e1244308817a833318640e8848f09220ec48f28611081a50340f5826f02f7002c2298199008e19ec0bd82ba84df16442c485f30cf219dc13786b71b3a349a137c4fb0c32184410dc4c708922e8424a867b0cee27ec5cf82bb177e2dcc39041eb8b2216242f9861903a2124433c840d1ece178c98182da83a316442c48107023e0fc40708f6707a617cc3559400823f041c3088589095e129c20792d903324db2083c67719ba2d44914906e81c33d9c92c912b2801029e20683b7207603840538619092250042b2840f2452041c9f88f0d094e086a053c3b7014e01aca00907f078d029e81d8567076e16e49b68ee903d603848cd805f014e0e2c0308523020f16e49b69229081a0ab4511840e81c3))))) (q (q (q (ReplayFast.packedGroup 6 0x233c3598047055a07e49b2413b80a6234c203800b024e238c8cc88e111b6188c570908723aa1f5446a8f8d09de0564884818f1199049e0af800b024e236c1db813b11a646d446f862527fa237481d854f0c3e473c3d487e911aa1e5c2379070824f002c029851f024e085c4708ae10c46476c7ad908711aa234c3ea8e571d963eb446e412791be049c466814302bf200c4704143a17e233a093c00b024e234c09d83b116a24dbc2ea840d0a3e16cc33d82530162016c0b8813700da40842b785410499049e02385cb11be18840298a9b0fd21f9c3bd87970d82421c4708677024e12cc46a4127a2ae20a47e083bb09722372058c51926dd014e46b800b0b6602c4206936f1f26026c4ab805312be049c4ad821712ba188c48c90791f9e1f543098ecb1e060f042a68904824f235c058800b081a3e4c4ab85a71232050c1a08126828710347c989570b66050c482868f02be49a44ae4143a17e049a058c0b1024f200c4ae40b191ae16ac49c805312be172c48c82750682241433d80b124d2256a058d1b50c36255c0a1894680a7002c2e98919008e46644ae8053008e246446b834100221acc4ad861f16d218a426887db084a1e5c2a7864d20760bfc4ab82d90aa23c749c7895880a7251c9b483fa8017002c02384f512ba049c4af88d700a6256c30f90b90fb61e5c33c84b304fe251c240862909a2424c16d40538016049c4af8679034a148a005c127001602c402988e3032e021c0d2c30f0b8d065e023897b0c3e42e43ee87d51f1a16ac33d89250682065c2418613046235b44a280b7078e0a344a9419787fa1ed408fc4b312a502c627a812712fa014e025800b824e011c27a800b12fa014c00c80b112f218a4268811f011e013c4a1940b1f56360c3c7897507761e5c9fe854912de153c3108fc0823f070c49140b180a613d4005812712fa02c408f89430cf21acc389801a823f014c27a800b0162049c4be84390a061a9a058c12709ea002c4be863100a600644708673009e250c203940b0f2246d4359896f250a3da4309405389ea002c093844d12f9002e3398127008e13d400580530162047c29388e312f625140cc85ab046a442c20381931b5a023c3ee932512a6184c11b8976823f02c4029800b008e065c2d5833b034a00640d3861f221618a412884d103261f6c3ea87df03e620543bd87971f1a0fac7ce864d23d6042c09c8301023d069e00c83c5128106960cd8a71011d065e05880530016011c46f88d30326063c46a41938c3e09448ea854f20762b820c7c5d326d2023c0c988ce8163063c01a80530016049c27a852711c6251420382350b5619cc8da89711ff602c43ee8613264a3f9c4bb418f80a6002c09384f50032063c29388e3128a16ac1e2418f803211a40cb87d51f1a3f24469833b031d065e4fd91231ff61d5c46d40538016049c46689111202113400c940b1ebe1f7c3d788fc8017049c005819700a6243430f90b90fbe011c0938911009e023c48681a5003218a426881c302150696093844d1221014e093800b032e011c0cd808f009e25ec05b895308de13ec09780530965066e11a833b02c63c1c18c83251ebe18043ef8a5c832f238c02781968333058c8858f070faa3e3418c4197811e011c0e188ce8017049c0cb8ae10016238c466804f011e0394467400b824e13d4005891113f6063e3598010801713d40238127032e063c311833b14ba1f547c68f030632023c31b830f01be171c005824c831f25c4484819b009e08d404781631e0e4dc448e415f8cf617342e285cb0c26256449c85b3281d049e0af81270256063c48288d7043a021c4a381710c5a066478485cb26a624e20ccc3411231063e0c7815f024e08740cc91b515c23d6c49b872b127906660d6815e831f0664309804702be049c0958691119a36b448081971212188c84391db0faa00647658a431f5a2c240c7890a8333057c093812b25e223342d58f5b1202065c4848623210e476c3ea80191f1a3b2ca0f8f8b1e963eb4365415f824e04ac0af85ab034e184c0d28f5b033224344a0867b048a0f1a0ccc5ab1eb6189430f9089033242cc2e28159220e24041f08018834b069c309890512b60d84312861f21721f6c3ea87971d964b3c0d241a78b9a069c0cc895a834f17340cc890d034e17eca228f08834f17340cc91db2172253c3ea8f371d96437404741998c3e369c54d415f91ae237c46686250c3e422476b8f4b11aa056479b90db220e023c5708adb0c25049e09584f5121e2574093819902be25e4312848307fa4ce4845415f89ea04ac487815f033313d4095890f12ba049c309819912f2069c4a8942d128606b6043817126a5069e27a812b043a243a0ccc5cd09ea243c4ae80470cf605a4259895082d31894193877f08d20adc83084d10816126c09c80fb16aa05a43b08702824f13d4095890f008e25740cc89790c4a069c30981270b9a0d544a88a9b09a2042c3f641a789ea06644bc834b0256243c33d895d048a0f1c4a1833102b20a92093c61306be049a0ccc4f50256243c27a815f0c260d54491415f8b6619ec27a895d0782250c30d81fa8257011c27a819912ba238411a883110661a4420c81a7035a290c193812b0fce3d7c392873b02be0c7c0b2860d05a213ac1ef85750daa514c929825f03c2004486b86b6835b13d40cc83511245) (ReplayFast.packedGroup 6 0x5c080800303a501c67c88005900616fc9f1916b0bea19dc0ee807121064bdc28281e7000a095404a806580ca305c0b641e78cee121c23c816c83bb05d44f58cdf0bea19dc28280c50392006a0dfc2ef0c4241d40f341b582f604920d6c1cb039a1834300849b093219340208389005e00ac12c87fc808318041698fc10c9a048402086fa831725144bb83bf12a5058e53d811983162bea087c10f023101d60b1807483430cdc39d86c120361804342419789be4d0a0c9c21f046e14020c7c5150b8a2f7a0c3c5ad0809060e2df916b047e13d497a4055808e015433b84db03e6033a0c0c1c1039226ca0bfcc07123d035e06b8918804303046a084a904020084026417b8166035e06b839082bb02cc00d81c1158505563178faa812306dc77d8090829309ec39c410982aa199492b40ed8a9617f40c38532800b31fc33b80050baa179c2eb85e5209603b404481731fd204241bb8148800b19dc31b8379222a19dc4f281d30982001431b942705f60a8429f92bb23bd03b663f85e70cee27940e98005070a02f2072c54b02fe14340c08df481a70ce444140b3837e0e4203acf0726e215dc072405f82ba0d5c845403b83de01f402f4029816600ec035807300521ec40bd8133180900ee01485f700ea02cc01d87b1237a19ec8dd80ed0966082463f80d281db1ec419785f7211a038c2da92d325223d9483e85d1248602242b7801707e60bca069c39d002101d603a806d01e22d72059c03b005217dc82b80b302a611f4078806d01a63c3c22a40d3805217dc82b80b302a603c403684890f62121c8de80d301da4eec0c740d3805202cc2438ec30f620cbc33d807904d61f3c06940f180be0bb40c140d38bee142c7a8918714c902ce014905700761ec477385f70cf60b6c5ae815500be468c1bb403b805217dc33d8f2f0cb2199400a40298cf602cc014803b090e00ec33d80d304d63b0a069c0f1005200ec0a981ad0cf60ab492b847d0a8e2f0c2c5824d1dce034c9f88ec30f9e1a94284418f930e10c40088eaf126628e448940f1807600a433d832f22e2167c12581dd02a6495c25181b4807700ec33d91bb0966036201dc029237a00ec978818f260603c433d800509163b9c38b84f6831f19ec0029082807746f401482d9031e16d40f48267007613da0c7d1bd00220e7463f801f0107002c27b4029a3760b7c16d8029065a4bdc19781a1048a020c15d82e31a6a064a014c2df237a00a48418ee71dba4c1c2ca81dd0072020c437852d0e2e0a3492b818e805346f433d8329032e0834014909d21ce0f1c27b4029841a0b6c17180d318fe082c1068c7f05be0634977802901061f92106c1970cf60b6c069826b05c60b7c978808303a6375c6d5942f0691065e194820906c60b6c17180d305be2d3c0e98196841750bc02a42098f9e14120fdc2e3259a0b6a0a4c38501cf006c6ad8dd10de63274323887510e6039c0a441ed8d6e2e520bdcee705c605ea0f5c6b317ad06d608d848905e506b611487008343088c897413386160c3402f412f8b9a171430980c1123d04b635b80ef93f60042075c3910035033e0ae80c4817b070400d40a9803602a433b80ce8153006c07f86b7044229b4568891b067a004200dc0eb017a269c097812d134a50b44d180ef099e216c4d6801b0b8a02a2077c12d134a269c075812f0d6a26c407781a8825b269c075812f08de18d409986b5136206b47ac86c7025a268a099c12f014b11bc80a882310b60292097c0eb135e023c34880bd134e04bc4d29089285a26c44d180550a0a29e475e84f5134239ec0d08189168e3482097c0eb135e18944d385f51362187c859821d024904b672b8fad135903ae4d980eb27fe26c2075c67903d601544d38495025a268409980eb135d04b64d39037135e40d43ab8623135502f602a81b51362269c05e89b3011e03bc0d48f590d8e26944d18fad09be11bc4d6801f025d03be047812d01de4bdc84181590696419a0dac803017a26cc4d084cd237a1ad44d78429134617542d88677011e007c0da81ed1f9a07ce0e98033820200ca0f6d1bd0d6a02f40da808f003e26cc4d084cd135e10a44d1916b081d06d68de86b5011e007c05e89b3134213344d78429134619dc23c848703a60a1c20a82ac817b4ffc05e40eb836a153c12840bd9362174c4d380eb0a9e07b44d585a30c46421c3ed879703e626947e091d5135e268c3598659017907ce4d389b103da26ac84387d51f1a1f6c3cb85a301d6153c26684df135e165c0918605135a3f241cb89a283db03ac2a789b1099a269c3ab855d135e26b41288627134a1c74237863b035903ae33c80eb03d72694237863b049903ae4d885d3036a26bc35980eb0c621d5c4d189ab0c4602f20dac9a704a240dc4d0903b1356421c2a887db135a1deca3b8548817b137c4d2885b09ce13940e881eb062606d44d085b3017906d64d881b5134d07ae26f89a51362269c81789a1036b06d482141d1866a4b4a0dac0ef011d06b6183812c834f091c15482a30555069640183b88233046412e899e832f50bc047419386c6023a0c7c4f701b1057e6ad8dc1070632720a1c08f02ea314209dc6790641049e0c68b8d018a05f4064405b824e238c029800b2332238402d88d302761d5c46f80470326113446a405b8ba619e496c936f016213e4351813700b6)) (q (ReplayFast.packedGroup 6 0x11c01f800d121a000c021891106e6002c47f4043864e05a47af85790f6900362eb803f003a125435a8c011fee242c488800d0b8a24048308ea507fa100c28288ff01961a6ca06403f806211a4023801d000649f49e58edd065a1ac435a8ee7235a184c0ac859f049613b4366878f11c625ec3bd82b309a2070c8ab808f0776043460e82f3090a122c1d785871c5d00c600e80312046200c4894031808e3d7c193892500571ac443140258006233c11a823111fa3b74309401d803a00ac0238025064e3d7c8118913206218b435a892109a2042a017c05b11a100ae9d1801d0c5a011c34b87eb0e4a009423483270efe00bc7af8003006201bc27583170b0215d42d88089028200aa017c043007e127a015c02f0056097c3fe40898006011c00e803100de0c5c01282b702ca0c9c7af846909d6102c2048581039605ec0c6862d0d2e1f9c39d90230efe1a442d88141063e0b4435d86f702423e7426684d11e5e01de818811880df00c40128047003a0c9c7af846909d615e41fe940b056e05ec8118495000619dc7cb88ff120205a42de890d281a40ac2ea8c0104560a2c5f482ce806300740238025064e3d7c811862d02f60adca05846900621dfc7ce82ef09320f74036c047039a118407b8770806305643488047000613447c186b502c604ac4864025923205ec48c8003003a011c31686970fd646fc4ad84d1004a184c3f487970ef61c940c6803106c624140d691288063000c46b891906660d8c482402586da035a00ec01d12be0dc406b401d808e1254001801d004a249447180310c260acc8df897b09a201bc2808505036206cc21c818d00ee01b40448d55040e36e2044c5d50b62417427481531a1901b6492800311c6184c159818d03ce389c68d940700d901de038850506c614140d981b1124a000c48894071ac6081c6e2406f924a000c4718613056601bc038892502f6000c73d940706c62442038c003039d01be4928159000605ec7c18911280e38aa036cd550dbe36e2022c36302f500ce79784790a4500c600e802506da0d840634025804a0d941b88124803b11a400184ed0f2a3eec00e93ff124a238c84b8910804b0dc40bd401d86ca0d8ca44400f87020022001d2b1000500160bb808e8007000c02388030bea16fc33b8005248a337c007801d12be256c4a384d122d64f8c2148939091a14dc2ea80af00c21e0ca0d806f00da0ab4126856f004a02fc03b401d8006011c66f800f080617d42ce8803000a491404d85bf27c600c4811801d1ebe24844bd87ed064e4e941a58fc70c2500c64a9801925ee420c0ac9420803b45ac2468047080619dc234902309a21e443c78f5f1f1a1da43bd87ed0f32455c24e849b0a1e0f7409c80e908b200744b8893d1f5a14dc0bc896a803b1e5c2d2875d0746048c2118557078600c4933400f8bea000c2ce8047100618fc4988811126a203c49484d108d245aca16907505de1f1c2468b0f0c4224b2002ccdf000a000c40185f5003a245c4908045001e05d200ec5f5000a056440185bf0cee00cc8b590eb21aa123402281750fe60074280928d00e2165412080012466040416f8081020a098c9c286af055a1242040c67702d901c62f48272808b000c86a916b21d617d42ce8047000a0564127867d0cee0c5c11f81070306420c16685e704d20d2c91581e707fa329c104854b068e1d2436d804509a2251c8458952808b35cc06e8d208067000c2fa894f12b625ec15b834b06a2420c48640058006200c2fa800519be14142808f830032003c00ec5f5000600642ce8047100616fc33b916b047a435429b861300c2123400e895f12b624a448289570e8216948d48d4128a1007621c8469003a24c44088935101e24b426881be803b11a480c878f1ebe1dec3cb87ed274a25ec4b884d122ae048c2d2875d077625dc2a79348801f19dc4898919124a100c0979060800b17d40018803000a3e0c2df868d001e23f44898df71ebe1ac486a87ed01422492007c5bf10061a342fa8003000a3e0c00c800f121a23fc482862920463d7c35890d50fda078c488400f8b7e000c002868d047a45ac023867721aa184c1a6800f08e611c423c85c700c2081429b85e701220b8c022400f800616fc002868d21aa184c1a6916b008e19dc126800f090e046c00e826d070900762f380450116090c0688090801f19dc16d816d05d606e2002d2f70006023c401817b19be025a001c0050bea000c05680810a0a003c33b80c525ee321a002c0050bea000c05680810a0a16fc33b817521d61db40e985e70065001600285f5000602b40408505001e200c922801d02ea3d440c18ce10f4e022416b8fe9092205cc90d80f921060b940af80e6803b17d4093800e800b17d400180ad010214140078803055a0014922915f015e314400e92e8800b17d400180ad01021414228916a800745ac0018487034a45ac401800308f217d424382ad000a19dc922915f003e05b40dd400380e2001440181dd0006491400f82648007000c0d2c01f03a5000e00f916b1006122c84c807100060392012c025034a005a0eed16b10060774246848100e200140f782bb0356000a0f7c80322d607742408071000a194421780ec83bb01c4002880322d619dc246824d085e000c072842f248a3f4a001d0eb0b7e19dc3f98003097e4c7c2f38f648007) (q (ReplayFast.packedGroup 6 0x2b0451d8f2d1f063e1c118824902b201848f584f51a821e44558818715b9008600281c9159100760078017031a001c0028003038a071c0e489fd10f22b2453b8ac102c2067c0698235067211a431484d10f2a1de43e48fbb0936455c0208324802f0604002400f800a2b4c2fa80ad0165002e0038645003e0012003d1bf074e001400391bd0d62072456f4007a37e0e9c0058005017a002c0028007001e0ce453992ef146e17345628017000a002c003800f06720d8c539400f874e002c56280050382006c0078a7325de28dc1b185cd002f0cb40ac93c70ad9003e56280050cee058460a811315b2030451b400b801a0e9a003c0050006200c00391bd0d621ad450e8a0113f2283420185f5141218b423b805f0b9a260c97789e0800f19dc003800b074d001e0018677000e002c50640078006001c8df93ff1439002e10b86b50065001e0028003000e00344f1800b0d3100360e48004800f001400189f90af627b2002c007000a000c2fa88d4800f001c0028677023e00142fa90ef0031001e00380050cee12cc48b40078d2200142fa8019128e46f435a88030b3a18fc9788f810c2500164018005001a249448c80070696009400188cf092a19dc4898df70b5a100c3c89061031e173448f80210c25003635880051232001c1a58047001a3ef448f862f06f624842688fab122a177c954400d800a001c1a593cb124a026433b80690c26030409788fd0c5a24642348047092a41840f284030fd21fb43bd810b063a134403b4005800a00340078006800b011c1fd86b50d620014006800712f60d541a885b10c26243400b85291e72153c09e40058b621ac400e80070cee0d2c01180690c2600847d2808f0bca011c2688629001a1254002859f0556032c2c9835106ce24140b78900800b001c32286770696008c03486130042011c2688629001a1254002835106ce24142e2816f0b4209844804005a74619dc1a580690c2600847d2808f0006238c488859306664e7400285e31c4e0fcc1be913305d2392200ec00d000e0d2c00e8ea31dcd0076003800d00d2184c2eb85f2801b001c006801d0b621ad42f6802b002f25ec00b82568057011c2688007003a003435a84950b3a17b433b8003026e0d2c01580691f4a184c164916d00620d441b389051f5a17140b7846905de1fa49e390610b421dec20183dd00da126a018c08f27461674023800311c624442c989770666032c0028e6f1ac6342473e807b267e0fac2aa8f3d006e04d401d402b803a008e003834b000619dc9788ee7065a184c0ac835511c6257c8f5817110061e446a0893512ee16b415a401d8d6200360038495000600342eb85d10baa174c95086130a020f541aa818b1d6500362d8800d0bdd005e4ad897b08d20d54309916d07ce441c4b983fd02b21e347d6400d800e0d2c006861325524f2c034400d801a08ac003834b092a007401192a90696011c33b8fa5011e00842b791f307ee0fcc63f850101964fc42cf8017257207f41c640238cee003400e8007059216c41a58495068a159c011859d1f4a023c099812905ea0a4414481fd04a60ff40de85010536045c0ab84cd027e1ed43c7877b1f3a2f341bf8d9280474aac003401d800e0d2c9e5400d800e002e1a5800c800f011c00e8031000e13342564007801624640118495003a00c475285010baa16c47508007001217c408487e2800f00c400e804700162464011895f1d42000c24a8ea50a02175431686970fda1b0c3f5872911ae19dc0e5802b0c2601c42e68283042e300402b89590a1e34640fb8485000e3a3a015c2c7059202340118495008e002c48c895f003a00c47528505031a000c46b895b00564f2c48240318016008c4af862d008e246424a800311ae007435a895b09a200c401c807101ae4bbc0c6802b120900e600188d71232257c02989290b5a0ab405a80470d2e1fb436187eb0ce200e430982b3046217346148cff0f46106c28740399232257c34b87e70e76000c2d888d70bae035c977905d120a3bdc84b8159191500c600580031232008c4af86b512b6011c268862d092a1a5c3f3873b0fd21dec46b801d1d3a14042828439006238bc15c82b30c264bbc06589051ad60ccc11a831f212e05ac1d640318046125400e80470016000c48c895f0d6a256c2688e9d0a0a063431686970fd61ca446b8677056204dc2f68d151d3e3a441f5802b120a4bbc7738613045e072c2e68285007a0a0a015c4d10c5a1a5c3f3873b0fd21e5c3bd87eb0e4a0ccc11a81ad063d008e00e802a801700c4023801d092a000c2d8803f00861344005868b1d4a3a840e18487055a023c6d190310396045405a86e91a321b744318501069210e46e7924f035e35ba005c043008e134401f800b062e00c400e849500061ac49d180231cc23974002850080470ccca0383271ebe408c01740058baa16c40018677090e2d24156848505b60b7c23c80e1061a042422d824d00fa417495182e900e200e401192b90009010e01f800b006211a400e800311be0ccc015897b09b2200c498403f803a003635a80030cee21c42b28150801711a4023801d007e002c48686b518023fdc48589110c560c9c3bf831c801700c4001803f119a002c30982b3003a011c24a864509a2010c48886b11d4201c4004400b807e011c006890d0016466402189108017) (ReplayFast.packedGroup 6 0x39e2037c08f1646259201fc0352372184c005801b007e023c1ac808f006a01a40bd9027123100fe30980110ba6011c9b5837126d2000c17e81af029217ac0508e70803700fc359801b002e01bc18790f521ae017478e8abb06ea037c9aa800301b231ac03c406f8036005c87a90d700ba1c5478e8abb06da000c63384c080bb43d4187852f0912024200dc03f006a01bc00d803d0d6600c41a88089061e014c771808f26aa07d402e854f0ac21f2c01d401b807a1acc02380890036137c9a185ed070e3132037c03f0d6600d403a833700de022486b91c1123a07842d1862312321a047ad8bb70faa24542a78ecb21ca02ea03ac03f0d6600d48e0808909be023404780f500ea255c0ea91308037006c87a405d832e022201fc00b014a007201ac04700ba244401a804f013900d602e8911007e025448680ab006a188c05340ab807e168c053c757121100d6480805d12220254486803f120a475401a8018812b24044828095013b05ec47e409580ba244401f809514e2006202ec03f014e2434312805d120202bc22f88fe80bb029c486803f013a23fc85387d51d96029c02e890c814f00fc05588ff014e240405989050faa3d042018f8d1f5a1ed44858e570031029e01f80ab11fe16a405385cb0d261fac3f387690d82107c24983a10a5e2422059c03f015623fc24990fd1212470400b40ab807e46d448485a3014e027405740a7807e18b431580191216395c4808f5b12090276482803f014e2424311908723b61f5400c8ecb1f5a242c72b83cd121a02740018b50814f4ff48da80ab014d02be01f89010b961a4c3f386c1120a421c7ab90b9121223348da80ab921a027604e87e70d8200fc7759087121102768e7890100bb00fc30f890523b62a6c02e801880db01b40474055929e02cc05592ef0166291c0578055015602cc04e804f14122c046d68b14815702cc057804f16022a3413f8467162a438c05540b3937e015405b8a4701662a343e683ed164d02ce05b8a47065602cc3f380bd016902de4df8055016e1f547818323151a3b2c86e804b164d02de05b80ab151902de05b8054817b015455e8343129d02d63608f5500aa200458a40b3937e2c9c7d690dd01662c82057c055164e02d454680af0faa3e34a278b14816b015405a87e70d8202de8439125163e038c50440b58cf62c9c7d68b21016a030452340b5a89a2af2059cc07148d02be4a780ab80aa0cf4892908721fa282458f8eeb0c7d02865a482ad1dee0b3c82e409d86d6420a03fc09d12f6232c488895f096600c402c800b0332333404d808f09f6064c4b8807f1289027626f8ee08137027404d8952813b25ec018861f1dd6038c8cb893500de153c76887db0f2e3f04023409b80b23bac5f884b28133146c02c40978802002a04ac4691f921e3c3bd825122ae20a429e40918aca509a046c63502621bc49a1830f1e8a224c27d856b265a0f42044c01d00b1004602c8010810700c405b897a81034794010407d802e152a03dc0db1bd1000e001808280ef000c09640278006009a024c003009101c600189ee80df000c41b406d80064c3a034c0032001017e001883080b3000c35b4057800625e202ac0031649014e001895c809b000c47040438006254201fc003121d00f600189228077000c4ba40398006250a01bc003126500ce00188328063000c4be402b80062a7a012c00312dd008600184f68003007400080210a0a000c35b85d700460dd40878ea48047000c01140218006000400e802100471adc0144021800600040f4801d0d6e008416d92cd1fbe0612010c0030042000400e86b703d207c42da82d51fbe0dd408780231b4632041758dcf25a644e41eb8f3b03da0d22011c375021e4bac3688c81009a116a010c0030002007435b85b500420c3401183350ac617ba011c003003a1adc96940218c820b6c966825b05f1000631e93370ba609fc33c81e90b6a008486a800080430e9403040018006174c33c85b508e211cc03084d500020a6c1d2813b0a0615f403184f719ea011c0a1800713c9007618782db0c6e16d408e801d00f213942c8885b066a3bb200ec01b061e07ac06c401b8006047418786370b8e121c24584f7049a19b47d880ab054d005e00189fa801f179c2f580948017000c077400786364ba2002c4f3000613dc97b80830cf6186c282800700360014006800b03822ae2002c67b0c364bdc002400d83822aca005c00300162b1c56489f30c5a172c848400ba85a42f2003c00325ee02cc04140058b66105c1fa4003a7fe000c00680050bea15fa001c0070c8a00340c680a9000a002c00780170006074c24380070c8a00340c680a9001e000c00580e50009000e0038645001a0634054800f002e002c002801d01da11e40038645001a06340548003001e005c005801d245202040dd401d801600340019229037606dc33b8202802f0014006800b000619dc7e68c8f245206dc0dd805913c9003e9d180070c8a00340c680a9000a002c00b81d3001e121c0c4854a802f000c27a92d4801f001400581d3090e34842868d1c801b001c00686250ce2002c2d88005000602cc0ae801b038227d400781751006504c5568055013a16b420185c30bae2d942ac8a32801f0014059801b02ba002c33b80ce801b17d400785b1000619dc00e868f002e4bbc010800d13fa)))) (q (q (ReplayFast.packedGroup 6 0xd600480250001006e020862d0012000400a81a911ae3c242e685c507dd00260248919043a010401a8009141e03aa004c0410d22006c098818d0012248430f8625092a41dc02c846b08da00bc2598cc319722f4432980210f12122c20c86f719261d143df40418082013c2268000809f012c020c92502f600240258009001e0d8c79b80470cf600544a988e3010616ac3d78637233e2aec3ee87d512be000c3928f8d20460f143da8935128a16042d98041016203f45a84049843a0022022c0eb21ba1a5c7d6861306ae05fa019c5d7058a028c7e3400b8052002a00cc01f02ea0012006c0591d49001601c800501d600344e784b303f500360038005007213041578dae800f001c01c84b30001001e01c8005000e00340458232801b00e400682af000a13046d78005000e00340198047003231fa019c14f0962021c76482ad220e32d2003c615000a00e400682af098211bc28b8007220e01ac0668daf0126011c4f2802108fe1c44001400d81d637f400280eb139e00e4045802101d6273c00282f1220e00e401984c108de05c4238851700e601146d78049085a0a74227817b0382003405c8a32808b003c00140398cf606d45f74005800a00e4075804f18a2016c0228679055e174c2d9827d00a2005c03d405180a2018c0f4827080a310cc1d58252808b03ac628804f06ea014414f8280800b03ac02b805b0856014433d8c51055e013c2d98005008a035421a8d4b008e37bc846865f13c9016e0108d7a80af11bc3c980510c760c1a028c0591ef100360068914801f08fc00793bb1f22014416d92f7047e3b9c33d87a706ed0146007823f27763e4467092f6801f00a497b867b0bce003c2c78f91047e3b9c97b867b25760192027cd57037203aa024c17d1a91006631e8018808b19ec1e383a909c605c404c902080834084779930a807f137c046403988e61c7a019c18d019100be2378495026210545e88cc30cce121c5d9402d803e4e9a00cc63700b1005600c8015005a0d0c017834111a2235c46f90a70faa3e3481188d51e6e05ea016c019005a00be0229082805b0d041a1805a802b00641a18015011e009633d8f2d02e2148a00ac0190cf6063496192f10c6e0c3c87a8015284e13046e682fa80330d0c0044001803200040048035007a24940128613005a2d04467402d801224640128613006a002401e8001124a18b43a087e70d823d5481189131dd6421c48e4025800201b4162800100122464492803d23b6188c01640018002002401e8025011e00d448c812523d6066c7af88cf0fbe0b14843802da34a2472000c025092a184c0048919011e00d41ac8239007a19e476a90270faa005c843863d000224741ec83c905bd00969ba80130012011c35989210c5213440278915123209440aa8d830a9e516448f4013807a00260048013089a0062009c02f005a00fc01c80090036015c009854f00a6011c2688041007615241dd86291b05004e016801b00ae011c02480250c42144c01f80390c521344019805f006a19d432487c90f8e3d543bb8053080e11a48ab8f2b1f3a51a430783bd02ca059c1688013192e09da024c02d0036015c01f8039005e1344020803b0aba465a020c6290a7200948cb854f0fa236943d585ff26b100be016803f0072002433c801b00ae011c2e9804100a618f49b4802f003213440608155007501060168068807f00240c8802d031a01a2004c047005a006c02b80310c4a00d41a8805f00b2002c0048279274a1fac3f487290f2e00fc24a86430082153c19f8591190233341ba81b1031a06ac5e8865317ea03ec08e81cb039a0124012909907ee0742024c621157e192418084d308c5010632180310b9a465c01285b50c2e00ec2a88cd1096500fe00d802d00ae00c43128009274a1fa43cb87eb0e52173402c800b006a0d4400c85b5007e153c8cb80250aa200ec3208616807f13447e0864f0c420bfc82380248013184c016801b00b2002c01a803106a2015c04b82c50a9e002401f80190c860cfc640836d00d100fe26891050fd21e5c1c4864e805b011c00d8041005a012401a402d8082016401686131fbe00fa020c679007e09fc02086130bc20dbc0ef85b5058a069c030404184f2070c020808e805b00d419b803f049e00b4028883912e202144bb808300fe0062028c3370da601442d18956805b00b404d404992f601444ad404186e2184c7fb85d3006a05ec9b38019069a06843e48779031a0cdc13f804f08ce012402089412816076c7df404183960cdc30f84d10c52442c8ab81a31f3a11740e68815008101260e5833712b6206c30f84d10c5215cc24c849b039a010201fc06f00ce00fc024406f806a0cdc00d801080cf019c036c077003718dc00d406780161a7c01f802e809300d4309834d066e000c72f403f801600d419b8679008e0dbc0018e5f02f63a0434e83811c5217b42f58e7104fe01e423d82f70dca0b7a017c071003600442e986790c2600d41a6802f007e16bc00184d51cbe379c1b8806c805f01c43098035069a46e40248071003600443098035069a011c46f861f005e0a6403387dd0fb61c943bd87970c0e237c0388035089a00640fc81c3035900be2d4802e80930acc2d586390f5d00fe00d80110cf2011c13f803f1e3a0b6414782df02060b9c03c8481089a0064037804f0092) (ReplayFast.packedGroup 4 0x74a1380910032004a00ec01b0006008442d90d7061e184432f848717da2cb4244803f277e007478e4021803e0164666401b82220dc401640038036007c02c8003000d006e31b830f21ae01e4a1380910032037c0094019861e00746fc932d1b9a4d52009c07d1e3a1702006c5890b1a16d42d985af1e5a005c2178fb5002218dc38a8079004204c406c4009890e2fb2003c00701fe0062003c3a7000e00ac00c818d015a0164321813108de075c0044007800e2a8419e800d01d6056c0ba80050a0a2f74259400d9542063405680590c8604c423781ff001300bc2624007800e063405480150021001e1d380eb01e6321c548835d1665000e14b8c7e8003011c00080eb000e070c01e4001800e004c0038053000e00f400080310036184c1aa85cd00120134023944d0fd61ca414181f500063cdc1b18abb00860164006867f0a02112c01b401b800e0004018867b25b6056479b80c10086419401d4001889a012c0004009800e003c00940078036010434880090a0a001c0ac804701d600040bd946d122e1e6c31680448037012401a80410036187c49080150352256a00dc0410092476c0208049006a1a4402c80090002003c48c800300362892024c041006a0024000800f013e245c02a88d50c3e2da43ea8ecb274a251c30982272165)) (q (ReplayFast.packedGroup 3 0x4e001867b0cf2043c1ba8be118ae00360928015004d001e0018005000e051c1b78506800f00342eb82c5047609e4127800301d6001c7e293e105c2281c0ca8c950706085415e872d0e660514181400da1aa441c001800d000e1d3a006c2c5112e00ca003c003000a030c0ce801f21ea04741534003800643d4006801b00b200a40038ebf0fae1f943288080801b000c16d82df044a43d400d805900221f5c3f28029002e2d3c2da81f110f9000e00d8003004a008a001c01b001a000c2cd861100420c3c86b8013085e28640ec8019090e2fb46de84348033435c18794270122006489640138036000c01090d7061e) (q (ReplayFast.packedGroup 2 0x2a006c00300b2174c00f8d0a8013000c31b800d00f22e84004400d8006003426092cd029619e45d08039002612ec9a1850719ba15ac06180f0801b001c02e8714800f003c0018175000600140038111003d001e97b80070026000c1ba814d0022001c001801306ea0534087800d00b237c2006c0030019) (ReplayFast.packedGroup 1 0x1001243d400180070009002600180090016001600f800480170024003c00d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31965 : (runProg 6 (evenMask 217) (s31965,get4 s31965 0) p31965).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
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
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h46 h47 h64 h78 h90 h91 h94 h96 h104 h106 h109 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s31965 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3981 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z961 91),Z5135,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u53 Z1877 53),Z6370,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u57 Z2918 57),(R (R Z7396 u47 47) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z186 1),Z4506,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1146,(R Z5535 u112 112),Z1146,Z1146⟩,⟨(R u106 Z2169 106),(R Z6600 u64 64),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R (R Z7763 u46 46) u47 47) u94 94),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4815 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1412,Z5722,Z1412,Z1412⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z6825 u46 46),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3443⟩,⟨⟨(R u16 Z655 16),(R Z4914 u112 112),(R u16 Z655 16),(R u16 Z655 16)⟩,⟨(R u16 Z1614 16),Z6070,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u53 Z2735 53),(R Z7043 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4024 u78 78) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),(R Z5222 u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1948 u46 46),Z6442,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2948 57),(R Z7640 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z250,(R Z4670 u112 112),Z250,Z250⟩,⟨Z1173,(R Z5571 u112 112),Z1173,Z1173⟩,⟨Z2216,(R Z6654 u104 104),Z2216,Z2216⟩,⟨Z3246,(R Z7790 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4835 u78 78) u96 96),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1470,Z5808,Z1470,Z1470⟩,⟨Z2576,(R Z6875 u47 47),Z2576,Z2576⟩,Z3505⟩,⟨⟨Z742,(R Z4979 u96 96),Z742,Z742⟩,⟨Z1712,Z6134,Z1712,Z1712⟩,⟨(R u117 Z2752 117),(R Z7141 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4068,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5261 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2001 u47 47),Z6498,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7682 u46 46) u47 47),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z315,(R Z4745 u78 78),Z315,Z315⟩,⟨(R Z1207 u56 56),(R Z5624 u96 96),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2236,(R (R Z6698 u46 46) u64 64),Z2236,Z2236⟩,⟨Z3331,(R (R Z7847 u47 47) u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z560 4),(R Z4856 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1515,(R Z5851 u112 112),Z1515,Z1515⟩,⟨Z2647,Z6920,Z2647,Z2647⟩,Z3595⟩,⟨⟨(R u16 Z762 16),(R (R Z5029 u109 109) u112 112),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1787,Z6202,Z1787,Z1787⟩,⟨(R u117 Z2789 117),(R Z7245 u47 47),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4400,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1102,Z5311,Z1102,Z1102⟩,⟨(R Z2053 u56 56),(R Z6550 u94 94),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3096,(R (R Z7738 u47 47) u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4766 u78 78),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R u91 Z1372 91),(R Z5652 u96 96),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u106 Z2272 106),(R Z6738 u94 94),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3385⟩,⟨⟨Z609,(R (R Z4883 u78 78) u112 112),Z609,Z609⟩,⟨(R u91 Z1590 91),Z6010,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u120 Z2697 120),(R (R Z6995 u94 94) u104 104),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3645⟩,⟨⟨Z864,Z5070,Z864,Z864⟩,⟨(R u4 Z1828 4),Z6260,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2847 117),(R Z7355 u94 94),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3996 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z976 4),Z5162,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1888 53),(R Z6386 u46 46),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 Z2926 57),(R (R Z7530 u64 64) u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4596 u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1156,Z5553,Z1156,Z1156⟩,⟨(R u106 Z2177 106),(R Z6614 u46 46),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3183 u46 46),(R (R Z7768 u64 64) u94 94),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4820 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1420 u26 26),(R Z5735 u112 112),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R Z2452 u112 112),(R Z6843 u94 94),(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3470⟩,⟨⟨(R u16 Z666 16),Z4923,(R u16 Z666 16),(R u16 Z666 16)⟩,⟨(R u16 Z1623 16),(R Z6086 u46 46),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u117 Z2739 117),(R Z7065 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4031 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),Z5229,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1968,Z6457,Z1968,Z1968⟩,⟨(R u57 Z3002 57),(R (R Z7648 u46 46) u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z264,Z4688,Z264,Z264⟩,⟨Z1178,Z5586,Z1178,Z1178⟩,⟨Z2221,(R Z6666 u104 104),Z2221,Z2221⟩,⟨Z3259,(R Z7806 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u91 Z525 91),(R (R Z4841 u78 78) u109 109),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1487,(R (R Z5817 u109 109) u112 112),Z1487,Z1487⟩,⟨Z2584,(R Z6891 u94 94),Z2584,Z2584⟩,Z3540⟩,⟨⟨Z746,(R (R Z4984 u96 96) u112 112),Z746,Z746⟩,⟨(R Z1738 u42 42),Z6150,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2761 53),(R (R Z7169 u46 46) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4088,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),Z5283,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2021,(R Z6518 u46 46),Z2021,Z2021⟩,⟨(R Z3073 u64 64),(R Z7692 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z323,(R Z4750 u78 78),Z323,Z323⟩,⟨(R u120 Z1218 120),(R (R Z5631 u96 96) u109 109),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2240,(R (R Z6705 u47 47) u64 64),Z2240,Z2240⟩,Z3351⟩,⟨⟨(R u4 Z566 4),(R (R Z4869 u78 78) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1526 u26 26),Z5958,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨Z2660,(R Z6929 u47 47),Z2660,Z2660⟩,Z3602⟩,⟨⟨(R u16 Z774 16),(R Z5035 u109 109),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1796,(R Z6218 u46 46),Z1796,Z1796⟩,⟨(R u53 Z2819 53),(R (R Z7254 u47 47) u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4440 u96 96) u109 109),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1115,(R Z5512 u96 96),Z1115,Z1115⟩,⟨(R u57 Z2095 57),(R (R Z6558 u47 47) u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3100 u122 122),(R (R Z7747 u64 64) u94 94),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z4772 u78 78),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u91 Z1376 91),Z5677,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2293 u112 112),Z6746,(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3412⟩,⟨⟨Z620,(R (R Z4888 u78 78) u112 112),Z620,Z620⟩,⟨Z1594,Z6022,Z1594,Z1594⟩,⟨(R u120 Z2705 120),(R (R Z7000 u64 64) u94 94),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3675⟩,⟨⟨(R u90 Z895 90),(R Z5108 u112 112),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u4 Z1836 4),Z6274,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2896 120),(R (R Z7359 u47 47) u94 94),(R u120 Z2896 120),(R u120 Z2896 120)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4003 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z984 4),(R Z5173 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1907 117),Z6402,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2935 121),(R Z7577 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4621 u109 109) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1161,(R (R Z5559 u109 109) u112 112),Z1161,Z1161⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6626 u64 64),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3211,(R Z7782 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R Z4825 u78 78),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R u91 Z1429 91),Z5750,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2507,(R (R Z6847 u64 64) u94 94),Z2507,Z2507⟩,Z3488⟩,⟨⟨(R u16 Z707 16),(R Z4966 u96 96),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R u1 Z1666 1),(R Z6098 u64 64),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2743 117),(R Z7117 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4041 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z5239 u96 96) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1972 u104 104),(R Z6470 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z3026 121),(R Z7657 u47 47),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z277,(R Z4734 u78 78),Z277,Z277⟩,⟨Z1182,(R Z5597 u96 96),Z1182,Z1182⟩,⟨Z2225,(R Z6678 u47 47),Z2225,Z2225⟩,⟨(R u120 Z3292 120),(R Z7824 u47 47),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4846 u78 78),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R Z1499 u89 89),(R (R Z5822 u109 109) u112 112),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R Z2608 u122 122),Z6901,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3550⟩,⟨⟨Z750,(R Z4989 u96 96),Z750,Z750⟩,⟨(R u106 Z1749 106),Z6162,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7178 u94 94),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4112,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1087,(R Z5295 u112 112),Z1087,Z1087⟩,⟨(R Z2026 u104 104),(R Z6530 u64 64),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R Z3078 u64 64),(R Z7702 u47 47),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z330,(R Z4756 u78 78),Z330,Z330⟩,⟨(R u57 Z1253 57),(R (R Z5636 u96 96) u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2248,(R Z6712 u64 64),Z2248,Z2248⟩,Z3357⟩,⟨⟨(R u68 Z586 68),(R Z4874 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1557,Z5978,Z1557,Z1557⟩,⟨Z2668,(R Z6972 u94 94),Z2668,Z2668⟩,Z3619⟩,⟨⟨(R u16 Z780 16),(R Z5040 u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1814,(R Z6232 u64 64),Z1814,Z1814⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7284 u47 47),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4448 u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1125,(R Z5516 u96 96),Z1125,Z1125⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6568 u64 64) u94 94),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7755 u46 46) u94 94) u104 104),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4777 u78 78) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1386 91),(R Z5688 u112 112),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2320 u46 46),(R Z6773 u104 104),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3418⟩,⟨⟨(R Z646 u78 78),(R Z4893 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u91 Z1598 91),Z6034,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u53 Z2721 53),(R Z7021 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3691⟩,⟨⟨(R u90 Z908 90),Z5114,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u68 Z1853 68),Z6286,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2907 120),(R Z7369 u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩,(R Z3894 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4016 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),Z5181,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1924,Z6422,Z1924,Z1924⟩,⟨(R u121 Z2940 121),(R Z7592 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z225,(R Z4656 u112 112),Z225,Z225⟩,⟨Z1165,(R Z5566 u112 112),Z1165,Z1165⟩,⟨(R Z2210 u47 47),(R Z6638 u46 46),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7786 u64 64) u104 104),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u106 Z470 106),(R (R (R Z4830 u78 78) u96 96) u109 109),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1450,(R Z5799 u112 112),Z1450,Z1450⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6855 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3495⟩,⟨⟨(R u16 Z713 16),(R Z4972 u112 112),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R u65 Z1698 65),Z6114,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2748 117),(R (R Z7133 u46 46) u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4047 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5245 u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1977,Z6486,Z1977,Z1977⟩,⟨(R u121 Z3036 121),(R (R Z7674 u46 46) u104 104),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z301,(R Z4740 u78 78),Z301,Z301⟩,⟨Z1196,(R (R Z5618 u96 96) u112 112),Z1196,Z1196⟩,⟨Z2232,(R Z6688 u64 64),Z2232,Z2232⟩,⟨Z3317,(R (R (R Z7839 u46 46) u64 64) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z4851 u78 78) u109 109),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1508,(R Z5844 u112 112),Z1508,Z1508⟩,⟨Z2634,(R Z6907 u94 94),Z2634,Z2634⟩,Z3589⟩,⟨⟨(R Z754 u80 80),Z5001,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1761,Z6178,Z1761,Z1761⟩,⟨(R u117 Z2785 117),Z7233,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4243,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1097,Z5304,Z1097,Z1097⟩,⟨Z2032,(R Z6538 u94 94),Z2032,Z2032⟩,⟨Z3086,(R Z7734 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4761 u78 78) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z5644 u96 96),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R Z2266 u42 42),Z6726,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3375⟩,⟨⟨Z599,(R (R Z4878 u78 78) u109 109),Z599,Z599⟩,⟨Z1567,Z5994,Z1567,Z1567⟩,⟨(R Z2691 u56 56),(R Z6981 u64 64),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3635⟩,⟨⟨(R u65 Z840 65),Z5050,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,Z6250,Z1818,Z1818⟩,⟨(R u117 Z2843 117),(R Z7310 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3875⟩⟩,⟨⟨⟨Z175,(R Z4465 u96 96),Z175,Z175⟩,⟨Z1129,(R Z5525 u112 112),Z1129,Z1129⟩,⟨(R u106 Z2163 106),Z6582,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7759 u46 46) u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4782 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 (R Z1390 u89 89) 91),Z5701,(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2444,(R Z6778 u64 64),Z2444,Z2444⟩,Z3425⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4901 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1608,Z6046,Z1608,Z1608⟩,⟨(R u53 Z2728 53),(R (R Z7033 u46 46) u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3718⟩,⟨⟨(R Z938 u27 27),(R Z5124 u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1864 68),Z6354,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 (R Z2911 u104 104) 120),(R Z7388 u46 46),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩,(R Z3975 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3982 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z966,Z5137,Z966,Z966⟩,⟨(R u53 Z1879 53),Z6374,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2920 57),Z7496,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z192 1),Z4510,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1151,Z5540,Z1151,Z1151⟩,⟨(R u106 Z2171 106),Z6602,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3180 u64 64),(R (R (R Z7765 u46 46) u64 64) u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4817 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1415 u26 26) u27 27),(R (R Z5725 u109 109) u112 112),(R (R Z1415 u26 26) u27 27),(R (R Z1415 u26 26) u27 27)⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z6828 u64 64),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3445⟩,⟨⟨Z658,Z4918,Z658,Z658⟩,⟨Z1617,Z6074,Z1617,Z1617⟩,⟨(R u53 Z2736 53),(R Z7058 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4025 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),Z5224,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1949 u46 46),(R Z6446 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2951 57),(R Z7642 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z254,(R Z4672 u112 112),Z254,Z254⟩,⟨Z1174,Z5575,Z1174,Z1174⟩,⟨Z2217,(R (R Z6658 u46 46) u104 104),Z2217,Z2217⟩,⟨Z3247,(R (R Z7791 u46 46) u47 47),Z3247,Z3247⟩⟩,⟨⟨Z515,(R (R Z4836 u78 78) u96 96),Z515,Z515⟩,⟨Z1471,Z5809,Z1471,Z1471⟩,⟨Z2580,Z6876,Z2580,Z2580⟩,Z3527⟩,⟨⟨Z743,(R Z4980 u96 96),Z743,Z743⟩,⟨Z1718,Z6138,Z1718,Z1718⟩,⟨(R u53 Z2758 53),(R Z7144 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4072 u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),Z5266,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2003 u47 47),Z6502,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7684 u46 46) u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z317,(R Z4746 u78 78),Z317,Z317⟩,⟨(R Z1208 u56 56),(R (R (R Z5625 u96 96) u109 109) u112 112),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2237,(R (R Z6700 u46 46) u64 64),Z2237,Z2237⟩,⟨Z3337,(R (R (R Z7850 u46 46) u47 47) u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z561 4),(R Z4857 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1516,(R Z5852 u112 112),Z1516,Z1516⟩,⟨Z2648,Z6921,Z2648,Z2648⟩,Z3596⟩,⟨⟨(R u16 Z768 16),(R Z5030 u109 109),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1788,Z6206,Z1788,Z1788⟩,⟨Z2806,(R Z7248 u94 94),Z2806,Z2806⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4422 u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1103,Z5312,Z1103,Z1103⟩,⟨(R Z2055 u56 56),(R Z6552 u94 94),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3097,(R (R Z7740 u64 64) u94 94),Z3097,Z3097⟩⟩,⟨⟨(R u4 Z346 4),(R Z4767 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1373 91),(R Z5656 u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2278,Z6739,Z2278,Z2278⟩,Z3386⟩,⟨⟨Z615,(R (R Z4884 u78 78) u112 112),Z615,Z615⟩,⟨(R u91 Z1591 91),(R Z6014 u46 46),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u120 Z2698 120),(R Z6996 u94 94),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3647⟩,⟨⟨(R Z885 u26 26),(R Z5102 u96 96),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u4 Z1831 4),Z6262,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2848 117),(R (R Z7356 u94 94) u104 104),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3999 u78 78) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z978 4),(R (R Z5165 u109 109) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1891 53),(R Z6390 u47 47),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2927 57),(R Z7533 u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z207 65),Z4600,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1157,Z5554,Z1157,Z1157⟩,⟨(R u106 Z2180 106),(R Z6618 u47 47),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z3205 u122 122),(R Z7770 u104 104),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R Z436 u89 89),(R Z4821 u78 78),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u91 (R u90 Z1422 90) 91),(R Z5736 u112 112),(R u91 (R u90 Z1422 90) 91),(R u91 (R u90 Z1422 90) 91)⟩,⟨(R Z2453 u109 109),(R (R Z6844 u46 46) u94 94),(R Z2453 u109 109),(R Z2453 u109 109)⟩,Z3471⟩,⟨⟨Z669,(R Z4924 u96 96),Z669,Z669⟩,⟨(R Z1628 u64 64),(R Z6090 u47 47),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u117 Z2740 117),(R Z7067 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4032 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),Z5232,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1969,Z6458,Z1969,Z1969⟩,⟨(R u57 Z3010 57),(R (R Z7649 u47 47) u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z270,Z4727,Z270,Z270⟩,⟨Z1179,(R Z5589 u96 96),Z1179,Z1179⟩,⟨Z2222,(R (R Z6670 u64 64) u104 104),Z2222,Z2222⟩,⟨Z3260,Z7810,Z3260,Z3260⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4842 u78 78) u112 112),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R (R Z1495 u89 89) u94 94),(R (R Z5818 u109 109) u112 112),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨Z2599,(R Z6897 u46 46),Z2599,Z2599⟩,Z3545⟩,⟨⟨Z747,(R Z4985 u96 96),Z747,Z747⟩,⟨(R u106 Z1743 106),(R Z6154 u46 46),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2762 53),(R (R Z7171 u47 47) u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4092 u109 109),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z5285 u109 109) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2023,(R Z6522 u47 47),Z2023,Z2023⟩,⟨(R Z3074 u64 64),(R (R Z7693 u46 46) u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z327,(R Z4751 u78 78),Z327,Z327⟩,⟨(R u120 Z1221 120),(R (R Z5632 u96 96) u112 112),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2241,(R (R Z6706 u47 47) u64 64),Z2241,Z2241⟩,Z3352⟩,⟨⟨(R u68 Z574 68),(R Z4870 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1553,Z5962,Z1553,Z1553⟩,⟨Z2661,(R Z6931 u64 64),Z2661,Z2661⟩,Z3613⟩,⟨⟨(R u16 Z777 16),(R Z5036 u112 112),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1803,(R Z6222 u47 47),Z1803,Z1803⟩,⟨(R u53 Z2820 53),(R (R Z7256 u64 64) u94 94),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4443 u96 96) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1118,(R (R Z5513 u96 96) u109 109),Z1118,Z1118⟩,⟨(R u57 Z2100 57),(R (R Z6560 u47 47) u94 94),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3101 u122 122),(R (R Z7751 u47 47) u94 94),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4773 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1377 91),(R (R Z5680 u109 109) u112 112),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6747 u64 64),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3413⟩,⟨⟨Z621,(R Z4889 u78 78),Z621,Z621⟩,⟨Z1595,(R Z6026 u64 64),Z1595,Z1595⟩,⟨(R u120 Z2709 120),Z7004,(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3684⟩,⟨⟨(R u90 Z899 90),Z5109,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u4 Z1837 4),(R Z6278 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2900 120),(R Z7360 u94 94),(R u120 Z2900 120),(R u120 Z2900 120)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4004 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),(R Z5175 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1909 117),(R Z6410 u94 94),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2936 121),(R Z7587 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4623 u109 109) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1162,(R Z5560 u109 109),Z1162,Z1162⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6628 u64 64),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7783 u46 46) u104 104),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z465 u26 26) u42 42),(R (R Z4826 u78 78) u96 96),(R (R Z465 u26 26) u42 42),(R (R Z465 u26 26) u42 42)⟩,⟨(R u91 Z1430 91),(R (R Z5789 u109 109) u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6850 u104 104),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3489⟩,⟨⟨(R u16 Z708 16),Z4968,(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R u1 Z1668 1),(R Z6100 u64 64),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u117 Z2744 117),(R Z7127 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4043 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1030 53),(R (R Z5240 u96 96) u112 112),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1973 u104 104),Z6474,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z3027 121),(R Z7659 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4737 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1184,(R (R Z5601 u96 96) u112 112),Z1184,Z1184⟩,⟨Z2226,(R Z6680 u47 47),Z2226,Z2226⟩,⟨(R u120 Z3295 120),(R (R Z7831 u47 47) u64 64),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z541,(R Z4847 u78 78),Z541,Z541⟩,⟨Z1502,(R Z5840 u112 112),Z1502,Z1502⟩,⟨(R Z2611 u122 122),Z6904,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3583⟩,⟨⟨Z751,(R Z4990 u96 96),Z751,Z751⟩,⟨Z1750,(R Z6168 u64 64),Z1750,Z1750⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7179,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4118,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1088,(R Z5296 u112 112),Z1088,Z1088⟩,⟨(R Z2027 u104 104),(R Z6532 u64 64),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3083,(R Z7704 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z332,(R Z4757 u78 78),Z332,Z332⟩,⟨(R u57 Z1254 57),(R (R Z5637 u96 96) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2259,Z6713,Z2259,Z2259⟩,Z3359⟩,⟨⟨(R u68 Z587 68),(R Z4875 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1561,Z5982,Z1561,Z1561⟩,⟨Z2670,(R Z6976 u104 104),Z2670,Z2670⟩,Z3620⟩,⟨⟨(R u16 Z783 16),(R Z5041 u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1815,Z6238,Z1815,Z1815⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R Z7287 u46 46) u47 47),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4457 u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1126 u94 94),(R Z5518 u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6570,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R (R Z7756 u47 47) u94 94) u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z384 u80 80) u104 104),(R Z4778 u78 78),(R (R Z384 u80 80) u104 104),(R (R Z384 u80 80) u104 104)⟩,⟨(R u91 Z1387 91),(R Z5690 u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2321 u47 47),Z6774,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3420⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4895 u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1599,Z6036,Z1599,Z1599⟩,⟨(R u53 Z2722 53),(R Z7028 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3692⟩,⟨⟨Z913,(R (R Z5119 u96 96) u109 109),Z913,Z913⟩,⟨(R u68 Z1854 68),(R Z6290 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 (R Z2908 u104 104) 120),(R (R Z7384 u46 46) u104 104),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4017 u78 78) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),Z5186,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1928,(R Z6426 u104 104),Z1928,Z1928⟩,⟨(R u121 Z2942 121),(R (R Z7593 u46 46) u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z228,(R Z4662 u112 112),Z228,Z228⟩,⟨Z1167,(R Z5567 u112 112),Z1167,Z1167⟩,⟨(R Z2212 u47 47),(R Z6642 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3237 u47 47),(R Z7787 u46 46),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R (R (R Z4831 u78 78) u96 96) u112 112),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨Z1453,(R Z5800 u112 112),Z1453,Z1453⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6870 u46 46) u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3498⟩,⟨⟨Z716,Z4976,Z716,Z716⟩,⟨(R u65 Z1700 65),Z6118,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2749 117),(R (R Z7134 u47 47) u94 94),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3762⟩⟩,⟨⟨⟨Z88,(R Z4048 u78 78),Z88,Z88⟩,⟨(R u117 Z1053 117),(R Z5246 u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1984,(R Z6490 u64 64),Z1984,Z1984⟩,⟨(R u121 Z3037 121),(R (R Z7677 u64 64) u104 104),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z302,(R Z4742 u78 78),Z302,Z302⟩,⟨Z1203,(R Z5620 u96 96),Z1203,Z1203⟩,⟨Z2233,(R (R Z6690 u46 46) u47 47),Z2233,Z2233⟩,⟨Z3319,(R (R (R Z7841 u47 47) u64 64) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4852 u78 78) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1509,(R Z5845 u112 112),Z1509,Z1509⟩,⟨Z2635,Z6908,Z2635,Z2635⟩,Z3591⟩,⟨⟨(R Z755 u80 80),(R Z5005 u112 112),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1765,Z6182,Z1765,Z1765⟩,⟨(R u117 Z2786 117),(R Z7234 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4374,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1098,Z5305,Z1098,Z1098⟩,⟨Z2041,(R Z6542 u94 94),Z2041,Z2041⟩,⟨Z3087,(R (R Z7735 u94 94) u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R Z4762 u78 78),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z5645 u96 96),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R Z2268 u42 42),(R Z6727 u46 46),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3376⟩,⟨⟨Z602,(R (R Z4880 u78 78) u109 109),Z602,Z602⟩,⟨Z1568,Z5998,Z1568,Z1568⟩,⟨(R Z2692 u56 56),(R Z6989 u47 47),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3637⟩,⟨⟨(R u65 Z843 65),Z5056,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1822 4),(R Z6254 u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2844 117),(R Z7342 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4468 u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1134,Z5529,Z1134,Z1134⟩,⟨(R u106 Z2164 106),(R Z6586 u46 46),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7760 u47 47) u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4783 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 (R Z1391 u89 89) 91),Z5706,(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z2445,(R Z6808 u94 94),Z2445,Z2445⟩,Z3427⟩,⟨⟨(R Z651 u109 109),(R Z4902 u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u16 Z1609 16),Z6050,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u53 Z2729 53),(R Z7034 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3719⟩,⟨⟨(R Z941 u27 27),(R Z5125 u96 96),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1865 u104 104),Z6358,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u57 Z2914 57),(R Z7391 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z3976 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3983 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z970,(R Z5141 u112 112),Z970,Z970⟩,⟨(R u53 Z1883 53),(R Z6378 u104 104),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u57 Z2921 57),(R Z7511 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z193 1),Z4520,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1153,(R Z5551 u109 109),Z1153,Z1153⟩,⟨(R u106 Z2173 106),(R Z6606 u104 104),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7766 u47 47) u94 94),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4818 u78 78) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1418 u26 26) u27 27),(R Z5732 u112 112),(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z6839 u94 94),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,Z3446⟩,⟨⟨(R u16 Z663 16),Z4919,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u16 Z1618 16),(R Z6078 u104 104),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u117 Z2737 117),(R Z7062 u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4027 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),Z5226,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1957,Z6450,Z1957,Z1957⟩,⟨(R u57 Z3000 57),(R Z7643 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z257,Z4676,Z257,Z257⟩,⟨Z1176,Z5584,Z1176,Z1176⟩,⟨Z2219,(R (R Z6662 u47 47) u104 104),Z2219,Z2219⟩,⟨Z3256,(R (R Z7795 u47 47) u64 64),Z3256,Z3256⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4837 u78 78) u96 96),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1472,Z5814,Z1472,Z1472⟩,⟨Z2581,(R (R Z6878 u46 46) u47 47),Z2581,Z2581⟩,Z3531⟩,⟨⟨Z744,(R Z4982 u96 96),Z744,Z744⟩,⟨(R Z1734 u42 42),Z6142,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2759 53),(R Z7164 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4076,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5278 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2014,(R Z6510 u104 104),Z2014,Z2014⟩,⟨Z3052,(R (R Z7686 u47 47) u64 64),Z3052,Z3052⟩⟩,⟨⟨Z321,(R Z4748 u78 78),Z321,Z321⟩,⟨(R u120 Z1212 120),(R (R Z5629 u96 96) u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2238,(R Z6702 u47 47),Z2238,Z2238⟩,Z3339⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z4858 u78 78),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1520,Z5866,Z1520,Z1520⟩,⟨Z2649,(R Z6922 u94 94),Z2649,Z2649⟩,Z3599⟩,⟨⟨(R u16 Z771 16),(R Z5031 u109 109),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1789,(R Z6210 u104 104),Z1789,Z1789⟩,⟨(R u53 Z2817 53),(R Z7252 u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4424 u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1105,(R Z5509 u96 96),Z1105,Z1105⟩,⟨(R Z2056 u56 56),(R (R Z6554 u46 46) u94 94),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3098,(R (R Z7745 u47 47) u94 94),Z3098,Z3098⟩⟩,⟨⟨(R u4 Z347 4),(R Z4770 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1374 91),Z5660,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u106 Z2282 106),(R Z6744 u46 46),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3388⟩,⟨⟨Z618,(R (R Z4886 u78 78) u112 112),Z618,Z618⟩,⟨(R u91 Z1592 91),(R Z6017 u47 47),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u120 Z2703 120),(R (R Z6997 u46 46) u94 94),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3651⟩,⟨⟨Z887,Z5106,Z887,Z887⟩,⟨(R u4 Z1833 4),Z6266,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2890 120),(R Z7357 u94 94),(R u120 Z2890 120),(R u120 Z2890 120)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4000 u78 78) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z980 4),(R Z5169 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1900 117),Z6394,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2928 57),Z7534,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z208 65),Z4604,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1158,Z5556,Z1158,Z1158⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z6620 u47 47),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R (R Z3206 u94 94) u122 122),Z7771,(R (R Z3206 u94 94) u122 122),(R (R Z3206 u94 94) u122 122)⟩⟩,⟨⟨Z440,(R Z4823 u78 78),Z440,Z440⟩,⟨(R u91 (R u90 Z1423 90) 91),(R Z5737 u112 112),(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,⟨(R u16 Z2472 16),(R (R Z6845 u47 47) u94 94),(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3472⟩,⟨⟨Z705,(R Z4930 u112 112),Z705,Z705⟩,⟨Z1659,(R Z6092 u47 47),Z1659,Z1659⟩,⟨(R u117 Z2741 117),(R Z7097 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4039 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),Z5234,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1970,Z6462,Z1970,Z1970⟩,⟨(R u57 Z3011 57),(R (R Z7651 u64 64) u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z275 u78 78),Z4732,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1180,(R (R Z5591 u96 96) u112 112),Z1180,Z1180⟩,⟨Z2223,(R (R Z6672 u64 64) u104 104),Z2223,Z2223⟩,⟨Z3263,(R (R Z7812 u46 46) u47 47),Z3263,Z3263⟩⟩,⟨⟨(R u91 Z531 91),(R Z4843 u78 78),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R Z1496 u89 89) u94 94),(R (R Z5820 u109 109) u112 112),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2602,(R Z6898 u47 47),Z2602,Z2602⟩,Z3547⟩,⟨⟨Z748,(R Z4986 u96 96),Z748,Z748⟩,⟨Z1744,(R Z6158 u47 47),Z1744,Z1744⟩,⟨(R u53 Z2763 53),Z7176,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3795⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4096 u112 112),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1070,(R Z5292 u112 112),Z1070,Z1070⟩,⟨(R Z2024 u104 104),(R Z6524 u47 47),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3075 u64 64),(R (R Z7694 u47 47) u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z328,(R Z4754 u78 78),Z328,Z328⟩,⟨(R u120 Z1224 120),(R (R Z5633 u96 96) u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2242,(R (R Z6708 u47 47) u64 64),Z2242,Z2242⟩,Z3353⟩,⟨⟨(R u68 Z580 68),(R Z4871 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1555,Z5966,Z1555,Z1555⟩,⟨Z2665,(R Z6961 u94 94),Z2665,Z2665⟩,Z3614⟩,⟨⟨(R u16 Z778 16),(R Z5037 u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1808,(R Z6224 u47 47),Z1808,Z1808⟩,⟨(R u53 Z2821 53),(R Z7262 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4444 u96 96) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1123 u94 94),(R (R Z5514 u96 96) u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2102 57),(R Z6562 u94 94),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3102 u122 122),(R (R Z7753 u64 64) u94 94),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4775 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1384 91),(R Z5684 u109 109),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6759,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3415⟩,⟨⟨Z637,(R Z4891 u78 78),Z637,Z637⟩,⟨(R u91 Z1596 91),(R Z6028 u64 64),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u120 Z2710 120),(R Z7006 u47 47),(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3689⟩,⟨⟨(R u90 Z901 90),Z5112,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u4 Z1838 4),(R Z6280 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2903 120),(R (R Z7361 u64 64) u94 94),(R u120 Z2903 120),(R u120 Z2903 120)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4005 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R Z5176 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1913 117),Z6414,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2937 121),(R Z7588 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4624 u109 109) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1163,(R Z5564 u109 109),Z1163,Z1163⟩,⟨Z2189,(R Z6630 u104 104),Z2189,Z2189⟩,⟨(R Z3233 u64 64),(R (R Z7784 u47 47) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z466 u26 26) u42 42),(R (R Z4827 u78 78) u96 96),(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨(R u90 Z1436 90),(R Z5793 u109 109),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6851,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3491⟩,⟨⟨(R u16 Z710 16),Z4970,(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R u65 Z1689 65),Z6102,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2745 117),(R Z7128 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4044 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5242 u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1974 u104 104),(R Z6478 u46 46),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z3028 121),(R Z7666 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4738 u78 78) u96 96),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1187,(R Z5606 u96 96),Z1187,Z1187⟩,⟨Z2228,Z6682,Z2228,Z2228⟩,⟨(R u120 Z3301 120),(R Z7835 u104 104),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z546,(R Z4848 u78 78),Z546,Z546⟩,⟨Z1503,(R Z5841 u112 112),Z1503,Z1503⟩,⟨Z2613,Z6905,Z2613,Z2613⟩,Z3585⟩,⟨⟨(R Z752 u80 80),(R Z4994 u109 109),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u106 Z1752 106),Z6170,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7185 u47 47),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4120,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1090,(R Z5297 u112 112),Z1090,Z1090⟩,⟨(R Z2028 u104 104),(R Z6534 u94 94),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3084,(R (R Z7727 u46 46) u47 47),Z3084,Z3084⟩⟩,⟨⟨Z333,(R Z4759 u78 78),Z333,Z333⟩,⟨(R u90 Z1328 90),(R Z5641 u96 96),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2261,(R Z6721 u94 94),Z2261,Z2261⟩,Z3372⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1562,Z5986,Z1562,Z1562⟩,⟨Z2675,Z6977,Z2675,Z2675⟩,Z3632⟩,⟨⟨(R u16 Z784 16),Z5046,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1816,Z6242,Z1816,Z1816⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7290 u47 47),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4459 u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1127 u94 94),(R Z5519 u96 96),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2123 121),Z6574,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7757 u94 94) u104 104),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z387,(R Z4779 u78 78),Z387,Z387⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z5692 u112 112),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R u106 Z2391 106),(R Z6775 u46 46),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3422⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4896 u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R Z1603 u96 96),Z6038,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2724 53),(R Z7030 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3696⟩,⟨⟨Z917,(R (R Z5120 u96 96) u112 112),Z917,Z917⟩,⟨(R u68 Z1859 68),(R Z6292 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 (R Z2909 u104 104) 120),(R (R Z7385 u47 47) u104 104),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4020 u78 78) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),Z5191,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1937,Z6430,Z1937,Z1937⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u122 122),(R (R Z7596 u64 64) u94 94),(R (R u121 (R Z2945 u89 89) 121) u122 122),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩⟩,⟨⟨Z248,(R Z4664 u112 112),Z248,Z248⟩,⟨Z1169,(R Z5569 u112 112),Z1169,Z1169⟩,⟨Z2213,(R Z6644 u47 47),Z2213,Z2213⟩,⟨Z3243,(R Z7788 u47 47),Z3243,Z3243⟩⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R (R Z4832 u78 78) u96 96),(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨Z1464,(R Z5801 u112 112),Z1464,Z1464⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6871 u47 47) u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3500⟩,⟨⟨Z719,Z4977,Z719,Z719⟩,⟨(R u65 Z1703 65),(R Z6130 u94 94),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2750 117),(R Z7135 u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4052,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5251 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1990,(R Z6492 u64 64),Z1990,Z1990⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7678 u46 46),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z303,(R (R Z4743 u78 78) u109 109),Z303,Z303⟩,⟨(R Z1204 u56 56),(R Z5622 u96 96),(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨Z2234,(R (R Z6692 u46 46) u47 47),Z2234,Z2234⟩,⟨Z3321,(R (R Z7843 u46 46) u47 47),Z3321,Z3321⟩⟩,⟨⟨(R u4 Z555 4),(R Z4853 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1510,(R Z5846 u112 112),Z1510,Z1510⟩,⟨Z2639,(R Z6914 u47 47),Z2639,Z2639⟩,Z3593⟩,⟨⟨(R Z756 u80 80),(R Z5022 u112 112),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1776,(R Z6194 u94 94),Z1776,Z1776⟩,⟨(R u117 Z2787 117),(R Z7235 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4396 u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1100,Z5306,Z1100,Z1100⟩,⟨Z2045,(R (R Z6546 u94 94) u104 104),Z2045,Z2045⟩,⟨Z3088,(R Z7736 u94 94),Z3088,Z3088⟩⟩,⟨⟨(R u4 Z340 4),(R Z4763 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z5646 u96 96),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R u106 Z2270 106),Z6732,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3382⟩,⟨⟨Z603,(R (R Z4881 u78 78) u109 109),Z603,Z603⟩,⟨Z1569,Z6002,Z1569,Z1569⟩,⟨(R u120 Z2693 120),(R Z6991 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3641⟩,⟨⟨(R u65 Z849 65),Z5059,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1825 4),(R Z6256 u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2845 117),(R Z7353 u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4488 u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1135,Z5530,Z1135,Z1135⟩,⟨(R u106 Z2166 106),(R Z6592 u47 47),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3158,(R Z7761 u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4813 u78 78) u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 (R Z1393 u89 89) 91),Z5707,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2446,(R Z6812 u104 104),Z2446,Z2446⟩,Z3428⟩,⟨⟨(R u16 Z653 16),(R Z4903 u78 78),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1611,Z6054,Z1611,Z1611⟩,⟨(R u53 Z2731 53),(R (R Z7035 u47 47) u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3721⟩,⟨⟨(R u91 Z954 91),(R Z5126 u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1871,(R Z6362 u94 94),Z1871,Z1871⟩,⟨(R u57 Z2916 57),(R (R Z7392 u46 46) u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z3977 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3984 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z973 4),(R Z5158 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1885 53),Z6382,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2922 57),(R (R Z7528 u47 47) u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4528 u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1155,(R Z5552 u112 112),Z1155,Z1155⟩,⟨(R u106 Z2175 106),Z6610,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R (R Z7767 u47 47) u64 64) u94 94),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4819 u78 78) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1419 u27 27),(R Z5733 u112 112),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨(R (R Z2451 u109 109) u112 112),(R (R Z6842 u94 94) u104 104),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3469⟩,⟨⟨(R u16 Z664 16),Z4920,(R u16 Z664 16),(R u16 Z664 16)⟩,⟨(R u16 Z1620 16),Z6082,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u117 Z2738 117),(R Z7064 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4028 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),(R Z5228 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1959,(R Z6454 u94 94),Z1959,Z1959⟩,⟨(R u57 Z3001 57),(R Z7647 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z258,Z4686,Z258,Z258⟩,⟨Z1177,Z5585,Z1177,Z1177⟩,⟨Z2220,(R (R Z6664 u47 47) u104 104),Z2220,Z2220⟩,⟨Z3258,(R Z7803 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R Z518 u27 27),(R Z4840 u78 78),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1473,Z5815,Z1473,Z1473⟩,⟨Z2582,(R (R Z6880 u46 46) u64 64),Z2582,Z2582⟩,Z3534⟩,⟨⟨Z745,(R (R Z4983 u96 96) u109 109),Z745,Z745⟩,⟨(R Z1736 u42 42),(R Z6146 u104 104),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2760 53),(R (R Z7167 u46 46) u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4080,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),Z5282,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2018,Z6514,Z2018,Z2018⟩,⟨Z3072,(R Z7687 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z322,(R Z4749 u78 78),Z322,Z322⟩,⟨(R u120 Z1215 120),(R (R Z5630 u96 96) u109 109),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2239,(R Z6704 u47 47),Z2239,Z2239⟩,Z3341⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R Z4868 u78 78) u109 109),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R Z1525 u26 26),Z5954,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2658,Z6923,Z2658,Z2658⟩,Z3601⟩,⟨⟨(R u16 Z773 16),(R Z5034 u109 109),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1790,Z6214,Z1790,Z1790⟩,⟨(R u53 Z2818 53),(R (R Z7253 u46 46) u94 94),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4428 u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1114,(R Z5510 u96 96),Z1114,Z1114⟩,⟨Z2083,(R (R Z6556 u46 46) u94 94),Z2083,Z2083⟩,⟨(R Z3099 u122 122),(R Z7746 u94 94),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R Z4771 u78 78) u96 96),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u91 Z1375 91),(R Z5673 u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2284 106),(R Z6745 u47 47),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3390⟩,⟨⟨Z619,(R (R Z4887 u78 78) u112 112),Z619,Z619⟩,⟨Z1593,(R Z6018 u47 47),Z1593,Z1593⟩,⟨(R u120 Z2704 120),(R (R Z6998 u47 47) u94 94),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3671⟩,⟨⟨(R Z890 u26 26),(R Z5107 u109 109),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u4 Z1834 4),(R Z6270 u104 104),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2894 120),(R (R Z7358 u46 46) u94 94),(R u120 Z2894 120),(R u120 Z2894 120)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4001 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z982 4),(R Z5172 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1903 117),(R Z6398 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2929 57),(R Z7568 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4612,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1160,Z5557,Z1160,Z1160⟩,⟨(R (R u106 Z2185 106) u122 122),Z6622,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R (R Z3209 u94 94) u122 122),(R Z7775 u64 64),(R (R Z3209 u94 94) u122 122),(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4824 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u91 (R u90 Z1424 90) 91),Z5745,(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6846 u94 94),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3475⟩,⟨⟨(R u16 Z706 16),Z4936,(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R u1 Z1663 1),Z6094,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2742 117),(R Z7114 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4040 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,(R Z5238 u96 96),Z1023,Z1023⟩,⟨(R Z1971 u104 104),Z6466,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z3013 57),Z7655,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4733 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1181,(R Z5595 u96 96),Z1181,Z1181⟩,⟨Z2224,(R Z6674 u46 46),Z2224,Z2224⟩,⟨Z3291,(R (R Z7814 u46 46) u64 64),Z3291,Z3291⟩⟩,⟨⟨(R u91 Z535 91),(R Z4844 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R Z1498 u89 89) u94 94),(R (R Z5821 u109 109) u112 112),(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨(R Z2607 u122 122),(R Z6900 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3548⟩,⟨⟨Z749,(R Z4988 u96 96),Z749,Z749⟩,⟨(R u106 Z1746 106),(R Z6160 u47 47),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7177,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4104,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1076,(R Z5293 u112 112),Z1076,Z1076⟩,⟨(R Z2025 u104 104),Z6526,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z3077 u64 64),(R (R Z7696 u64 64) u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z329,(R (R Z4755 u78 78) u96 96),Z329,Z329⟩,⟨(R Z1229 u96 96),(R (R Z5635 u96 96) u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2247,(R Z6710 u64 64),Z2247,Z2247⟩,Z3355⟩,⟨⟨(R u68 Z581 68),(R Z4873 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1556,Z5974,Z1556,Z1556⟩,⟨Z2666,(R Z6970 u64 64),Z2666,Z2666⟩,Z3615⟩,⟨⟨(R u16 Z779 16),(R Z5039 u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1813,Z6226,Z1813,Z1813⟩,⟨(R u53 Z2822 53),(R Z7264 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3862⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4446 u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1124 u94 94),(R Z5515 u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6566 u64 64) u94 94),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7754 u94 94) u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4776 u78 78) u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1385 91),(R Z5687 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6769 u94 94),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3417⟩,⟨⟨Z639,(R Z4892 u78 78),Z639,Z639⟩,⟨(R u91 Z1597 91),Z6030,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2716,(R Z7008 u64 64),Z2716,Z2716⟩,Z3690⟩,⟨⟨(R u90 Z905 90),Z5113,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u68 Z1848 68),(R Z6284 u47 47),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R Z2906 u104 104) 120),(R Z7367 u47 47),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4008 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R Z5177 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1919 u109 109),Z6418,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2939 121),(R (R Z7591 u94 94) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4649 u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1164,(R Z5565 u109 109),Z1164,Z1164⟩,⟨Z2198,Z6634,Z2198,Z2198⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7785 u104 104),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u90 Z469 90),(R (R Z4829 u78 78) u96 96),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1447,(R Z5797 u112 112),Z1447,Z1447⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6852 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3493⟩,⟨⟨(R u16 Z711 16),(R Z4971 u109 109),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R u65 Z1692 65),Z6106,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2747 117),(R (R Z7131 u94 94) u104 104),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4046 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1033 53),(R Z5244 u96 96),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z1976 u104 104),(R Z6482 u47 47),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7672 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z281,(R Z4739 u78 78),Z281,Z281⟩,⟨Z1190,(R Z5607 u96 96),Z1190,Z1190⟩,⟨Z2230,(R Z6686 u64 64),Z2230,Z2230⟩,⟨(R (R Z3313 u96 96) u112 112),(R (R (R Z7837 u46 46) u47 47) u104 104),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4850 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1504,(R Z5842 u112 112),Z1504,Z1504⟩,⟨Z2623,Z6906,Z2623,Z2623⟩,Z3586⟩,⟨⟨(R Z753 u80 80),(R Z4995 u112 112),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u106 Z1755 106),Z6172,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2784 117),(R Z7187 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4228 u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1093,Z5302,Z1093,Z1093⟩,⟨Z2029,(R Z6536 u94 94),Z2029,Z2029⟩,⟨Z3085,(R (R Z7731 u47 47) u64 64),Z3085,Z3085⟩⟩,⟨⟨Z334,(R (R Z4760 u78 78) u109 109),Z334,Z334⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u94 94),(R Z5642 u96 96),(R (R u90 (R Z1335 u89 89) 90) u94 94),(R (R u90 (R Z1335 u89 89) 90) u94 94)⟩,⟨(R Z2264 u42 42),(R Z6725 u104 104),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3373⟩,⟨⟨(R Z595 u80 80),(R (R Z4877 u78 78) u109 109),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1563,(R Z5990 u94 94),Z1563,Z1563⟩,⟨Z2681,(R Z6979 u47 47),Z2681,Z2681⟩,Z3633⟩,⟨⟨(R u1 Z814 1),Z5049,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1817,Z6246,Z1817,Z1817⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z7291 u47 47) u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4464 u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1128 u94 94),(R Z5520 u96 96),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2125 121),(R Z6578 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7758 u64 64) u94 94) u104 104),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4781 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 (R Z1389 u89 89) 91),Z5699,(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z6776 u47 47),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3424⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4897 u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1607,Z6040,Z1607,Z1607⟩,⟨(R u53 Z2725 53),(R (R Z7031 u46 46) u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3716⟩,⟨⟨Z924,(R Z5121 u96 96),Z924,Z924⟩,⟨(R u68 Z1860 68),Z6350,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 (R Z2910 u104 104) 120),(R (R Z7387 u64 64) u104 104),(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩,(R Z3973 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4023 u78 78) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),Z5192,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1945 u46 46),(R Z6434 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2947 57),(R Z7604 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z249,(R Z4668 u112 112),Z249,Z249⟩,⟨Z1172,(R Z5570 u112 112),Z1172,Z1172⟩,⟨(R Z2215 u47 47),Z6646,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3244,Z7789,Z3244,Z3244⟩⟩,⟨⟨Z493,(R (R Z4833 u78 78) u96 96),Z493,Z493⟩,⟨Z1469,Z5804,Z1469,Z1469⟩,⟨Z2560,(R Z6874 u46 46),Z2560,Z2560⟩,Z3501⟩,⟨⟨Z722,Z4978,Z722,Z722⟩,⟨Z1706,(R Z6132 u94 94),Z1706,Z1706⟩,⟨(R u117 Z2751 117),(R (R Z7136 u64 64) u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4056,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),Z5255,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1998 u47 47),(R Z6494 u94 94),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z3039 121),(R Z7681 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z306,(R (R Z4744 u78 78) u112 112),Z306,Z306⟩,⟨(R Z1206 u56 56),(R Z5623 u96 96),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2235,(R Z6694 u46 46),Z2235,Z2235⟩,⟨Z3323,(R (R Z7845 u46 46) u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4854 u78 78),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1514,(R Z5850 u112 112),Z1514,Z1514⟩,⟨Z2646,(R Z6916 u64 64),Z2646,Z2646⟩,Z3594⟩,⟨⟨(R u16 Z761 16),Z5026,(R u16 Z761 16),(R u16 Z761 16)⟩,⟨Z1782,(R Z6196 u94 94),Z1782,Z1782⟩,⟨(R u117 Z2788 117),(R Z7237 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4398,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1101,Z5310,Z1101,Z1101⟩,⟨Z2052,(R (R Z6548 u94 94) u104 104),Z2052,Z2052⟩,⟨Z3095,(R (R Z7737 u46 46) u94 94),Z3095,Z3095⟩⟩,⟨⟨(R u4 Z341 4),(R Z4765 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z5651 u96 96),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u106 Z2271 106),Z6735,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3384⟩,⟨⟨Z607,(R (R Z4882 u78 78) u109 109),Z607,Z607⟩,⟨Z1573,(R Z6006 u104 104),Z1573,Z1573⟩,⟨Z2694,(R Z6992 u94 94),Z2694,Z2694⟩,Z3642⟩,⟨⟨(R Z859 u89 89),(R Z5066 u112 112),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u4 Z1827 4),Z6258,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2846 117),(R Z7354 u94 94),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4494,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1137,Z5533,Z1137,Z1137⟩,⟨(R u106 Z2167 106),Z6594,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3176,(R (R Z7762 u64 64) u94 94),Z3176,Z3176⟩⟩,⟨⟨(R u65 Z415 65),(R Z4814 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1394,(R Z5718 u112 112),Z1394,Z1394⟩,⟨Z2447,Z6820,Z2447,Z2447⟩,Z3441⟩,⟨⟨(R u16 Z654 16),(R Z4908 u96 96),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u16 Z1612 16),(R Z6062 u94 94),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u53 Z2732 53),(R Z7036 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3722⟩,⟨⟨(R u91 Z958 91),(R Z5131 u112 112),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u53 Z1874 53),Z6366,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2917 57),(R (R Z7394 u46 46) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z3980 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31965 ok31965)
