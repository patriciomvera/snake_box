import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s37295 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244315) (lf 1153029266679037972) (lf 90117)) (node (lf 1368103) (lf 1080966174076698682) (lf 140753059151976) (lf 1368103)) (node (lf 1026932878649892996) (lf 138550008840236) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 135805324288167) (lf 1144046255204073556) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1253521) (lf 3457359) (lf 990888681219162138) (lf 1253521)) (node (lf 103915460059301) (lf 102265185058844) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114947140) (lf 9371873826633658515502) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389500973) (lf 7969660049559096819724) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879456909) (lf 3416479) (lf 8117459193125526880288) (lf 11879456909)) (node (lf 132503030849705) (lf 1080977167783411740) (lf 132503030849705) (lf 132503030849705)) (node (lf 132505178595473) (lf 117660227125306) (lf 132505178595473) (lf 132505178595473)) (node (lf 974931) (lf 1153029266142167052) (lf 974931) (lf 974931))) (node (node (lf 14564139161) (lf 94566926450732) (lf 140750106263600) (lf 14564139161)) (node (lf 105016045559979) (lf 16912728188) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810525) (lf 1080966172667183162) (lf 1810525) (lf 1810525)) (node (lf 1153060609204256988) (lf 1153042460416114702) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1335429) (lf 3227943) (lf 7674566193072293806102) (lf 1335429)) (node (lf 3288670247) (lf 1144026463994478597) (lf 972885277960503364) (lf 3288670247)) (node (lf 7896134315035445444742) (lf 1144008871808499756) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454227529) (lf 1144039658134372452) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11476770955) (lf 3227993) (lf 990896377800671258) (lf 11476770955)) (node (lf 8707709976289488486540) (lf 1080958476085461020) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 9371972905825460846638) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211023) (lf 972854491231764492) (lf 7584211023) (lf 7584211023))) (node (node (lf 945853788350218387) (lf 98965106622492) (lf 6789194542823244169252) (lf 945853788350218387)) (node (lf 12550824099) (lf 1035953265466703900) (lf 12550824099) (lf 12550824099)) (node (lf 48933972369429) (lf 13825114190) (lf 48933972369429) (lf 48933972369429)) (node (lf 1108019663920054450) (lf 6124985643284297842702) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 51129237020685) (lf 95666438078510) (lf 1153040263674527792) (lf 51129237020685)) (node (lf 4228341807) (lf 1035941174596911182) (lf 4228341807) (lf 4228341807)) (node (lf 17248788697) (lf 112158239785036) (lf 17248788697) (lf 17248788697)) (node (lf 140754603131070) (lf 81370168901652) (lf 140754603131070) (lf 140754603131070)))) (node (node (node (lf 565253) (lf 3424565) (lf 972880883672088598) (lf 565253)) (node (lf 12416589993) (lf 8053751813) (lf 972891875030270032) (lf 12416589993)) (node (lf 13490512069) (lf 9371756733043346669614) (lf 13490512069) (lf 13490512069)) (node (lf 8855486620552901755048) (lf 936838890701586468) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7527046280383705464964) (lf 3424615) (lf 8560036935707285307424) (lf 7527046280383705464964)) (node (lf 105015240155307) (lf 1026919677798285340) (lf 105015240155307) (lf 105015240155307)) (node (lf 100949364644900102929465414) (lf 138550545711156) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718383) (lf 7231862344203410636812) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256777027746147745798) (lf 8926461980) (lf 1153042461892509732) (lf 10256777027746147745798)) (node (lf 101716973625493) (lf 11544018988) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 126458199326806) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 6789122473134578204686) (lf 2023543) (lf 2023543))) (node (node (lf 1297054836503805968) (lf 13690830853) (lf 1153030368606601272) (lf 1297054836503805968)) (node (lf 175926021652528) (lf 1144031963700510806) (lf 175926021652528) (lf 175926021652528)) (node (lf 843875) (lf 1135019264605880396) (lf 843875) (lf 843875)) (node (lf 3178761) (lf 8117306064141126238228) (lf 3178761) (lf 3178761)))) (node (node (node (lf 335877) (lf 3522881) (lf 828750296124751898) (lf 335877)) (node (lf 12550791339) (lf 1144039658604183652) (lf 12550791339) (lf 12550791339)) (node (lf 13758980235) (lf 837765196256067630) (lf 13758980235) (lf 13758980235)) (node (lf 1941675) (lf 6493893502061884063756) (lf 1941675) (lf 1941675))) (node (node (lf 1187857) (lf 3424627) (lf 1153022670414479392) (lf 1187857)) (node (lf 8781505959783715618958) (lf 963872580610506780) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 9371873829932193398836) (lf 1712209) (lf 1712209)) (node (lf 132507057660081) (lf 1153022669072302092) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5972893719) (lf 10604306552) (lf 1153049059096592422) (lf 5972893719)) (node (lf 8120639513) (lf 1144009973467955246) (lf 8120639513) (lf 8120639513)) (node (lf 48934106603545) (lf 139654083887216) (lf 48934106603545) (lf 48934106603545)) (node (lf 13872496543863466033208) (lf 1153022669206519822) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 88253503491431971867082756) (lf 16107217008) (lf 140750643232836) (lf 88253503491431971867082756)) (node (lf 46734412128323) (lf 8412499018511429255212) (lf 46734412128323) (lf 46734412128323)) (node (lf 128108474179749) (lf 9298239990318203011150) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326223) (lf 7969822183543728963604) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 90119) (lf 3178785) (lf 1153040261795479572) (lf 90119)) (node (lf 10847144904496058220550) (lf 1135009369605242938) (lf 8117540274411494113342) (lf 10847144904496058220550)) (node (lf 56630687948871) (lf 837764096744439852) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394310) (lf 9371972927815693402198) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1646745) (lf 3244369) (lf 936849882931986458) (lf 1646745)) (node (lf 97318390243469) (lf 117658348077084) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939107644646129676) (lf 1135002771931168814) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175177933) (lf 1153002877862707212) (lf 16175177933) (lf 16175177933))) (node (node (lf 14027202705) (lf 3539325) (lf 8560226086891635212320) (lf 14027202705)) (node (lf 797232803100295312) (lf 125351037141020) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 132505178579089) (lf 12483231802) (lf 132505178579089) (lf 132505178579089)) (node (lf 679987) (lf 936825694615896076) (lf 679987) (lf 679987))) (node (node (lf 1270030489893355530) (lf 11678031918) (lf 1153025970023153712) (lf 1270030489893355530)) (node (lf 103366643826858) (lf 963872585442574394) (lf 103366643826858) (lf 103366643826858)) (node (lf 68725718491165) (lf 9371909862027747311674) (lf 68725718491165) (lf 68725718491165)) (node (lf 1139544861982818492) (lf 6789077440436839301140) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1335431) (lf 3162411) (lf 7305658333195195957270) (lf 1335431)) (node (lf 3825541157) (lf 963883579015348302) (lf 140750642462788) (lf 3825541157)) (node (lf 8486466157489704943750) (lf 1080958476622889004) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642313) (lf 1022398488668962828) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 909820592747806859) (lf 3244383) (lf 990906273405468698) (lf 909820592747806859)) (node (lf 26941189349415) (lf 918829986595848220) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707800064226900869260) (lf 9298239972726016966702) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927727) (lf 140746883809292) (lf 7449927727) (lf 7449927727))) (node (node (lf 46732801187861) (lf 1105948) (lf 8117360116132747804708) (lf 46732801187861)) (node (lf 31339638464533) (lf 1144039658134208540) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610133) (lf 131955220676686) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121131093) (lf 7674512145478718750734) (lf 8121131093) (lf 8121131093))) (node (node (lf 88521357582479) (lf 12080685108) (lf 1153049059767681072) (lf 88521357582479)) (node (lf 105015911243935) (lf 117658348077140) (lf 105015911243935) (lf 105015911243935)) (node (lf 17248788641) (lf 963882478497087564) (lf 17248788641) (lf 17248788641)) (node (lf 17249067249) (lf 6789122476433113088020) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1613957) (lf 3277113) (lf 8117423158830949711894) (lf 1613957)) (node (lf 1400875) (lf 139646903238740) (lf 1153042464845299792) (lf 1400875)) (node (lf 14027399365) (lf 11677630510) (lf 14027399365) (lf 14027399365)) (node (lf 909421) (lf 140752723509296) (lf 909421) (lf 909421))) (node (node (lf 9961448974183116652550) (lf 3359083) (lf 7674638256163890004000) (lf 9961448974183116652550)) (node (lf 131403519221927) (lf 13825064988) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300615) (lf 8486340042399976734772) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129454063665) (lf 6789194529629104635916) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118207768879251) (lf 139646903238684) (lf 1153018272770555942) (lf 118207768879251)) (node (lf 134702859460757) (lf 1035922482899238956) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804250415303) (lf 139652339056726) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800679) (lf 7674584203072756809742) (lf 8523800679) (lf 8523800679))) (node (node (lf 1335331) (lf 13825531982) (lf 8117540271112959230008) (lf 1335331)) (node (lf 1597507) (lf 1144039660281905252) (lf 1597507) (lf 1597507)) (node (lf 1859747) (lf 113257751412814) (lf 1859747) (lf 1859747)) (node (lf 3293449) (lf 8117315071340380995604) (lf 3293449) (lf 3293449)))) (node (node (node (lf 335897) (lf 3227973) (lf 972865486348091418) (lf 335897)) (node (lf 6862972516324592599178) (lf 131949449314309) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663171) (lf 8412634127599762243630) (lf 1663171) (lf 1663171)) (node (lf 1859787) (lf 7674485122781442850828) (lf 1859787) (lf 1859787))) (node (node (lf 5435957263) (lf 3252619) (lf 103364831199264) (lf 5435957263)) (node (lf 62125695688749) (lf 1144016568389681180) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843418129) (lf 1144013269855010868) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419117745) (lf 990895281510514700) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3825475609) (lf 139648581034110) (lf 7674674293757002055728) (lf 3825475609)) (node (lf 12416614552) (lf 1035926880945750068) (lf 12416614552) (lf 12416614552)) (node (lf 103972048106303450790821912) (lf 7600977394952135344186) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1007675) (lf 7305793436785970806798) (lf 1007675) (lf 1007675))) (node (node (lf 99517413499043) (lf 983047) (lf 972891881338503248) (lf 99517413499043)) (node (lf 55531042054213) (lf 98967589650476) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229092) (lf 1026938369496236116) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227925) (lf 1153022669609173012) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 286731) (lf 3293473) (lf 140747421237268) (lf 286731)) (node (lf 127005338427555) (lf 1035940073407561804) (lf 140750239809598) (lf 127005338427555)) (node (lf 98531217821735768226848774) (lf 9371864818334892130348) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1908841) (lf 9372026971011221946454) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 3424597) (lf 1044936275599491098) (lf 1006739467)) (node (lf 130304007577741) (lf 10604183580) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 8855401021365870575662) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 720652908340920332) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 3441023) (lf 990879885260718112) (lf 1812127763)) (node (lf 1080961228892078224) (lf 138546787287068) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5839167571) (lf 13690896460) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 1153040261258608652) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236557) (lf 963865986829303854) (lf 7674737344151785357360) (lf 18143888236557)) (node (lf 139100906021037) (lf 112160789921868) (lf 139100906021037) (lf 139100906021037)) (node (lf 2072797) (lf 927853679062138956) (lf 2072797) (lf 2072797)) (node (lf 14093884496544902398014) (lf 720657306387431444) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597579) (lf 3440941) (lf 846773497035620374) (lf 1597579)) (node (lf 7046897705) (lf 1144027563976278094) (lf 936857580453101638) (lf 7046897705)) (node (lf 5973286983) (lf 98967723868206) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404901) (lf 140752723230734) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 42334217805837) (lf 3514795) (lf 120952588042266) (lf 42334217805837)) (node (lf 34637904994319) (lf 1035923578652311580) (lf 34637904994319) (lf 34637904994319)) (node (lf 1695823) (lf 102266661453876) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 7010483400919983849484) (lf 16175194343) (lf 16175194343))) (node (node (lf 99516071190675) (lf 112155286536199) (lf 7231952429390097743908) (lf 99516071190675)) (node (lf 11363716797751741415444) (lf 1144040757645852700) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 102762974726246480931749908) (lf 14362001492) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566517) (lf 7305586271203111387150) (lf 8389566517) (lf 8389566517))) (node (node (lf 855771900802154638) (lf 98961684070407) (lf 140750106329144) (lf 855771900802154638)) (node (lf 105015844126878) (lf 10604183636) (lf 105015844126878) (lf 105015844126878)) (node (lf 17248690337) (lf 1026932873280389196) (lf 17248690337) (lf 17248690337)) (node (lf 3195139) (lf 7969714097152671875092) (lf 3195139) (lf 3195139)))) (node (node (node (lf 581639) (lf 3440955) (lf 1153030366324899862) (lf 581639)) (node (lf 3959775267) (lf 117655797940229) (lf 8560280160873489334360) (lf 3959775267)) (node (lf 15638077641) (lf 131953073193006) (lf 15638077641) (lf 15638077641)) (node (lf 909411) (lf 140752723771472) (lf 909411) (lf 909411))) (node (node (lf 113810124955787) (lf 3375473) (lf 8560081971703559094304) (lf 113810124955787)) (node (lf 105015105904783) (lf 15435874332) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405666967695) (lf 8855355988668131672116) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312604388730732592) (lf 8117360102938608271372) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7895918115861830975622) (lf 1294471) (lf 140750106181670) (lf 7895918115861830975622)) (node (lf 9002857885867424759956) (lf 11678236718) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 138553766936676) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783959) (lf 1153012773601722382) (lf 17114783959) (lf 17114783959))) (node (node (lf 11208532131) (lf 14362386518) (lf 1153049060304551992) (lf 11208532131)) (node (lf 13356277955) (lf 1144046257351671920) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280644) (lf 963883578008715342) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244301) (lf 7010555462912068419604) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1187975) (lf 3211591) (lf 140748226035738) (lf 1187975)) (node (lf 11068262641749675245580) (lf 1144046255808168048) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 42336231399437) (lf 9371864819434403758126) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194661) (lf 5903624713299868942348) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288604689) (lf 3449251) (lf 7969849211738563002400) (lf 3288604689)) (node (lf 3288702993) (lf 1026932871938015260) (lf 3288702993) (lf 3288702993)) (node (lf 12396716465226540220432) (lf 9371909858729212428340) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 9445818464107209818288) (lf 8117423153333391573004) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10805780631) (lf 11543814188) (lf 1153022671488221232) (lf 10805780631)) (node (lf 1531963) (lf 13691502668) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 9371864826031473524794) (lf 14564384921) (lf 14564384921)) (node (lf 1711436586065756252) (lf 7969885230639977381902) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 125905692598437) (lf 16912539772) (lf 990910677894529112) (lf 125905692598437)) (node (lf 97926681115941660810297348) (lf 112161729380396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 1144031961552699476) (lf 1892455) (lf 1892455)) (node (lf 3162391) (lf 103364025892884) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548899) (lf 3227941) (lf 891795194289274902) (lf 548899)) (node (lf 1035923583082487942) (lf 112159112495180) (lf 8560181070686570725444) (lf 1035923583082487942)) (node (lf 118211393151171) (lf 9298086849239174463532) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454243913) (lf 9298194966416557129828) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 2885804043) (lf 3359063) (lf 120958896275482) (lf 2885804043)) (node (lf 130304812884109) (lf 837764092583575580) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724033677) (lf 8486529190285791756334) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007367613317292) (lf 855760899175301132) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12013707411) (lf 8926461959) (lf 140748226543648) (lf 12013707411)) (node (lf 3959840787) (lf 1080981565829988380) (lf 3959840787) (lf 3959840787)) (node (lf 14430134419) (lf 131955086458956) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 140746884366348) (lf 2023603) (lf 2023603))) (node (node (lf 51129237069837) (lf 1026916381612605486) (lf 936845485825196080) (lf 51129237069837)) (node (lf 138551150198964) (lf 1135019266887614540) (lf 138551150198964) (lf 138551150198964)) (node (lf 192420910907470) (lf 9371873843126332932172) (lf 192420910907470) (lf 192420910907470)) (node (lf 141304358887615) (lf 855765297221812244) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 8117396137233185439766) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 117653516222471) (lf 1153040265150922822) (lf 15637749927)) (node (lf 7047028805) (lf 810743596075876398) (lf 7047028805) (lf 7047028805)) (node (lf 132506789388489) (lf 101161713991706) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112711552835723) (lf 3457381) (lf 140753058463770) (lf 112711552835723)) (node (lf 91277957943850287122169894) (lf 1144009971319816220) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232238784583) (lf 117659824472116) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114718439) (lf 720652912501719052) (lf 17114718439) (lf 17114718439))) (node (node (lf 98966248267908) (lf 125353251864604) (lf 140750106165284) (lf 98966248267908)) (node (lf 103915996995733) (lf 138546787581980) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232775720983) (lf 983124) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980549861) (lf 828740400520052750) (lf 16980549861) (lf 16980549861))) (node (node (lf 855771900802154638) (lf 98964972961844) (lf 8560145035292481929272) (lf 855771900802154638)) (node (lf 4228325425) (lf 1035945572643422294) (lf 4228325425) (lf 4228325425)) (node (lf 140752254009504) (lf 9298194953222417596492) (lf 140752254009504) (lf 140752254009504)) (node (lf 3449251) (lf 1153009475469443092) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1630343) (lf 3375425) (lf 1153040261929697302) (lf 1630343)) (node (lf 11611234467) (lf 125352379449349) (lf 140752253075548) (lf 11611234467)) (node (lf 5302231115) (lf 7527109347266800336942) (lf 5302231115) (lf 5302231115)) (node (lf 614443) (lf 140753059471464) (lf 614443) (lf 614443))) (node (node (lf 7600770206283894702214) (lf 3482023) (lf 7674674284960909033504) (lf 7600770206283894702214)) (node (lf 7010555477762724118670) (lf 17046683676) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 936862535504150670) (lf 7896134304032744914996) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507191877809) (lf 7231952416195958210572) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1253401) (lf 117658348478550) (lf 936839988267057190) (lf 1253401)) (node (lf 1515577) (lf 963865988372807726) (lf 1515577) (lf 1515577)) (node (lf 1108004270018969750) (lf 138553901154406) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 66528305946681) (lf 1153018271159943182) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013854883) (lf 15435874309) (lf 104466221875262) (lf 12013854883)) (node (lf 14161600707) (lf 7527055302971760164908) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132933) (lf 9298185947122674466894) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162383) (lf 1153018271562596372) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1187973) (lf 3375437) (lf 990883183660941338) (lf 1187973)) (node (lf 11068532859376786243596) (lf 139647037456504) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 59929625501773) (lf 8486430111093989425198) (lf 59929625501773) (lf 59929625501773)) (node (lf 8389501029) (lf 846758103201513484) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805715087) (lf 3187075) (lf 882793494203629600) (lf 10805715087)) (node (lf 91882494582086001678942224) (lf 1144026463994478620) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178595533) (lf 1144013269855305780) (lf 132505178595533) (lf 132505178595533)) (node (lf 958563) (lf 7969876222341210996748) (lf 958563) (lf 958563))) (node (node (lf 12416393365) (lf 1035922481221517356) (lf 972880885416919088) (lf 12416393365)) (node (lf 11585104751532957909034) (lf 15302115428) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1802450) (lf 8855364999165921312826) (lf 1802450) (lf 1802450)) (node (lf 141304224719037) (lf 1153035863346249742) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8412490009117514285188) (lf 927843786880041018) (lf 1044956072446328924) (lf 8412490009117514285188)) (node (lf 918844288368394372) (lf 125355869110316) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563297027211302) (lf 1135032458745249876) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293463) (lf 8117423157731438084116) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 155653) (lf 3277083) (lf 8117504222524730900500) (lf 155653)) (node (lf 56628003266595) (lf 102262634921989) (lf 882809986878046270) (lf 56628003266595)) (node (lf 1630279) (lf 139649520484396) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 138546787582036) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1384593) (lf 3490127) (lf 140749299908634) (lf 1384593)) (node (lf 95119232770189) (lf 112160789856284) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344237589254090412032012) (lf 963865983540953134) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315497005) (lf 8117234002149041668108) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026940557) (lf 3441021) (lf 8560181050895361425440) (lf 14026940557)) (node (lf 132503030849681) (lf 113257751363612) (lf 132503030849681) (lf 132503030849681)) (node (lf 14027432137) (lf 125356808634426) (lf 14027432137) (lf 14027432137)) (node (lf 974899) (lf 7674737324360576057356) (lf 974899) (lf 974899))) (node (node (lf 32437539397651) (lf 1135001673023848492) (lf 7969849220534656024624) (lf 32437539397651)) (node (lf 855787295844221098) (lf 17046945918) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 68725718556749) (lf 102262635135034) (lf 68725718556749) (lf 68725718556749)) (node (lf 1153060609204256956) (lf 140747018584078) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 1597573) (lf 3260711) (lf 8117288050842128351254) (lf 1597573)) (node (lf 3825541159) (lf 1144026464464650316) (lf 1153040265016705092) (lf 3825541159)) (node (lf 8486430125394151096454) (lf 8855401020266358947884) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454227497) (lf 9372026979807314968678) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13624254603) (lf 3277145) (lf 140750239547418) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 94566053412892) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629901) (lf 8855473078959908634670) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584210991) (lf 990868890009681932) (lf 7584210991) (lf 7584210991))) (node (node (lf 1220629) (lf 229381) (lf 846773497975144484) (lf 1220629)) (node (lf 12550824083) (lf 1080989262411497500) (lf 12550824083) (lf 12550824083)) (node (lf 51133264076869) (lf 117661569302606) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007157) (lf 6493920524759159963662) (lf 2007157) (lf 2007157))) (node (node (lf 10478164982626875818004) (lf 1135002772535476270) (lf 1153042462697816112) (lf 10478164982626875818004)) (node (lf 8523341883) (lf 1080977170870698062) (lf 8523341883) (lf 8523341883)) (node (lf 14832836769) (lf 1135019264605585484) (lf 14832836769) (lf 14832836769)) (node (lf 140754603065534) (lf 1044916484389945364) (lf 140754603065534) (lf 140754603065534)))) (node (node (node (lf 1155205) (lf 3473717) (lf 990895282181603350) (lf 1155205)) (node (lf 15637815465) (lf 8926462036) (lf 1153040265822011472) (lf 15637815465)) (node (lf 14027399367) (lf 102266258800686) (lf 14027399367) (lf 14027399367)) (node (lf 1049465172316979368) (lf 936839988602601510) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 918828891447050372) (lf 3457383) (lf 1153012774809681952) (lf 918828891447050372)) (node (lf 97318524510351) (lf 1144013269854748700) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364581849158054887438) (lf 139650057355316) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16040714415) (lf 7674584201973245181964) (lf 16040714415) (lf 16040714415))) (node (node (lf 1252047977019793414) (lf 8053293063) (lf 6789194543922755797030) (lf 1252047977019793414)) (node (lf 134702591025317) (lf 927836091842150444) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511405016791359471638) (lf 131955757547606) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523817079) (lf 7674566188674247294990) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805829785) (lf 13691297868) (lf 7969930289725995352120) (lf 10805829785)) (node (lf 175926021652512) (lf 1035953269224816740) (lf 175926021652512) (lf 175926021652512)) (node (lf 1876195) (lf 1144026463994839116) (lf 1876195) (lf 1876195)) (node (lf 3211529) (lf 1153011674492731412) (lf 3211529) (lf 3211529)))) (node (node (node (lf 204817) (lf 3547567) (lf 103364830691354) (lf 204817)) (node (lf 11745452171) (lf 1144039658738401380) (lf 11745452171) (lf 11745452171)) (node (lf 13893198019) (lf 7600977388355065577518) (lf 13893198019) (lf 13893198019)) (node (lf 1958115) (lf 6789041407241773760524) (lf 1958115) (lf 1958115))) (node (node (lf 1140973581) (lf 3473779) (lf 936852087324147744) (lf 1140973581)) (node (lf 8781505959233624260750) (lf 1080966172666970140) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434573) (lf 963869282075836468) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419314385) (lf 855787292689154060) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2214797333) (lf 138549069389948) (lf 846777896827027504) (lf 2214797333)) (node (lf 11511308765289616048152) (lf 12080889908) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426865737) (lf 16912449656) (lf 66526426865737) (lf 66526426865737)) (node (lf 13872496542763149099064) (lf 140750105985038) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 88255274378863047984037892) (lf 16107233392) (lf 972886383780364358) (lf 88255274378863047984037892)) (node (lf 55531042021443) (lf 783720901215895596) (lf 55531042021443) (lf 55531042021443)) (node (lf 130307497435301) (lf 9372026966613175435342) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424531) (lf 8117396136133673811988) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 155655) (lf 3211553) (lf 990873288190951444) (lf 155655)) (node (lf 10847144907794660253702) (lf 1144016568860000314) (lf 8560262132181328658494) (lf 10847144907794660253702)) (node (lf 98530627489893313900199942) (lf 918828887621337132) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394278) (lf 1035945570093285462) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1646761) (lf 3260753) (lf 972878680487821338) (lf 1646761)) (node (lf 130304007577765) (lf 125354929586204) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114897932) (lf 1144009971320127534) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175177901) (lf 846759202713157644) (lf 16175177901) (lf 16175177901))) (node (node (lf 1204243) (lf 3359103) (lf 1153035864554209312) (lf 1204243)) (node (lf 1080961229026328744) (lf 126450682986524) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16174948553) (lf 138550948364346) (lf 16174948553) (lf 16174948553)) (node (lf 111830139851395718072385586) (lf 1153035863212032012) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1270046982634954770) (lf 11677319175) (lf 7674728336952530599984) (lf 1270046982634954770)) (node (lf 104466155454634) (lf 1026922980225876026) (lf 104466155454634) (lf 104466155454634)) (node (lf 1567303803253391388) (lf 8486529196882861523002) (lf 1567303803253391388) (lf 1567303803253391388)) (node (lf 2089087) (lf 846759203250028564) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597575) (lf 3244331) (lf 8117315072439892623382) (lf 1597575)) (node (lf 7046766629) (lf 1080977169192976462) (lf 1153049061109858372) (lf 7046766629)) (node (lf 1646665) (lf 9298239971626505338924) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 124803965206540) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1155085) (lf 3277151) (lf 140751447654426) (lf 1155085)) (node (lf 26941189349391) (lf 95663149137948) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898132620) (lf 9372026949020989390894) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735119) (lf 6493974566855176880140) (lf 8523735119) (lf 8523735119))) (node (node (lf 83417800140907063963435012) (lf 102263507337244) (lf 8560081973902582349860) (lf 83417800140907063963435012)) (node (lf 11363716797751741530148) (lf 1080990361923141660) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 51132995510293) (lf 13825409102) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131061) (lf 8117234003248553295886) (lf 8121131061) (lf 8121131061))) (node (node (lf 105014166282391) (lf 837768495663366196) (lf 936852088934760504) (lf 105014166282391)) (node (lf 140200551866543) (lf 125354929586260) (lf 140200551866543) (lf 140200551866543)) (node (lf 17248755921) (lf 9298122895628379537484) (lf 17248755921) (lf 17248755921)) (node (lf 17249050865) (lf 846764700808249364) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 122887) (lf 3309881) (lf 1153029266813255702) (lf 122887)) (node (lf 3154485291) (lf 1026938369496236039) (lf 140751447769168) (lf 3154485291)) (node (lf 14564270277) (lf 117659421818926) (lf 14564270277) (lf 14564270277)) (node (lf 893027) (lf 124807187726392) (lf 893027) (lf 893027))) (node (node (lf 9961593089371192508422) (lf 3391851) (lf 7969786161343779700768) (lf 9961593089371192508422)) (node (lf 105015240155279) (lf 688156) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912858300559) (lf 9371783757939645825076) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488510992464) (lf 846773496364531724) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118208171548823) (lf 139646432673799) (lf 8117396146029278461990) (lf 118208171548823)) (node (lf 134702322458773) (lf 94568604172332) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 126459138850916) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800663) (lf 1153011674090078222) (lf 8523800663) (lf 8523800663))) (node (node (lf 2617548835) (lf 1089620) (lf 1153040264211398712) (lf 2617548835)) (node (lf 4765294659) (lf 126454441377894) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 1135020364117213262) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 1153012774004375572) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598041) (lf 3260741) (lf 990879885126008858) (lf 598041)) (node (lf 1417261) (lf 131949449314311) (lf 1417261) (lf 1417261)) (node (lf 1663115) (lf 8855355985369596788782) (lf 1663115) (lf 1663115)) (node (lf 1663147) (lf 8117206980551277395980) (lf 1663147) (lf 1663147))) (node (node (lf 2214731789) (lf 3375481) (lf 1044938478381236256) (lf 2214731789)) (node (lf 3288719377) (lf 927853678659469340) (lf 3288719377) (lf 3288719377)) (node (lf 12396716465226540220488) (lf 8412679166894570913844) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 9445818464107210014928) (lf 103363489021964) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5972959257) (lf 783720902088310828) (lf 7969822198936891752496) (lf 5972959257)) (node (lf 101716906541208) (lf 1135006072748081204) (lf 101716906541208) (lf 101716906541208)) (node (lf 12691900403601495359512) (lf 918836584202731578) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2072701) (lf 7674728318260832927758) (lf 2072701) (lf 2072701))) (node (node (lf 125905692565667) (lf 16912449541) (lf 990906279848018000) (lf 125905692565667)) (node (lf 55531042086981) (lf 8855247897879028072492) (lf 55531042086981) (lf 55531042086981)) (node (lf 8707908163813707907236) (lf 1035945568885194836) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277077) (lf 936852086518841364) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548875) (lf 3326241) (lf 1153049057888632852) (lf 548875)) (node (lf 783718705347707014) (lf 1035940073541779532) (lf 7674737355146901635140) (lf 783718705347707014)) (node (lf 118211393167559) (lf 927836086876094508) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454243941) (lf 1135024762164019286) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812045835) (lf 3473749) (lf 140749836845082) (lf 1812045835)) (node (lf 103915460010125) (lf 138549069316124) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849485) (lf 963865985822670894) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980484301) (lf 792710503452590092) (lf 16980484301) (lf 16980484301))) (node (node (lf 3422773267) (lf 3473791) (lf 8560280130087163756576) (lf 3422773267)) (node (lf 1466419) (lf 139646433132572) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 117661435084876) (lf 5704933395) (lf 5704933395)) (node (lf 2007219) (lf 990868890144440332) (lf 2007219) (lf 2007219))) (node (node (lf 51129505521691) (lf 1026916379263352837) (lf 8560181059691454447664) (lf 51129505521691)) (node (lf 139100905971885) (lf 963882481047224396) (lf 139100905971885) (lf 139100905971885)) (node (lf 16980353229) (lf 8855365009061525962828) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544365527102) (lf 792714901499101204) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1335443) (lf 3457325) (lf 7674638250666331865110) (lf 1335443)) (node (lf 11342766245) (lf 1144027563506122759) (lf 8560226107782356140102) (lf 11342766245)) (node (lf 7047028807) (lf 6862999539014284247086) (lf 7047028807) (lf 7047028807)) (node (lf 128108608659625) (lf 124804502077460) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 80999653353768227677749252) (lf 3375461) (lf 1044956066809085978) (lf 80999653353768227677749252)) (node (lf 34637770743823) (lf 1080959575597105180) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535523139655) (lf 112162266251316) (lf 44535523139655) (lf 44535523139655)) (node (lf 17114734831) (lf 7674566187574735667212) (lf 17114734831) (lf 17114734831))) (node (node (lf 83572884127876) (lf 5637373957) (lf 8117396144929766834212) (lf 83572884127876)) (node (lf 101716973740197) (lf 131949449314332) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 15301640276) (lf 1761367) (lf 1761367)) (node (lf 7852564565) (lf 1153003977508569102) (lf 7852564565) (lf 7852564565))) (node (node (lf 87971601760398) (lf 1026919680013271092) (lf 7674701319752812838968) (lf 87971601760398)) (node (lf 139650796044462) (lf 138549069316180) (lf 139650796044462) (lf 139650796044462)) (node (lf 140752254075088) (lf 9298185946023162839116) (lf 140752254075088) (lf 140752254075088)) (node (lf 3227907) (lf 8117288049742616723476) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1171591) (lf 3473723) (lf 8117504223624242528278) (lf 1171591)) (node (lf 3959775243) (lf 117655797940231) (lf 1153042465382170712) (lf 3959775243)) (node (lf 15638143177) (lf 11677925422) (lf 15638143177) (lf 15638143177)) (node (lf 909387) (lf 118753900347480) (lf 909387) (lf 909387))) (node (node (lf 113811198697611) (lf 3408241) (lf 1153018272367902752) (lf 113811198697611)) (node (lf 105015105872015) (lf 16107044892) (lf 105015105872015) (lf 105015105872015)) (node (lf 113813078204559) (lf 918833288083767348) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419363561) (lf 1153018271025725452) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 963853893275631750) (lf 112160790339660) (lf 891803991993270310) (lf 963853893275631750)) (node (lf 9002839869819446395028) (lf 918829992099020846) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108004270019068102) (lf 139653278580836) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16577781975) (lf 846773496498749454) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476967587) (lf 15301640197) (lf 882809993186279486) (lf 11476967587)) (node (lf 13624713411) (lf 138549069316216) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280612) (lf 9298122896727891165262) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260685) (lf 7674638249566820237332) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1253511) (lf 3227975) (lf 990882084149297178) (lf 1253511)) (node (lf 11068532859376786292772) (lf 138546787581957) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51132458688525) (lf 927837186387722286) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389533805) (lf 6051198665889813790732) (lf 8389533805) (lf 8389533805))) (node (node (lf 5436088337) (lf 3473785) (lf 8117423164328507850784) (lf 5436088337)) (node (lf 7583703085) (lf 1080976068271767580) (lf 7583703085) (lf 7583703085)) (node (lf 12396716465226540187664) (lf 8855464075059188760628) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 9445818464106941382832) (lf 855760901323079692) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12416393367) (lf 837764097616855084) (lf 882808892869345328) (lf 12416393367)) (node (lf 34638576115755) (lf 13825720398) (lf 34638576115755) (lf 34638576115755)) (node (lf 119311374549144) (lf 927843783457488954) (lf 119311374549144) (lf 119311374549144)) (node (lf 1711436586065690716) (lf 8117459183229922230286) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 125906229469349) (lf 17046683653) (lf 118759873036376) (lf 125906229469349)) (node (lf 97926681115943860034904068) (lf 113261241024556) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731273252903) (lf 1035953265466703956) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211543) (lf 1044938477575929876) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 990874387567820822) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 1135019264605519877) (lf 936856480941473860) (lf 1035923583015338118)) (node (lf 127007486173379) (lf 9371873825534146887724) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454243881) (lf 9298240002412830916708) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5033287691) (lf 3424599) (lf 12617236506) (lf 5033287691)) (node (lf 6936768500368374268044) (lf 918828887084204060) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510062301325) (lf 8855464071760653877294) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 882782497342177292) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 10603429895) (lf 1153049058693939232) (lf 14161191059)) (node (lf 12550840499) (lf 117655797940252) (lf 12550840499) (lf 12550840499)) (node (lf 1728707) (lf 13691191372) (lf 1728707) (lf 1728707)) (node (lf 1859795) (lf 1153049057351761932) (lf 1859795) (lf 1859795))) (node (node (lf 18143888187405) (lf 1035923580733145134) (lf 8560226095687728234544) (lf 18143888187405)) (node (lf 138551150198956) (lf 113260301549646) (lf 138551150198956) (lf 138551150198956)) (node (lf 192422991355982) (lf 963882476215369804) (lf 192422991355982) (lf 192422991355982)) (node (lf 140204310388927) (lf 936830091722440724) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 106501) (lf 3457327) (lf 8560117995003019984918) (lf 106501)) (node (lf 11879653541) (lf 125351037140999) (lf 990900775981645894) (lf 11879653541)) (node (lf 5973352521) (lf 7896017207143898185774) (lf 5973352521) (lf 5973352521)) (node (lf 132506789388457) (lf 101163324604442) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 112711552868493) (lf 3506533) (lf 7674584212968361459744) (lf 112711552868493)) (node (lf 91277957943850287122169870) (lf 12080021532) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523106831) (lf 126455917625396) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911055) (lf 8560009903114404757516) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 126450682527751) (lf 7674701308757696561188) (lf 1237015)) (node (lf 103916265447589) (lf 139646433427484) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 16912449620) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549813) (lf 855761998686928910) (lf 16980549813) (lf 16980549813))) (node (node (lf 104464276177038) (lf 98964099989511) (lf 1153025970560024632) (lf 104464276177038)) (node (lf 4228325409) (lf 1080981568917209174) (lf 4228325409) (lf 4228325409)) (node (lf 140751985574048) (lf 9371981929517390020684) (lf 140751985574048) (lf 140751985574048)) (node (lf 3514795) (lf 6493992585651732906004) (lf 3514795) (lf 3514795)))) (node (node (node (lf 204807) (lf 3408193) (lf 1153042460952985622) (lf 204807)) (node (lf 12550774955) (lf 125353252028516) (lf 1153049062720471132) (lf 12550774955)) (node (lf 13893214411) (lf 837765193840148526) (lf 13893214411) (lf 13893214411)) (node (lf 109412288176133264657432618) (lf 5460875833932270125068) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7600842263877932630150) (lf 3539313) (lf 7969822190140798730272) (lf 7600842263877932630150)) (node (lf 8781505959783715651750) (lf 918836583665713180) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071971074416656526) (lf 8855364995867386429492) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 141303419347177) (lf 7674674273965792755724) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1677910037) (lf 126454441500774) (lf 1153035864956862502) (lf 1677910037)) (node (lf 8120639541) (lf 1035923582410866734) (lf 8120639541) (lf 8120639541)) (node (lf 1108003719927611542) (lf 139653412798566) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 66527500640313) (lf 7674674275065304383502) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8338730055520019054755) (lf 15436128358) (lf 140750240579646) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 7600842279266732589100) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132901) (lf 9371972923417646891086) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211535) (lf 846777894947979284) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1253509) (lf 3440973) (lf 828759092217905178) (lf 1253509)) (node (lf 97318390292645) (lf 1144052852743716988) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132727140365) (lf 8855364992568851546158) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315693645) (lf 7010429357724455305228) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456911) (lf 3219847) (lf 8560172043696106668064) (lf 11879456911)) (node (lf 97318524526761) (lf 113255335444508) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027448521) (lf 112162668904506) (lf 14027448521) (lf 14027448521)) (node (lf 958547) (lf 8117450174931155845132) (lf 958547) (lf 958547))) (node (node (lf 14563877013) (lf 1080958477495304236) (lf 990895283926433840) (lf 14563877013)) (node (lf 11585104751532957909018) (lf 15436333158) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1802442) (lf 927843785873408058) (lf 1802442) (lf 1802442)) (node (lf 141304224653501) (lf 972855591146553358) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8412526037914533249156) (lf 102263507550266) (lf 140752253845596) (lf 8412526037914533249156)) (node (lf 8412634141899923931268) (lf 126455380754476) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777095) (lf 126451891093588) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326231) (lf 1153025968144105492) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 286725) (lf 3490077) (lf 1153035863748902932) (lf 286725)) (node (lf 10846892702916925472774) (lf 102263507845178) (lf 8117504245614475083838) (lf 10846892702916925472774)) (node (lf 56630151028807) (lf 7527109346167288709164) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143297191) (lf 139646433427540) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1646737) (lf 3178833) (lf 103366441500698) (lf 1646737)) (node (lf 103915460059277) (lf 113260301500444) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827885064449117683724) (lf 1080959575597416494) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175177957) (lf 666609716973174796) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879587985) (lf 3473789) (lf 8117504229121800667168) (lf 11879587985)) (node (lf 132503030833321) (lf 1135020364117164060) (lf 132503030833321) (lf 132503030833321)) (node (lf 16174948557) (lf 126456320278586) (lf 16174948557) (lf 16174948557)) (node (lf 811091) (lf 8117459182130410602508) (lf 811091) (lf 811091))) (node (node (lf 32437539397643) (lf 1144008872278605868) (lf 8117423173124600873008) (lf 32437539397643)) (node (lf 104466222637234) (lf 918836589168787514) (lf 104466222637234) (lf 104466222637234)) (node (lf 51132995575837) (lf 1144016568389894202) (lf 51132995575837) (lf 51132995575837)) (node (lf 1153060609204125884) (lf 1153049057485979662) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1138823) (lf 3309863) (lf 1153009475603660822) (lf 1138823)) (node (lf 7046766631) (lf 1144026463994478599) (lf 8560280149878373056580) (lf 7046766631)) (node (lf 8486466154191170060422) (lf 9371909854331165917228) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738633) (lf 1135033558257041510) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11476787339) (lf 3342681) (lf 990899676335603738) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 1144008871808172060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132676) (lf 1035923579860729902) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735143) (lf 76972122390540) (lf 8523735143) (lf 8523735143))) (node (node (lf 46731190509587) (lf 1089564) (lf 7010555471708161441828) (lf 46731190509587)) (node (lf 1482805) (lf 125352379449372) (lf 1482805) (lf 1482805)) (node (lf 51133264076821) (lf 125358150811726) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389599349) (lf 6789068429939049660430) (lf 8389599349) (lf 8389599349))) (node (node (lf 10478164982626875817996) (lf 1135002771930857479) (lf 1044931877553291312) (lf 10478164982626875817996)) (node (lf 8523341871) (lf 113260301844558) (lf 8523341871) (lf 8523341871)) (node (lf 17248788689) (lf 1144026463994544204) (lf 17248788689) (lf 17248788689)) (node (lf 140204243271870) (lf 140747420680212) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1220741) (lf 3522869) (lf 103364160110614) (lf 1220741)) (node (lf 15637881001) (lf 8053751815) (lf 990906273539784784) (lf 15637881001)) (node (lf 14564270279) (lf 112161863598126) (lf 14564270279) (lf 14564270279)) (node (lf 1080992019110232232) (lf 124807187660848) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 918828891648401540) (lf 3260777) (lf 6789194540624220913696) (lf 918828891648401540)) (node (lf 105015240155303) (lf 12482723868) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644900102929465358) (lf 7600896326860307644468) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 8117306059743079727116) (lf 1974385) (lf 1974385))) (node (node (lf 1252047976952643590) (lf 138547391594524) (lf 846773498109362214) (lf 1252047976952643590)) (node (lf 134702591025301) (lf 94568603877420) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748167) (lf 14362280022) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147495) (lf 8560009904213916385294) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805829777) (lf 13690830855) (lf 8117504242315940200504) (lf 10805829777)) (node (lf 175926021586976) (lf 125354929750116) (lf 175926021586976) (lf 175926021586976)) (node (lf 1892579) (lf 9372081008709192351820) (lf 1892579) (lf 1892579)) (node (lf 3227913) (lf 6494001592850987663380) (lf 3227913) (lf 3227913)))) (node (node (node (lf 335889) (lf 3178821) (lf 855771894291628058) (lf 335889)) (node (lf 12550758563) (lf 126452763656294) (lf 12550758563) (lf 12550758563)) (node (lf 1695947) (lf 918829987132964910) (lf 1695947) (lf 1695947)) (node (lf 1958091) (lf 7010402336126691033100) (lf 1958091) (lf 1958091))) (node (node (lf 2214731791) (lf 3506547) (lf 972880884343177248) (lf 2214731791)) (node (lf 1450033) (lf 102262634922012) (lf 1450033) (lf 1450033)) (node (lf 44535523155985) (lf 1080962874132299828) (lf 44535523155985) (lf 44535523155985)) (node (lf 141303419314353) (lf 936852085981970444) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3825410069) (lf 138549069406332) (lf 7010591507102250238000) (lf 3825410069)) (node (lf 101716906541208) (lf 837768497341087796) (lf 101716906541208) (lf 101716906541208)) (node (lf 66526426865689) (lf 17046683768) (lf 66526426865689) (lf 66526426865689)) (node (lf 1024123) (lf 7231979438893234110478) (lf 1024123) (lf 1024123))) (node (node (lf 88255274414891845003001860) (lf 983045) (lf 108864268386374) (lf 88255274414891845003001860)) (node (lf 46734412161093) (lf 9297942734051098345516) (lf 46734412161093) (lf 46734412161093)) (node (lf 134705543946405) (lf 1135020364117508174) (lf 134705543946405) (lf 134705543946405)) (node (lf 3178773) (lf 828743701605318676) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548871) (lf 3244321) (lf 8560280123490093989908) (lf 548871)) (node (lf 127004935774371) (lf 112159112200268) (lf 1153040264614051902) (lf 127004935774371)) (node (lf 98531217785703672605851654) (lf 8855355984270085161004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8781695141208057757862) (lf 9371981935014948159574) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7379454317793767374980) (lf 3342673) (lf 990893079265738778) (lf 7379454317793767374980)) (node (lf 103915728511117) (lf 126454441230364) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082885) (lf 8412679163596036030510) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484325) (lf 8117243009348296425484) (lf 16980484325) (lf 16980484325))) (node (node (lf 1543675923) (lf 3383707) (lf 8117540257918819696672) (lf 1543675923)) (node (lf 1080961229026328720) (lf 131948912214044) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16174948497) (lf 139650460008506) (lf 16174948497) (lf 16174948497)) (node (lf 2023669) (lf 8117540246923703418892) (lf 2023669) (lf 2023669))) (node (node (lf 1270046982634954762) (lf 918829990421299246) (lf 8117450194722365145136) (lf 1270046982634954762)) (node (lf 103916399665325) (lf 102265185566778) (lf 103916399665325) (lf 103916399665325)) (node (lf 1567320846287667228) (lf 9371972912422530613306) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 14093884496544902529118) (lf 7305586274501646270484) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1204363) (lf 3375405) (lf 1153012774138593302) (lf 1204363)) (node (lf 3825606697) (lf 113257751363589) (lf 7969930297422576746566) (lf 3825606697)) (node (lf 4899528773) (lf 9372026947921477763116) (lf 4899528773) (lf 4899528773)) (node (lf 108807751456828358694338600) (lf 1022405085738827788) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 24740957921293) (lf 3318163) (lf 990910671452045338) (lf 24740957921293)) (node (lf 34637904994343) (lf 963865983540641820) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854107422429315212) (lf 1135002771931463726) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735087) (lf 6789122472035066576908) (lf 8523735087) (lf 8523735087))) (node (node (lf 83418980732527781374738436) (lf 112155286536197) (lf 1153018272636338212) (lf 83418980732527781374738436)) (node (lf 11363716797751741530132) (lf 126451891093532) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 102762974726248130400632900) (lf 138552290541646) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566565) (lf 1153002877996924942) (lf 8389566565) (lf 8389566565))) (node (node (lf 105014166282383) (lf 918833288956182580) (lf 990895284463304760) (lf 105014166282383)) (node (lf 140200551866527) (lf 126454441230420) (lf 140200551866527) (lf 140200551866527)) (node (lf 14564335777) (lf 9371909871923351961676) (lf 14564335777) (lf 14564335777)) (node (lf 141304291885296) (lf 7010483405318030360596) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 188423) (lf 3359035) (lf 7674737329858134196246) (lf 188423)) (node (lf 3959791659) (lf 1035945571099918422) (lf 1153049061915164752) (lf 3959791659)) (node (lf 15638012101) (lf 125356003328046) (lf 15638012101) (lf 15638012101)) (node (lf 893003) (lf 17181409379) (lf 893003) (lf 893003))) (node (node (lf 81605370723237347941498886) (lf 3457387) (lf 8117360113933724549152) (lf 81605370723237347941498886)) (node (lf 131404458762415) (lf 14362001436) (lf 131404458762415) (lf 131404458762415)) (node (lf 131405666967751) (lf 918833285667848244) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577312605488510992432) (lf 7231916387398939181068) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 118208171532435) (lf 139647037456412) (lf 8560118003799113007142) (lf 118208171532435)) (node (lf 6936804533563976614036) (lf 1135001674701570092) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 131956697071716) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798679) (lf 7305658328797149446158) (lf 7986798679) (lf 7986798679))) (node (node (lf 2885984291) (lf 688135) (lf 1153042463234687032) (lf 2885984291)) (node (lf 5033730115) (lf 1144040759793533030) (lf 5033730115) (lf 5033730115)) (node (lf 57731139018789) (lf 1144027563506171982) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178765) (lf 6789194534027151147028) (lf 3178765) (lf 3178765)))) (node (node (node (lf 598057) (lf 3342661) (lf 87967238717466) (lf 598057)) (node (lf 24741897609229) (lf 1135039056419192944) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 918829989548884014) (lf 1679437) (lf 1679437)) (node (lf 1071986468854513834) (lf 639588119208902668) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 3288473613) (lf 3408249) (lf 140750106132512) (lf 3288473613)) (node (lf 7583703087) (lf 112155823800348) (lf 7583703087) (lf 7583703087)) (node (lf 12396576851988690042896) (lf 8855401024664405458996) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9445818464107210014896) (lf 140750105968652) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5973155865) (lf 783720902222528556) (lf 8117396151526836600880) (lf 5973155865)) (node (lf 12416516248) (lf 1144013272002838580) (lf 12416516248) (lf 12416516248)) (node (lf 12691900403601361141784) (lf 7896125300132025040954) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 14020088513050675347548) (lf 882783598598979598) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 125906229436579) (lf 16912523388) (lf 114361826525264) (lf 125906229436579)) (node (lf 97926090784102505085681668) (lf 9371756731943835041836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003056068993060733092) (lf 1080981565829988436) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293461) (lf 972880883537870868) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 286739) (lf 3178789) (lf 792716001010728982) (lf 286739)) (node (lf 8486285992611741450374) (lf 1080976069681348684) (lf 8117459212916736180292) (lf 8486285992611741450374)) (node (lf 127007486189767) (lf 8855364991469339918380) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500755045) (lf 1144031961552978006) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2885787659) (lf 3490133) (lf 114361826410522) (lf 2885787659)) (node (lf 130304812884133) (lf 139648580960284) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510062301381) (lf 9298122879135705120814) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484269) (lf 828739301008424972) (lf 16980484269) (lf 16980484269))) (node (node (lf 82814444134824463330082835) (lf 3506559) (lf 1153042461624074272) (lf 82814444134824463330082835)) (node (lf 3959857203) (lf 1026938369496236060) (lf 3959857203) (lf 3959857203)) (node (lf 1761491) (lf 125358016593996) (lf 1761491) (lf 1761491)) (node (lf 2023651) (lf 8560280119092047478796) (lf 2023651) (lf 2023651))) (node (node (lf 15944730714125) (lf 1026916381478387758) (lf 1153030368069730352) (lf 15944730714125)) (node (lf 103916332548268) (lf 1080976071359070284) (lf 103916332548268) (lf 103916332548268)) (node (lf 16980353229) (lf 927853681478058060) (lf 16980353229) (lf 16980353229)) (node (lf 115457101795695841518534718) (lf 828743699054936084) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597587) (lf 3506477) (lf 1153018271696814102) (lf 1597587)) (node (lf 11879653543) (lf 117653516222469) (lf 1153035867104346182) (lf 11879653543)) (node (lf 5436416069) (lf 7527082325669036064814) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404873) (lf 1022405086275698708) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 81000833945388945089052676) (lf 3391845) (lf 140752253059098) (lf 81000833945388945089052676)) (node (lf 34637770711055) (lf 95665565057052) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232238784587) (lf 113261777895476) (lf 52232238784587) (lf 52232238784587)) (node (lf 16175194319) (lf 7969714092754625363980) (lf 16175194319) (lf 16175194319))) (node (node (lf 810731505810817156) (lf 8926167068) (lf 8560118002699601379364) (lf 810731505810817156)) (node (lf 101716973740181) (lf 1135039055815114780) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775721031) (lf 15435874388) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852564533) (lf 720654007852548110) (lf 7852564533) (lf 7852564533))) (node (node (lf 104464343359638) (lf 1080962875541815348) (lf 7969849224932702535736) (lf 104464343359638)) (node (lf 139650796044446) (lf 139648580960340) (lf 139650796044446) (lf 139650796044446)) (node (lf 120960776274080) (lf 9371972922318135263308) (lf 120960776274080) (lf 120960776274080)) (node (lf 3260675) (lf 720657310548230164) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1237127) (lf 3522875) (lf 1153035863883120662) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 117656804851798) (lf 140751984640088) (lf 90067113590792198824411146)) (node (lf 8560262142083443769540) (lf 138550143057966) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 909355) (lf 140751984681048) (lf 909355) (lf 909355))) (node (node (lf 113811198828687) (lf 3441009) (lf 846777895753285664) (lf 113811198828687)) (node (lf 131403384938639) (lf 983068) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532684431) (lf 9371864822732938641460) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419363537) (lf 846777894411108364) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 963857191877664902) (lf 113260301967438) (lf 8560181054193896308774) (lf 963857191877664902)) (node (lf 9002857884217955877012) (lf 927837191353778222) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 972895731106496662) (lf 131956831289446) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 139654554501334) (lf 7674638246268285353998) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 12013838499) (lf 15301910628) (lf 936853188714823742) (lf 12013838499)) (node (lf 14161584323) (lf 139648580960376) (lf 14161584323) (lf 14161584323)) (node (lf 107598382910851810972958756) (lf 9371909873022863589454) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3293453) (lf 8117360107336654782484) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1384583) (lf 3260743) (lf 792724797103849498) (lf 1384583)) (node (lf 11068532859376786292748) (lf 138547391594616) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 51132727140421) (lf 7896134300734210031662) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194637) (lf 6493920523659648335884) (lf 7584194637) (lf 7584194637))) (node (node (lf 5436219409) (lf 3506553) (lf 1153025968949411872) (lf 5436219409)) (node (lf 7583703081) (lf 112158239719452) (lf 7583703081) (lf 7583703081)) (node (lf 12396716465226405969936) (lf 9371972909123995729972) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9445818463007429755056) (lf 1153025967607234572) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14563877015) (lf 918828890909671468) (lf 891816092124102704) (lf 14563877015)) (node (lf 34638576050203) (lf 1294420) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832787659) (lf 7896134307331279798330) (lf 14832787659) (lf 14832787659)) (node (lf 14020088513050675347548) (lf 1153030365788028942) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 125906229502117) (lf 17046741118) (lf 140751985410136) (lf 125906229502117)) (node (lf 125907840311491) (lf 11543412780) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798918) (lf 1080989262411497556) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227927) (lf 140750106034196) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 6789122477532624715798) (lf 1138821)) (node (lf 1384489) (lf 1135019265209892940) (lf 8560226106682844512324) (lf 1384489)) (node (lf 127008023044291) (lf 1080958476085788716) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500754985) (lf 9372026978707803340900) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5033385995) (lf 3178841) (lf 127555966140442) (lf 5033385995)) (node (lf 8707709976289488486564) (lf 94563637493788) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 1026916380605972526) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211047) (lf 891789696731136012) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013723795) (lf 98964972404764) (lf 7674593222366639472676) (lf 12013723795)) (node (lf 12148170915) (lf 1135024762163740700) (lf 12148170915) (lf 12148170915)) (node (lf 1728659) (lf 138552156323916) (lf 1728659) (lf 1728659)) (node (lf 1859763) (lf 666610811921399822) (lf 1859763) (lf 1859763))) (node (node (lf 51129505521685) (lf 1080959577006932014) (lf 1153035865627951152) (lf 51129505521685)) (node (lf 138551150149804) (lf 963883580558852174) (lf 138551150149804) (lf 138551150149804)) (node (lf 1576329145188270158) (lf 1026932871938080844) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 140754603131118) (lf 972858889278275604) (lf 140754603131118) (lf 140754603131118)))) (node (node (node (lf 172037) (lf 3309873) (lf 1153022669743390742) (lf 172037)) (node (lf 12416524453) (lf 131950321729620) (lf 140750776680518) (lf 12416524453)) (node (lf 7047094345) (lf 8412526041208705155118) (lf 7047094345) (lf 7047094345)) (node (lf 1080992019110461640) (lf 124807187529760) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 774698310208405636) (lf 3539301) (lf 8117306070738196004896) (lf 774698310208405636)) (node (lf 91277957943850287122137102) (lf 927840484519739420) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232238784527) (lf 131953475846196) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040911023) (lf 1153009474932572172) (lf 16040911023) (lf 16040911023))) (node (node (lf 47830433718291) (lf 131950321729564) (lf 7674728330355460833316) (lf 47830433718291)) (node (lf 103916265447573) (lf 1144052852273938460) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641372183) (lf 17046683732) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547829) (lf 990869989521309710) (lf 16443547829) (lf 16443547829))) (node (node (lf 1318945) (lf 1135006071070359604) (lf 882806688343162936) (lf 1318945)) (node (lf 4228259873) (lf 117658348355670) (lf 4228259873) (lf 4228259873)) (node (lf 1153042465383121056) (lf 9298239989218691383372) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3547567) (lf 6789140490831622602772) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598023) (lf 3440961) (lf 1153049058022850582) (lf 598023)) (node (lf 11611234443) (lf 125352379449351) (lf 140753058463838) (lf 11611234443)) (node (lf 13758980291) (lf 7896044228741662457902) (lf 13758980291) (lf 13758980291)) (node (lf 1958125) (lf 639588114645499916) (lf 1958125) (lf 1958125))) (node (node (lf 7600842271574581174406) (lf 3359091) (lf 8117396142730743578656) (lf 7600842271574581174406)) (node (lf 8781442908838841073806) (lf 927843783054671900) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071971074416623758) (lf 927840487338524724) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 141303419347153) (lf 8117396131735627300876) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2214797335) (lf 131951999623280) (lf 8117540261217354580006) (lf 2214797335)) (node (lf 66524279119913) (lf 95668115800110) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777753) (lf 16107110512) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164312) (lf 7969822180245194080270) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1351717) (lf 15435874311) (lf 990899682778251332) (lf 1351717)) (node (lf 8338874188302428700867) (lf 783720898799976492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134705812644037) (lf 9298194954321929224270) (lf 134705812644037) (lf 134705812644037)) (node (lf 3244303) (lf 7010591491709087449108) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384581) (lf 3457357) (lf 103365904564250) (lf 1384581)) (node (lf 103915728511147) (lf 95668115193884) (lf 103915728511147) (lf 103915728511147)) (node (lf 59928820162573) (lf 927837188803641390) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315693613) (lf 7231790286609372577804) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940559) (lf 3375485) (lf 1153029267484344352) (lf 14026940559)) (node (lf 97318524526737) (lf 963883575726948380) (lf 97318524526737) (lf 97318524526737)) (node (lf 16174948559) (lf 113262180548666) (lf 16174948559) (lf 16174948559)) (node (lf 958515) (lf 882782499087351820) (lf 958515) (lf 958515))) (node (node (lf 12416458905) (lf 1080958477629521964) (lf 103365904941104) (lf 12416458905)) (node (lf 11585104751532957843482) (lf 16107421808) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14765670602) (lf 9371873833230728282170) (lf 14765670602) (lf 14765670602)) (node (lf 141304224522429) (lf 1153040261392826382) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8412526040113556504708) (lf 102263641767994) (lf 127555966140510) (lf 8412526040113556504708)) (node (lf 1026930679425286276) (lf 131952938975276) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407277777063) (lf 1144040757645852756) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162395) (lf 8117450179329202356244) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 548869) (lf 3522845) (lf 8117540251321749930004) (lf 548869)) (node (lf 88859811084653856798556166) (lf 102262634921991) (lf 1153035866567475262) (lf 88859811084653856798556166)) (node (lf 47834057990211) (lf 837764094328520748) (lf 47834057990211) (lf 47834057990211)) (node (lf 135805189808295) (lf 1144052852273938516) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1384601) (lf 3211601) (lf 855785088431357978) (lf 1384601)) (node (lf 103915728511141) (lf 10603888668) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947084) (lf 95665565368366) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980517101) (lf 8559955859918876213260) (lf 16980517101) (lf 16980517101))) (node (node (lf 14027071633) (lf 3506557) (lf 936836689732173856) (lf 14027071633)) (node (lf 132503030833297) (lf 117653516222492) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027432081) (lf 131953878499386) (lf 14027432081) (lf 14027432081)) (node (lf 811059) (lf 8117504218126684389388) (lf 811059) (lf 811059))) (node (node (lf 10404224881745549475850) (lf 11677319173) (lf 8560145030894435418160) (lf 10404224881745549475850)) (node (lf 104466222637226) (lf 102265185271866) (lf 104466222637226) (lf 104466222637226)) (node (lf 68725718556701) (lf 963872582892437562) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060608667254972) (lf 5903633724897170210836) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 1204359) (lf 3326247) (lf 8117306065240637866006) (lf 1204359)) (node (lf 3288670245) (lf 113258623828046) (lf 1153042464039993412) (lf 3288670245)) (node (lf 8486466157489772093574) (lf 9371972904725949218860) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500738601) (lf 1144046255204139120) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13624270987) (lf 3342685) (lf 990900775847247898) (lf 13624270987)) (node (lf 1433647) (lf 11677319196) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 9298194936729743179822) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449927759) (lf 1044912086343434252) (lf 7449927759) (lf 7449927759))) (node (node (lf 46731190542357) (lf 229383) (lf 7674638258362913259556) (lf 46731190542357)) (node (lf 31339638579221) (lf 1135032458745249820) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972254741) (lf 126457662455886) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131109) (lf 7010429358823966933006) (lf 8121131109) (lf 8121131109))) (node (node (lf 10478164982626875768844) (lf 1144009971790233646) (lf 140749300285488) (lf 10478164982626875768844)) (node (lf 69823216705583) (lf 1135020366399242318) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832771233) (lf 8855401037858544992332) (lf 14832771233) (lf 14832771233)) (node (lf 17249067261) (lf 6493974571253223391252) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1351813) (lf 3178809) (lf 140750106050582) (lf 1351813)) (node (lf 8560118009301034123428) (lf 138547391594580) (lf 8560280156475442823248) (lf 8560118009301034123428)) (node (lf 15638012103) (lf 113261375242286) (lf 15638012103) (lf 15638012103)) (node (lf 1080992018976014504) (lf 936845486160740400) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1171471) (lf 3309929) (lf 846773497706709024) (lf 1171471)) (node (lf 97318524477583) (lf 13690830876) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644899552838074382) (lf 837768492375031860) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722499121) (lf 8117315066942334484492) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 87421443301523) (lf 138547525812252) (lf 8560081975002093977638) (lf 87421443301523)) (node (lf 103915996881045) (lf 963864888861179948) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748119) (lf 138552827412566) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147479) (lf 1153009475066789902) (lf 8121147479) (lf 8121147479))) (node (node (lf 88521290481808) (lf 13825515598) (lf 1153035866164822072) (lf 88521290481808)) (node (lf 175925618933792) (lf 1135032461027147876) (lf 175925618933792) (lf 175925618933792)) (node (lf 1859779) (lf 1080977167783460942) (lf 1859779) (lf 1859779)) (node (lf 3260681) (lf 7010510426915794632724) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598033) (lf 3195205) (lf 936836688792256538) (lf 598033)) (node (lf 12550758539) (lf 1135033558861054054) (lf 12550758539) (lf 12550758539)) (node (lf 13893197963) (lf 7896125293534955274286) (lf 13893197963) (lf 13893197963)) (node (lf 1958059) (lf 7305550241306580729868) (lf 1958059) (lf 1958059))) (node (node (lf 3288473615) (lf 3539315) (lf 990895282852692000) (lf 3288473615)) (node (lf 3288719405) (lf 1135009369000722460) (lf 3288719405) (lf 3288719405)) (node (lf 62127843434513) (lf 98964100251700) (lf 62127843434513) (lf 62127843434513)) (node (lf 132506789224625) (lf 972880883000999948) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5972893717) (lf 139648581017726) (lf 7231952435987167510576) (lf 5972893717)) (node (lf 12416614568) (lf 98966650388532) (lf 12416614568) (lf 12416614568)) (node (lf 12691760790363645214744) (lf 139654889193596) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1040507) (lf 1153025967741452302) (lf 1040507) (lf 1040507))) (node (node (lf 99517145063587) (lf 1089656) (lf 140750777450566) (lf 99517145063587)) (node (lf 55530505183301) (lf 9371729710346070769708) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041039229124) (lf 1144027563506466894) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195157) (lf 8560117993903508357140) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155659) (lf 3277089) (lf 1153042460818767892) (lf 155659)) (node (lf 127005338443943) (lf 1026932874152804428) (lf 1153042463637340222) (lf 127005338443943)) (node (lf 98531217821732469624815622) (lf 918828890037256236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 1080981566367072342) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1138699) (lf 3375445) (lf 101161378447386) (lf 1138699)) (node (lf 130304812916909) (lf 131951999451164) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724082829) (lf 8486466139891008454702) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676941) (lf 1153003977374351372) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111379) (lf 3408255) (lf 1153040262600785952) (lf 1812111379)) (node (lf 1080961229026295952) (lf 8053751836) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8855378520966094717072) (lf 113263388508236) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007267) (lf 972854491634925580) (lf 2007267) (lf 2007267))) (node (node (lf 18143888236565) (lf 927837189676056622) (lf 1153029268558086192) (lf 18143888236565)) (node (lf 139100906021045) (lf 927853684028194892) (lf 139100906021045) (lf 139100906021045)) (node (lf 1810637) (lf 1144016568390189114) (lf 1810637) (lf 1810637)) (node (lf 14093884496544902529086) (lf 8117243013746342936596) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1335435) (lf 3391789) (lf 6789194535126662774806) (lf 1335435)) (node (lf 7046832169) (lf 1144027563506122757) (lf 8117504250012521594950) (lf 7046832169)) (node (lf 5436416071) (lf 1144008871808794668) (lf 5436416071) (lf 5436416071)) (node (lf 108807751488355205353373736) (lf 936826794463068174) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 42333143965709) (lf 3342687) (lf 140751984590874) (lf 42333143965709)) (node (lf 26941189316623) (lf 1026916379263352860) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898083468) (lf 1144009971320422446) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449731119) (lf 846764700271378444) (lf 7449731119) (lf 7449731119))) (node (node (lf 83418980840614172431630340) (lf 112159112134684) (lf 846777896021721124) (lf 83418980840614172431630340)) (node (lf 11363716796102272647188) (lf 1135033558256893980) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 102762974726248130400632852) (lf 139651802185806) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566549) (lf 6789077437138304417806) (lf 8389566549) (lf 8389566549))) (node (node (lf 105014031999119) (lf 98964972666932) (lf 1044938479991849016) (lf 105014031999119)) (node (lf 140200551768223) (lf 131951999451220) (lf 140200551768223) (lf 140200551768223)) (node (lf 17248755873) (lf 8486529206778466173004) (lf 17248755873) (lf 17248755873)) (node (lf 3162371) (lf 7674566191972782178324) (lf 3162371) (lf 3162371)))) (node (node (node (lf 319495) (lf 3391803) (lf 8560181045397803286550) (lf 319495)) (node (lf 3959808043) (lf 1080981567373705302) (lf 990910671586295896) (lf 3959808043)) (node (lf 14564335817) (lf 126455514972206) (lf 14564335817) (lf 14564335817)) (node (lf 892971) (lf 104460249186366) (lf 892971) (lf 892971))) (node (node (lf 113810124972175) (lf 3285391) (lf 792721501656055840) (lf 113810124972175)) (node (lf 131403519221903) (lf 15301640220) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858267791) (lf 7896125296833490157620) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510795824) (lf 7674638245168773726220) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 711652314142883974) (lf 98966650126341) (lf 1153022670817132582) (lf 711652314142883974)) (node (lf 9002857885867424759972) (lf 810743601041932334) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 15301804132) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783975) (lf 7674593210272011567118) (lf 17114783975) (lf 17114783975))) (node (node (lf 3422871587) (lf 14362001413) (lf 140749837156408) (lf 3422871587)) (node (lf 5033746499) (lf 1135039058096914544) (lf 5033746499) (lf 5033746499)) (node (lf 59930162274341) (lf 8486466157483194499150) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195149) (lf 846773496901402644) (lf 3195149) (lf 3195149)))) (node (node (node (lf 79791760605869320014184452) (lf 3162439) (lf 1044923081459761178) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 1144046255673950320) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 9298077843139431333934) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 666609712409772044) (lf 1941613) (lf 1941613))) (node (node (lf 5435957261) (lf 3424633) (lf 7674701306558673305632) (lf 5435957261)) (node (lf 3288703017) (lf 963882476215304220) (lf 3288703017) (lf 3288703017)) (node (lf 101553901283135817486237712) (lf 963869284357554228) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8892402629997261095088) (lf 7674701295563557027852) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10268893333) (lf 810742499852582956) (lf 8560118009296671146032) (lf 10268893333)) (node (lf 101716906541208) (lf 12483543098) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564384969) (lf 918836586618650682) (lf 14564384969) (lf 14564384969)) (node (lf 1711436586065756268) (lf 1153029266276384782) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 99517413531813) (lf 16912449543) (lf 140751448539216) (lf 99517413531813)) (node (lf 97926681079912863791333380) (lf 102266124582956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074083391570215076) (lf 117655797940308) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326229) (lf 990895282047385620) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 548883) (lf 3195173) (lf 828744798566563862) (lf 548883)) (node (lf 1035920284480454790) (lf 112158239719429) (lf 891820484667686980) (lf 1035920284480454790)) (node (lf 127008023060679) (lf 927836089292013612) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642343) (lf 8855473108646722584676) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812062219) (lf 3539285) (lf 118759872987162) (lf 1812062219)) (node (lf 130303739076749) (lf 11543085084) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 9371909855430677545006) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906480301) (lf 103363488464908) (lf 15906480301) (lf 15906480301))) (node (node (lf 10134659219) (lf 3539327) (lf 1044923081460269088) (lf 10134659219)) (node (lf 3959840803) (lf 1035945568885194780) (lf 3959840803) (lf 3959840803)) (node (lf 14430134467) (lf 126457528238156) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 1153042460281896972) (lf 2023635) (lf 2023635))) (node (node (lf 51129237069845) (lf 1026916379263352839) (lf 8117504237917893689392) (lf 51129237069845)) (node (lf 1135011022429913260) (lf 112160790216780) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 69825364418639) (lf 9298086866831360507980) (lf 69825364418639) (lf 69825364418639)) (node (lf 141304358953151) (lf 103364025335828) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1597603) (lf 3522861) (lf 7674674279463350894614) (lf 1597603)) (node (lf 12416524455) (lf 117656670355540) (lf 972886377472131142) (lf 12416524455)) (node (lf 5973286981) (lf 7600869301964008489006) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404841) (lf 124805307432986) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 81000834017446539126980612) (lf 3424613) (lf 17180639258) (lf 81000834017446539126980612)) (node (lf 91276186993368266130636814) (lf 1135002771930857500) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535523139599) (lf 12080283700) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175194287) (lf 8117288045344570212364) (lf 16175194287) (lf 16175194287))) (node (node (lf 98966046916740) (lf 5637373959) (lf 1153022670682914852) (lf 98966046916740)) (node (lf 103915996995749) (lf 1144046255204073500) (lf 103915996995749) (lf 103915996995749)) (node (lf 65427317923927) (lf 16107044948) (lf 65427317923927) (lf 65427317923927)) (node (lf 7852433461) (lf 747675606019424270) (lf 7852433461) (lf 7852433461))) (node (node (lf 104464343359630) (lf 98964099989509) (lf 8117423177522647384120) (lf 104464343359630)) (node (lf 139650795946142) (lf 1026938373388664918) (lf 139650795946142) (lf 139650795946142)) (node (lf 140752254075040) (lf 1035940072535146572) (lf 140752254075040) (lf 140752254075040)) (node (lf 3416479) (lf 8560009907512451268628) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1368199) (lf 3350935) (lf 8117540252421261557782) (lf 1368199)) (node (lf 11745468587) (lf 1080989263820882020) (lf 1153049062452035672) (lf 11745468587)) (node (lf 1663051) (lf 139649654702126) (lf 1663051) (lf 1663051)) (node (lf 811051) (lf 140752253116508) (lf 811051) (lf 811051))) (node (node (lf 6420178585566483398790) (lf 3457393) (lf 7010591498306157215776) (lf 6420178585566483398790)) (node (lf 131404458745999) (lf 16912449564) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071971074416656582) (lf 927840484922605620) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 141303419363505) (lf 7010591487311040937996) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 963857191810515078) (lf 10604306516) (lf 8117504232420335550502) (lf 963857191810515078)) (node (lf 9002857885867424645268) (lf 95668115505198) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108004270019068054) (lf 15436021862) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 66528440295513) (lf 8560081961807954444302) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 11476983971) (lf 15301640199) (lf 990896384243367998) (lf 11476983971)) (node (lf 13624729795) (lf 95669054717996) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076771388835266596) (lf 8486529207877977800782) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326221) (lf 792714904586289172) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1646727) (lf 3342663) (lf 855775192826560538) (lf 1646727)) (node (lf 11068532857727317475340) (lf 139646433427461) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388872717) (lf 8412643134799017001006) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194605) (lf 6789068428839538032652) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731956877) (lf 3539321) (lf 7674728328156437577760) (lf 9731956877)) (node (lf 7583703057) (lf 1135019264605519900) (lf 7583703057) (lf 7583703057)) (node (lf 14027448525) (lf 9372026952319524274228) (lf 14027448525) (lf 14027448525)) (node (lf 974965) (lf 7674728317161321299980) (lf 974965) (lf 974965))) (node (node (lf 10805780629) (lf 1026915281966759980) (lf 936852088397889584) (lf 10805780629)) (node (lf 32439015923739) (lf 14362591318) (lf 32439015923739) (lf 32439015923739)) (node (lf 14765670602) (lf 8412643141396086767674) (lf 14765670602) (lf 14765670602)) (node (lf 1711436585663037532) (lf 8117504219226196017166) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 6641602578041397330052) (lf 17046683655) (lf 120958896291932) (lf 6641602578041397330052)) (node (lf 125907840344261) (lf 117659287601196) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798886) (lf 125352379449428) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277079) (lf 7674701299961603538964) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 7305631311597431685142) (lf 1204357)) (node (lf 2751782949) (lf 1135019264605519879) (lf 1153035866970128452) (lf 2751782949)) (node (lf 127008023109831) (lf 1135001672419541036) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642341) (lf 1135032458745413732) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9597722763) (lf 3211609) (lf 17181409306) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 1026915279751708700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793800333) (lf 9298185929530488422446) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523751535) (lf 936825693675929612) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161207443) (lf 98959536390151) (lf 8117315080136474017828) (lf 14161207443)) (node (lf 12148170899) (lf 1144031961552699420) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369477) (lf 139651667968076) (lf 48933972369477) (lf 48933972369477)) (node (lf 1728691) (lf 5903624714399380570126) (lf 1728691) (lf 1728691))) (node (node (lf 51129505521677) (lf 1080959577141149742) (lf 8117540266714912718896) (lf 51129505521677)) (node (lf 1564735) (lf 1026933975342153806) (lf 1564735) (lf 1564735)) (node (lf 14832836817) (lf 1080976068271833164) (lf 14832836817) (lf 14832836817)) (node (lf 1153061708850118846) (lf 990873288056193044) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 303109) (lf 3375413) (lf 891816090379272214) (lf 303109)) (node (lf 15637749925) (lf 131950455947348) (lf 1153049061244076102) (lf 15637749925)) (node (lf 7047159881) (lf 810743598491795502) (lf 7047159881) (lf 7047159881)) (node (lf 1080992019110461608) (lf 936838889090973732) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 918813498284261508) (lf 3359079) (lf 8117315077937450762272) (lf 918813498284261508)) (node (lf 97318524510375) (lf 98961684070428) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232104501263) (lf 12080578612) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718415) (lf 6789140486433576091660) (lf 17114718415) (lf 17114718415))) (node (node (lf 1252013892092182534) (lf 8053293061) (lf 8117540260117842952228) (lf 1252013892092182534)) (node (lf 134702859493557) (lf 783720903766032428) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038939215151174) (lf 125358687682646) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 138554908639412) (lf 6493974567954688507918) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 2214830105) (lf 12483338298) (lf 1153029269094957112) (lf 2214830105)) (node (lf 3825606689) (lf 1135024764445753430) (lf 3825606689) (lf 3825606689)) (node (lf 827491) (lf 9372026965513663807564) (lf 827491) (lf 827491)) (node (lf 3383707) (lf 7231862348601457147924) (lf 3383707) (lf 3383707)))) (node (node (node (lf 139269) (lf 3473729) (lf 792721498568917018) (lf 139269)) (node (lf 11745452195) (lf 1135032459349426276) (lf 11745452195) (lf 11745452195)) (node (lf 1679563) (lf 8412553062806469427246) (lf 1679563) (lf 1679563)) (node (lf 1941707) (lf 5903597691702104670220) (lf 1941707) (lf 1941707))) (node (node (lf 7600842271574514024582) (lf 3391859) (lf 8560118000500578123808) (lf 7600842271574514024582)) (node (lf 8781505959783715651726) (lf 102260219002908) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071970524325265550) (lf 9298086853637220974644) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 141303419347121) (lf 828739303558807564) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3825410071) (lf 10604183557) (lf 1153042462026727462) (lf 3825410071)) (node (lf 8120639529) (lf 1135002774213197870) (lf 8120639529) (lf 8120639529)) (node (lf 66526426882133) (lf 138554572243056) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872496543863466164280) (lf 8117396132835138928654) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 55528894341157) (lf 15436144742) (lf 107764756758596) (lf 55528894341157)) (node (lf 1613893) (lf 7895990184446622285868) (lf 1613893) (lf 1613893)) (node (lf 134705812644005) (lf 9371981930616901648462) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260687) (lf 7674674278363839266836) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1646725) (lf 3490125) (lf 936845484885409818) (lf 1646725)) (node (lf 97318390292621) (lf 1294364) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132458639373) (lf 9298086850338686091310) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389501005) (lf 7674512144379207122956) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805715085) (lf 3391869) (lf 7674737335355692335136) (lf 10805715085)) (node (lf 132503030849709) (lf 1026933971449659420) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027448465) (lf 12482936890) (lf 14027448465) (lf 14027448465)) (node (lf 974947) (lf 8560172032700990390284) (lf 974947) (lf 974947))) (node (node (lf 14563942553) (lf 94566053412869) (lf 1044938479454978096) (lf 14563942553)) (node (lf 105016045559987) (lf 1294456) (lf 105016045559987) (lf 105016045559987)) (node (lf 1720522) (lf 1026922976333430842) (lf 1720522) (lf 1720522)) (node (lf 139104127525053) (lf 990869989656068110) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8412526040113757855876) (lf 1026922978548154426) (lf 17181409374) (lf 8412526040113757855876)) (node (lf 1026932878448541828) (lf 11543707692) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805324288199) (lf 1135039055815114836) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195163) (lf 882786897133862932) (lf 3195163) (lf 3195163)))))))
set_option maxRecDepth 524288 in
private def p37295 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c02382ff04ae0a7a418c7350b7e19f4173824b0ba609cc45b88f110614f3e41d88529073243441c53b3a76601ba9e6c2c305960e2a9e5c6b509fa1baa9e4c043008e1bb4333829e9cfb011402180491d0e173473e53c78d62182a9e2d1d1226e17348df53c3a52e21629e0c8d911714efe35285f48f8b23a43e2806e902722340e0885710254ef62798a6394c601ba9c9c06f272607829ddc8b711e2240a9dcc89d0fe323e43f853b782fa4e6a46fc90111be1c2a9d2c1c1274a1fd244fc89f0fcf23ec3f353b5886e15b29d9d39f0f854ec60868140a5a705d40a747cfa5a61f3a9d7c42509bd4eb6286808ca7334e646b353ab862a3302470c8f111c21c2a450c8e911414ea640487d991f21f629d3c8a1274b23a440653a38746342a9d0c887273f23ec3e7539d82fe4e6e082808ca7330e9c62a5397820e02329cac7cf11f61fca9c9c8170f851f1e03787c71145298e3e288e911112066474881894c32984531808ca723499c1e0538f830202329c6c2ff0d6e0b7a9c5c51507b210829c4c7170aed4dee2bd85790cca4dea991d3750afa19b428e851b04ba096401c47738d021dca97ec6c126452326126825103c1226e478889a8cb7196c36592fd11912156431885491872364461538785ce0aea9c2c65f0cba135c2d585549217242c426878f8ece1e3c3818378a707197c2bb5381a52e23f29bfc6cd05ca0b6a9bec57f26f71c5c3d245f98b8217e29bcc7490d4a1e329bbc0fb01b14dd6334871b0af94dce20485f4a6e318fc9b7c24106dd4db605883eb09114dae17383c4a6d3116c2525367889a02329b2c8090ffb23e43fe53638f8e01ba425c8ad10954d861d587a2a6bf180c32147bf8f7e20b29aec6890dd54d6e0c88274a6b31a7c3c648cd919a196a9abc6b30f394d563458465265d1e162c892850f094d4e3a8879ca6331c7c190832311ff4c642bf47b78f6e23fa9a8c4e30d9d4d3e130866ca69b0c8419193170cd94d2e13083ab0d821e9438c838aa693035426d534784c20eac3608383268b1c643d2529588d64a549a247938ece1e4a9a2c26707114d0e35987a2a6831d9434082e70ee60f1499fc8ff1202216a99ec6b525854cee1c593398e3e15e299bc3ad0f494cd60678308861b090c184430b861a020c18553338eca1dca998c66524dd156646886ce8aab156438b8554a65f1ad4336532d88ce118c01c476d8ece1db4995d2ed26531d9c3a486a50f1d4c9e22d92faa64b1cbc67347778e5e1dda991c3ab0f3d4c8611c82330bd14c7e3df88c90cb54c763ba931b8cb623f448688c8a63311ac2348038a62f118422e8038a62b0e4434a829ca6270b14187531185e61b32987c8c112214c363a585970f194c2e482887d91b221f2984c67709c64c1e22c80b1090d4c16366930391fe24044695301922a234297fc67725d61b3441c92fd921a234297dc69725854be627084daa5ef1a7c97ac7670f1d4bce2e187390d1a17a2978c0d504c20ea416f52ef8b861a4496152eda5be242a96ec76704964b72460c8f111814bae12582e905710da61b4865a8bf310242fc52e982020c3a96ec3a505ce1e5496e82b8a5cf22fc3df88fd25cb19cc971c7650edd4b86288853e8f1b1d9c3c652df921a23f241dc8d910754b7641d88d912254b6e10986bd042d212603788490f8f233c3e352d987a2108a2fec0570bfa0b2410a4357808e08cc0e881fa869b0d343898356a5af015c11a82c504254b563f392d391f6202a0c6c5150af1062e0c6800f03154b4608d81190e4101860328061012602ca967c31b07054ae63018447257118162e286050cd94b360e881f903ee1cf41a852cb83a207e2964c351069a1cf411f8642a58f01641eb845b08414b1611a823305394b0e12d866ca5831aec22d866c8003004c000852707d90a5e0218297093a030295cc05725714afe1d886c107694af612b86972577117c33652b9842e00dc21252b782fa071a95ac059088e0232959d11b0d92442a958c0bd017e1a5c14e52af81fe071a05ec0430179205e47d8816a557015c95552ad8466015c0e88216a5530b1495452ab842e008404652a980ae08d410c52a780260024000806f08161f04437c8f910dd1ee60ef87b8a54b1a3439c8782a547114404652a1a5421dd447e87bf109a23741bc86570e154a86325864f0e160de447088f110a14a7e08b81368f7316141f58733016216fc2eb88b70f7221ee418887b24ef49dc32c8488a53b1b0c26f529b8a2a49c42bf929988d2108a94bc90d10994a5638f857ea4c3099413391d3a4c215fa771d1d31dc611dc8ea52778d0649da949c767074e1ab4127879324f20df2948c1b5059606ca2f3c5c30bcd4a3e1c283870e264a363308788a5171fd447487dca513117c2be52878d26117c3c492858e2215f2430c24d06f91ef63de8860a5071dcc3278378a503145493fc4650aed49f6232857ea4f71cc4340876ea4f3243c427c901109d49de0588276a4eb0c541bc5273889a1912442c7d911f22212938c46524df14542bf48cb8ece1ab4125878f0cb6243c1b4c90111950d9e1b4808706cd49b6392867f0edd49ae395835b0ec149a617386ad074a0f043c7926790b22456486890a8f771eec48a52658afa1c7c1c452638a2a15da930c51b0a3a00e292fc3d7085118fe0408087062118f631e808b0c7d) (ReplayFast.packedGroup 6 0x512645888ea87ef1a3c1fb85e6a88f0984171544586b20d3aa11c68d2845510e3db88eca883116498e543f8b0e2b4aa1ec72f1a6d50ee27f85baa8731c9c30a875ea86f0914322543584c20e0aa19d2d1026950c623292b10e2e15fa9f8d3f1234d50be30a93af8cf64ebaa16c1f5069d4b7696e925ca8571a043ba54298f621f6aa13c141284b1fc43da54238e72179aa10c6930f01507e32f8780a83b13dc22d84d6a8371b049a954198d821e8aa0bc5d1282b14b444a88baa82719fc3ba540b849e1dd4a04d38106f94f9e07e80dca77f1afc9a953b78cca1e729d8c75126634cc43ce531d8eca093c98e53af87d617429b9c2430c894bfe07d80dca5d7092c46344d98cca136296ed1cf0eb64952966c3d108494ac635f879ca5431ebc3da529b8abe1d72941c5910f0149d6028940aa4d31d94950490d8eca4a0a480c053281123ee01293ae91f30ba497f48f1808e4b32477c043256123a63b3926891cf1d349b948e58d5a4b72471c059253523760ce93e691b31da493a48d7809a4ec2467c5c1277d233612093b6919300fc46448618ed221823b9c7650ee523160b98364917f1a8c9754139808604e2000c43700010df63b4837c8ba316fc2e8412b807a04aa2fac5c10be9078e01f81e283cb00fc0f241e1807e07821f7c04107dd0fb602083ec87e301041f840b7807602da059c03b016502d601d80b4828301340a04145809a05120a1c04d028504fe026813e825f00f409740c980960322066c04b0199032e02580ca840f013c1034209809e0822102c04f04090fce02083f28417013c105412d807a04b2206c0510819103e028840e88170144205441180a210423c8c7670f2117de2e085f6905f240441748b5920222d23e5c90d0f9522c648688be9133243444c401b919e006a435c8cf10d5208e46788229037233c40d47d3919e1f4a445c8cf11891f7e46787de90eb233c4454873919e21d23d9c8e90f6521a64748868904323a441047f591d21fd23f4c8e90fd1218e4748872908b218c422483790c620da403c863100d2256458889490ff22c443f480591622012463c8d9119922de46c88d6822b23c408a48af91e223ba420c8f1108122464788890915b23c445b485790ae22ba453c857114d21b642b886c914b215c452488d90ae223243bc85710ed219e45688c6907b22b441e4825915a209240ec8ad10391ec647d87b0905723ec43347ff91f61ffa12ac8f904a91ebe47c87ae903f23e440f470b91ce1c2a414c8e50e151f8e471870a8f9723743854255905209523e4c82b04a904563f1811480df1f2c03747c38f9201ba3e0c7c300dd1ed63e0806e80371ed400d47b38f66006a3d8c7b1003550461f5867b0e66122405582a303ba175a1bcc76906f10dee3b4837a8eeb1d943ba526d8eca49b23cac7670f29174e2df85d28bab16fc2ea45d78b7e175a3dcc6830f714a6602c9298a7fb01649fe53fb80a64fea280c68b0a010f762e383dca5a70154969537780a64dda9e3c5c5278d3cd627c8f34a7c71a249f1538b80b24e2a9c6c25727194d8636093608bfb08d42fe52db80ae4b6a990c5c326414b6602c92d8a62b096c98a52f18d864bc2986c6ab26194b2e11992caa57308e495c429782060a5a109c0570425085602b8214842f015c10b421b80ae086a212c059084910a602c842888470164211442180b21082213c059084d497e02c925e8433015c10c41f9808e07e2943c593250d030e02180c2817f010c05f41db8b92076a09bc045026d04ce022813281b7014c06d40df80a6037a307c5c50c1d4a7e022929e82a301540a8415380aa054a0abc05502ad055602a815481bb014c06e40d780a6035a06cc05301b1030602180c0818b010c0624135808a04d20a7c055029d503e02281388bd3170c2f445ed8b8617b2306c5c50c19182e2e2860a8c13171430441f7808e07da0ffc04703fd07ee02381fa83fb011c0fe43fb80920fea1fcc04907f10ffe02483fe87fb01241fe44018092100293dc76524f517ae2e185ea8bdf170c2f753ff80a64ffa9e8c68b27a11ebe3d7801aa81703d4a05540d81e203d486c540b885e4ef2a04c0d7014a501e053866ca80b01bc09587e70f85500e82e92570a724972a00cd5f05da3152615d1a923421d6c8b8488391060bb41798be4910732a41738c2a8a2f145c28c80388f7743b48d883bf230113163b386ab098a1e543dd8882a7ff03f426593faa7fb132494c53fb814e03629fcc05300ae0b729fbc45f0afd4fd633e81df04e54fce02c85548a030c1c28053f1a39e0efc88c53ef835a16ea9f6d08303223b4a9f5cfe9031e424a9d7c03108ce4eba9f4c46701a202a21eec44508960f729f3c18f03363a8a9f2c18106c93cd635a845b09b53c7e79a8e5f032a3c7a77dcffd214a065477d53e38d6a13e437845018d6a1404378484d922a22ca3b7c7650edd1efe3df884ca7c31cb433c92e29067236441953dfa2723fd419491b09c6f065471b53dda0be3e9c0ca8eaaa7b71ad427e84dca4cf499c1e147718eca1dc293ac24f24e94f6613e866ca7af3ee475e819520e14b7e35a84fd0de11dbe3b7890ba5be242a440c8d911014f569ea8eaf032a418a9eac18f03363a5a9e9c9090f7a0f02995c76526561dba2a2c5450e4120c60ef883086570c5419548b9865622e446c8842a7a3)) (q (ReplayFast.packedGroup 6 0x15c42dd561f8d664d4ab0ec75b0a59586e98f882c8fc7231c3f15619aa3a4bd2a1dc1c52875585e2e8848110fe22ea0ffc23f03fd58562268400ac271eaca3056118f564a0ab07c69f074655529e1d3c30781583617983c0ac1709341bc5609848a0db2af8c69f0e86187caf892f4a6d313dc9b4560788d20feaa22c91312224f0445785d30ebe0774a2255f5abea244ab02c673266616042c3858918ca580e22f857aac0319cc99948b5916a234aaa2d545122157fe30f85d32bfb57e43af55fb8c3e1742afcc8b511d953969e094e4abef245497a55f5916e1b32af9c9150f1952de34894b6abe34c0436555ef833255baa92c033005a0524a9255eda5a2575aa82c42508424b1ca8255eb823e047439055e9813e03dc05e80bf2ab2035caf3c45b0d86534aaf2c8770fc1578e07480b50fa2218c25d840aabc31af416d55df8a4e5776086812eabb7197433284a8895f12bc32f84a6abb3128c249866c902703cc40984ecab6f10b41e5812d2b6e0fb2aebc1770265575634885e8904f05cc11b836a840f17cc103841110ee209aae9c7f1027d176601d80ef0f69125e2ec849707f557462fd84d50845573e2ff854908495736330866b0955572e0be80f926cd57260cd812cab8f043c0c7812cab8b0d0409a55c38d0a190aae0c73d0bdd56fe43b87fa89bb149c1e583ec89b3136426e483d8d721e9217cc7c3107a0be2adec3a507423432a7acb7108b62dca91cc08729e9005609f80150409416682c9238ab771b041d787a2ab73197433284aaa9a71a5ca6950598a7a4162adbc86d0fdd5576087955cab6b21641e155b3903e0812ad8c18106d956be28a8552ab5b045c09953058ce64c12ad5c4330f8956a6045830eab4f19ccad2c73125c5568e32f866b0539568634a873b0f11567e247849d0cd95676114803f009a057c9b1559b82ce0434accc53b0281565e03180650eb60d8aacac45f0955564e26780daab2300c405f558f863e0daaac6c10d0259562e096950711ad562627f8420ab0f08fc01992d1069656162ef81faab0708cc10955818bc2191aabfc12b001e02caabec54b02a555ee2f083fcaaf312541fc5577821e065409655758fbe22aaab9c7530aad55c60e58208aadf024406580b52adb4e7c3ed556ba9f202d2ab4c12b2a0e0502ab3c32902561fac3e9881b016a00440f2556587a20fe2066c0910199558e088818902821fd440055618bba0ff2aafc7f9104a082aaaec0930166556e0c487fd0f99556604f80f701b11e3e48a92970f1d555e42d8859109e24543c755558ed2554c463885312261e3aaa9c6ff0e0e554697a954fa4f20de2aa6c0a1020602fa982d3050ee9552e0ae953b02221f743fa8140aa93072c0f282090b9617c4321536780924d9a00bd36300de1fdc43b8141002e102aaa3c3b301aa0ed2aa2c8af0ebd550e32492f48f971f2c4755541a7761742a9fc0e701ca4322a9ec179067a0dbaa9dc097019554e607980e91e7d13c601e8041007e3efa275c4eb00ce13c2a9bc6ad049e1dbaa9ac6b509b554ce0bc8354aa631494096552f8112022c1b6552181065482a96c5150aad54ae0b9836caa531a0439792e299d333a467c87371c0933a6394872b19d1549e42b87faaa4b145c2ab55238e321c7c2ab552181020db2a8fc24f05754b3622092ccaa3b22bc488551b83960782a8cc25b071a0c6c1c4551782f6503aa8ac25b070d544e3898388a5d71164975551186460e22a87d2ed0ee1543607f80c4aa1705c40aa550981f20372a83c7e70fe5541635d866caa071ab43ca47838e760e3c18d87830cc20e22a80c129065953fe1159362a9fb1c943b8542b8e5e50aaa7dc67b0bad53e63e987eaa9ef0c541bd54f581020c3aa79c261071553c63a18790a9df080415e53a1a74202daa76c67f266553ae333838aa9d31d0ca6554e7810204caa72c1dd0ba5538e35d8753083e1822a70c4530c8d537e0ef87350ba553763568792a9b71cbc3b854d98e761e0aa6bc2570541535612b82dea9a7095c3364c0d8cfe3032a68c6c107561e922ebc3eb0bad533e2e583eea99b4cb4336542d8e7a50b2a65c77525da1e42a64c7530e41531e22d94798d7651e2a62c68f29871cf42f354c18e6250aaa5fc09f007152f6398872f19c915062af8540a977157c29654b982de053aa5bc1f50bd130363408c0ca96b0c6c1c252eb8d5e4baaa59c6110c1552c63988770a95f1f2c47e54ad8f8a1f72a55c66b054152a60ba8154a94f1a3c0fc54a5908a1c2aa51c6110bd1528617383c0a93f05f41b6549d86360d42a4dc7510f495266232857aa92f0a54336549582e2053aa28c51128a1524e3f387c0a92307d4a47c6910bdd523634783fca9170e3c3c454898d8619b2a43c5110a59521612d8382a9070c6c3904327912222bc470852f064e1d82531ca6309dd520633c872d0ee951fe12d92cea8fb028405e547b87d63532a3cc41f09ad51de1ea83f8a8eb1d3c35c879ca8e71a04971547190c62222a37c61108061822a36d1c10a7640f2a35c6110aba1d72a34d2ed25c507560ea81f6a8cf2254483546587a21082a31d2e327020deaa30c5952841517e35c874f088a51762298608a8b708e4109545982f20d92a2bc33502695156332857ea8a70fb4436806ea8a3157c29f544f8d1a1ce43c0544d8e4e1742a25c8e70eba) (q (ReplayFast.packedGroup 6 0xabc064569b807a5a6ab72c03d02ce10ecb4d56e3835257a2b70c3cb0be61032b6fc0f701794e8602180ff011913be21a80e908ee02449d084eeadbb132c268866cadb71afc3d256d987422362b6bc3af04255b5639292e2ada70e8c126878eab430e4cad044d587aa0ffa269c68527950b3e26984d50cd90b0e16182cf0cd95b4608781970a5656dab67c42b010a219426e846d017d09e60878329025509be13780b684e309c43278278ab031134ac053a7833a14940e093a70acd5b362ef8356ad93072c412881d2d915b2e0e5804f0f821f0c40b88252d9307841738204ad8f013c21985f30f86209410454ff807e0584026843f29fd5b160ae8111274a04fab61c10f032e5b060b385252d7f292c09656bd8062036ab5dc17b02655ae610f81cb03c95ade122823d0bd15ad60ad810d032e562ab59d50702595ac64399363000e102ab57c0a50586036ab56c19d25ab070496a812cad570d141b752a382124a8aa67c02f01b51906228850f0c8211b4a6756a9808210dc9b15579889255e2b53c09701915a961a28f8094fb2a5454083a714f95a8e14e82a3020202fab50c71b24f9552e072954a9be7185c6f9569f82b6043409f4db78c2636dab4ec6e50c795a6e9b187eb02593d9e7b386950e1e5a662c88788ad2f011c02182a2ad2b03acb49c0930165392e72583bf1c8956b60b795acad230ebc3d2568f810e07bca0749b1879626c2b46c49b017d54ce1b3953306d94e4e0e59392aaff1f9cabf568b804a01c405f568984820db2b43d4b702655a1604f80daad070d541b35681aa4a0232b3fc7f7028159f6041808106dd57c6044808b06dd4a0e33895f09ecf1c3c34a8f67250537ee0bb940e9bef37dc3098dfaacf7058429c9679828259de9dc8566936314d44d856758c2e187c590566f81c64d8aabec19101d6024c05987cf8f9e0702a5bc02d017d51c60ae8140a82f21ac3fb539b817e00b409a535f8cf60faca0b4921923a248404652d788920fea95ccb251666184c5964f8182f2503a7bec90f109e0dea7b3c77d26e93d46334871b0afd3d2e39c878894bb1a7c3a192f494771cf4a5b49bb888e2972005c04d00163cca3e3c7c70acd26c621d84b908162466a3884ec904f197433082de8bcb10c41e58527081e15a443988a286970d5cb35814f8d22179a02ec1752af9016e0ba854b0c0d002e0a780511eea24642a58f7d14760d2c796800b1ede0f44522873d0bba17947c2400b86963cb40288f751232152c7be8533009e3d44293800b136226ec2e583571e960ca44138f608017149c299800b00b601741928e31825e292e3f788a50acd0d2e51d80511eea24642a58f7d029e013c7a8929f06960d1439e8f4b1ec229147b78a4b1f0a297611c935e94971d6c2e68a5c948b0f441fe4a3b80a23dd448c854b1efa14cc0278f510116105c223844308824ab410b8f851ede3d2c01985cd1376149c79695d70b7526ee006805b00ba159c1f8886b114524660278f5100a23dd495c8f8512323df44dd8089011611040a98f6f022e3cb42938a450eb60db47b049bb92323df40288f75009e3d4495c8f851376054c0b8816f02e63cb47b0875b148a149c2928f6f1f020f441fc84950b7526ee0a78035022e3cb42f2873d07fa3dbc2938a4514761d6c2e68f6106863d2a2f2c14f009e3d444138f610eb629144dd852706523dbc7a585e507f924660288f7502ea181e2228572829f013c7a880511eea38c40a781750a9611140a980352bd6181c212454f8c0e085a1ecc46509b5053e1ec8f4702e23df40278f5100a23dd402a8e310a9e180c3038f852bd6054c0a7841703563d9c525949f1ec20ee43ad8f5912324e6a2a7c04f1ea201447ba8e3125ae00d4019811d042e153c0458424a5af05c40278f5100a23dd47188153029e153c0d581d91ece085c525c235046e3d641dc8f6087b301447ba8e312cea153c52580511eea38c4b3a804f1ea2181c39083d92bd6153c0de966f02a63d8404483bf25ae10842dd8f59042213f491c454f8a9e15443905675809e3d44b3a81d925ae54ac7b052d7877e0eec7ac92d71ecd59d611a82371eb20efc7b05673901659c63f3812aacdf05cc4138153063e047c3904a4b9efa013c7a880511eea4b347b792ad25723d2c2f68f850b9a28ec525855f14b959b608b816f02a559ae0e881f6acd3040405e5667864209941c1545b8c1e516c30456658bde08fc2f355fb8d2e0a8a370c7272bf51b6637086d90cd9598e02a80530375597e98c965eacc3117c2c7857aacbf0e2c930c66b24c1585e1f59616acbb05f41b755f3abe623aab2dc03303f559663ef88028deb1a1c1c794d88de71bd432e86f2acaf1a2428286ea91cf1704473565582e20542b29c6bf266d5946a3993032621593e3ba94430eb959362fa875d080615742a9564b8066084ab24d0c921de0ee486c544b8d42170430b944aac8f05cc0aa48b1916223f2b22c905116e1b2aa34d46925e9590e20f87530aa5590630b86caac7f49bc335838aac7b51a43c6563b8c3e1d72960c5c5258158e622f926eac6f119426b56358c261a74988563384760c22afcd5f90eb958c63ae962fa89217d2b16d2f50caa0de2b15c841115e238419685210ec158a63af9627915e2352b12c2f304e50cae1ad832aa62319dc98856238c621ac437556218386) (ReplayFast.packedGroup 6 0x13bc8ba8a4b22e63f3c01991792eba177c0fb97650bb6172c293844702b6013401e8069021600b401a8e452ece0fcc432882b0fe21f04ac98283017e54142998140ab273b2c15080ef01c6095c8bb95931ea55d9e016846d017e3b2c23f847722f645dc2d29180aecb056c026803d00d25d8e08580e12ec3574c3da575f81024e840838ecb08ee45da2efd75d0bbe172c7e784ef22ea292c8b9852702b6013401e8069005a007c192831f03ea577c1a887eb10d64d8c1f980e108da4ad4060817d1d9603ac863575d949645cc7e7815b021600cc0fd83252bbe1f943f8975baea20502bacc0ef22ed5d5e0ad810b00660f2c293974d2bbe0c940fd85cb07e25bf4432574d82161f94b7ec7f12b3113be32084eea82f14cc2b94641885a292c8b944ef9f9e056c01e84ef22f2292c8b986410a7a45f2320c3cb08a60134034810b004e007c0a0974d0fe61fdc2f8882b10e64d8c20580e1096202340bf90c701e645dc32086e32301292e01a957a89df00cc01a84ef0bcb55ec8b944efab361fcc3f3815b0bca577c2e5832503f50cce0ad804d00d200b4228844d22ee45cc2ec96cf1d9501a6019821d00da13bc818833322c608a4118912322fe01a42238453089a45d48bc9173282e3f3c525832503f6172c2f254178666458c118917f0452448c1119145043a00cc722941680d30ccc8b1823122fe08a48918223228a08740198e4500d2505eb7e958680d30ccc8b18223228a08740198069042d179629383cb2b36505c1f84069806a0ccc8b18229224608c48bf957b22e63f3c111914509de40c403485f10c0645d4bab9179149614ec1ae85e4aeaf00d419991630452448c118917f2af645cc11191450c0645d41e585f11f9e13bc81880652eae15cc0bf90c720fa5b160c796c4aeaf13bc818806d00d2042c299974d881e21dc3fd8140adf705fc9d053a78506576405f4345864a0d9a199c4ef2062087401a833322ea0d9c192831f274e0d147e7974d06aa55ecb7d574d868a3f3c9d38367064a0ccc8ba84ef2062087401a974caeab17c410b574d8e7a5d1cb7dd17314965d621a2d3a706ce0c7c10e80331c8a046c1a296fb0e424514b7ec601042d292e29d806d00d2577c2938a4aa74f0d9c199917509de40c410e8033006a45fcbaa822b044a448c8a28341042e3f3c2f887532dfa07e4ba69179274e1a2c34b97572eb54e9e199917506ce0c94019917f0456448c10e8225228a084c96d83411f9e5bf40fc974d22f2095c150949f218e13bc818853b00da01a4032810b006a3914acc93a70fe645ec3f395d92bbe5d6e1ff9172adfb00cc1999755043a45fc1129145042e1d4c2f8836709de08ac89183411f9e1c348ba90312dfa45cc2f386852eae5d66ad89178aeaf01a429d85e50a4e18ac6f656fda2fe08ac891836703ea08741b68033066608748bf8225228a085c2f8836709de08ac89183411f9e0c948ba903100da01a4032810b006a0224040818102fa0fe48bc90c708da14ecbab8ecb033604ac3f287eb10de1f4cb7e840eaeaf00b405e5755843a45fc1129145042e4b6c304454f8c06085a199c06900ca087408583330a9e3f3ca4f8367218e0c9483e818f2ce759cc0e05753a0625d4629c917c8a9f08740198e4502f24b441b596fb0a9e4512199c33306cd5d3e109914486671c443868e4506661cf4891821f045645144dd917eae9b0874ad8574b893e3b2cba4c1952e495d1e22683fcae8b0654765974381fe5d0624f80beae7f5cdc765573d83025cd6229857289df13bcb9a573b804e007c2249396ae6f11b4b38c0ff017d13be08b8fcf20fa08740198035044608a41189145224645fc10b860322ea55ec8b984ef02ea05c48bc90c7031e23c4b3844ef846245fc10e80330446451410b860322ea00d411491231c8a1804af596cd2af645cc1e583250be2045c7e7806d00d2042c27791790a4e04bc3f2886f081e23c629a917c89df00d41149123046245fc722821d0066088c8a282170c0257acabd91730bbe0d6408b811d11e209ac30191751f9e41f4229857309de5cdcb9cc18f218d5cde29996712e6b5cd48b15671822e3f3c0368069043a042c0198e45044608a41189145224645fc10b86030c0217c48ba95eb07965b3420783252ce221c2277c027003e023432393a101f2041c3628ecb1ea645dc25d84eeae6b05cc10e836cae6703fc05e5731817e3b2ab97c11f006657ac1999584ae5b085c8a2572b8a4e5ca61fc9172aaeb0f4422083f88b3703a425e80cb2aea166ab93c0ef08ee02d2b92c09301695ab60b196acae471d44b6d5721885e102ab8fc15d274a0502b8ec24501195c6e42587f8ae3345dc2678f52ae2f038c23b84bd2add5c56225808cae27024407180caae231114210570fabd23d4ab56c10d2d595c3604f80f7017d5c2e29e840aae1316ac8c05707aab20ea4b42528b847e4ad24b4d28b2a75259e4b4896701195c1635f87a2ae0716bc8c057018a7a5ad2b7fc24506dd5bf600980b4adf7088c10f91630682448aad5c0512b555be600f802701190d0e968813286670d0c1998720adef10bc25c84ecaaff4e7cabf56f5893e0fe2a29c0510796514ab79c135066a0d1439056f18d76182aae3c1632b8d5bbe05080a30cd95bb62f083faadd712f4065557b889a55eab35c2332cd55ba625d80caadcf)))) (q (q (ReplayFast.packedGroup 6 0x4e9446b90310a9641f48ba8097085e52b4b7449bb82ea060481891630652042c2f2c12b2ba61f9226ec509015a3f3c034810b006a177409687e50fd6207c43592c908da17948b9843709ba0fcc1f691750b96006422389bb0c8645142f88208a5933f3c05686410a1200d42ee94b700d2042c07081032dca45da2f2c10b006a177409687ef114a19040348027093245dcb72843b01c203cc2b39367218e05c4ba945dd8a4e14948b9917b089a5bd2284cfcf015a190476585e52592559c8bc81672bc6042c09687eb0e1a01a401a85092ad6563cb4d96e52d5210c48bb917322ea1774210864709f20feaac7d6f922f203ac07780e3218e45dc7a981712b1e5c3c8ba55e380d2042c21584512eb25a6aab5cecb0bca02b47e792c92ace45e43868027003e5a04284c10b02ce04b43f5864100d200d407096e52d5245dc8b985dd0c8e14241fd5567821600d4229956122e6559c818815b025a1f943f8815b2ec9559e229864100d2042c013801f02ea023407095672d3610b402d9174aacf41f4049801f08a6009c0ba808d00d6058c0b290c722c65d74baf80f92e7a45dc7a985330a9645d41e595e2a5933f3c722956702b6059c0b2903122f2458c96495eaaacf3b2c2f280ad1f9e042c013801f006a04b4ab380e101d603bc07190c722ee3d4c228975d011a45e40b8970f22ea133cab5958eae1f40c43f287f12b35563e013801f006a133ca928420aacf3b2c2f280ad02163f3c3208069006a5a6c215956708da563c21b9728ab1f3f3c0568ecb0bca559c2368641021601a4b4d842b025a1f943f8803522f25ca421580351c8a10b48ba95cf2bd65d9481843e788da10ac2e583e707f645caab3c10b025a1fac3e99566aad717fc21145e58c8202b47e7803d00d200d42f2917902ce149c292917322f611341fc846d092a45dc077843b0f824e7cab3c0b5012641f22f2c0ad09de448c7e7803508a617948bd852b22e655841fe83f90b9611b422980ad09de448c7e7806902163914b87903102b655ac0bf8181218e458c0759566aad73f3c72284532e1e40c40ad846d015a13bc891802d004e007c01996f90ae6038428b850722ee5cbc390958f20fa458c049956b04f15cbe2998fcf2062056c026803d00d215248ba917d085e12e400b570f82ea5beeaf5965d8a9a15ca2f2c453006a39142f2903102ea15cc2d1805b0a9a167c86391752bd645f48bb81632ac212e4217917308ee204a2f2c15b0216179409583250652458c0c096fe8bcb5d9c3f240ad9f9e02b42f2965d1d96065483e565d805a009c07f80bf2b1245e4293852522e6127c8bd558988a65beaaa6c10309365534477454f8a4e5cac24f9172815b3f3c05685e48667063c83e40ad9f9e0ccc525903109de448cac48ecb034245ec05696f90a9e57262d191788a9f041c8bb80e102b6013401e8069021610ec9b187eb025e0a9619283292cba458a056cfcf09de0ccc52590312b123b2c0d0917b02b60134891803d00d2042c019817f02fa45e48b18329025e1fac40d80ad2a364514ba6854f22e902b603480ad26c610ec2d3917685370a6c33082a4ab13056c8918069021600b40138033274203fc05e817d11de09ac8b18257065204bc3f5881b2a365d3a525c02720fa063c0ca90c71d9605c49d04333810a10ac223845108a611348ba917722f245cc0b383332062177c2f2d73920f90cce229917902ce111c8ba842b02165bf419945df807a01a40168e4520fa065476596e3017e3d4c236970e89df3f3c01e8069005a009c72284ef206241f42ef85e5218e05c4ac495c9149606540cb8ecb22f64e8407f96e3017e126cba284471ea611b48bb917322ea5c3e0749452ab9300d4abd91730a4e14acadbd1792b27168c8bd4a4b9f9e13bc81895890c82179486381710bbe01a4085802d004e007c525969b22e6038404692b508a245d48bb95b701de11b4b9855899c8a059c0b2917922c65cbc964c54d2e79190601995888bcb00d42f28fcf09de40c483e818f02c6177c034810b004e007c0198e450c824b248bb8451011a05d40a391790a4e5624b4d80eb01ca5c3c765558980a2013c8ba854f22894b26277903120fa3f3c079958522f205d422992c8ab0b03cc0c7816302165612320cfcf20fa063c0b185df0216021404080e10c8245dc96491792b0b149c96a52c99f9e058c27790311c8a177c08e8fcf007a01a4019805b0ae645d4299854d00a257acb97917d0f6a561496484b910de17c4208464181c241f40c7816300d2042c07e8f5300965a6c293852b22f2167c8bd45df89de40c401a842b0c8245d45259173086e10d48bc917702ea152cac496f889df3f3c034810b005a00d40ad84ef22ea111c52591730bbe10dc21a917922ee5d7486395c92eca1fe441295931ea6133c21180db0be2180c153820b2289564e0ad843722f2042c21a9177088e5d7486395c92eca1fdc3ef80672b2612c4a9d907cab27007c95a8447006a564aae4c43522ee019c0ad80fd02063d4c765819b01225724bb1c80b038157260cd8067273e1f9c05a83e52b915d760bf81072df1177e27791751f9e056c026803d00d2177cbb1975caed31ed4bb3c7f12ec95d760ad804d007a01a400f8035256a5d943fb975d26c55d96085813eaebb05fc863844701e603948bb8f53099e564e2b884208bbf) (ReplayFast.packedGroup 6 0x246c2849175054a41f4056917f019e45e421f84dd1f9e00b4019844922e60f2cb948ecb2d9e21bcb979737adc2103ab97c0cf22f21424b96c8f122e95ca607080eb01c655dc8638f530fca06a406c886f096223c4205491b9c8a45dc07980ef01d2431c76596e31ea5142607082a5019e45e47e7802d006a571c48d8149029a5be4221841322ee036428455c78a4e14948b9917b088255d42a78495276b5d64765491b854a41f426e8fcf021639149da812d2b8e55dc52590c71d965b8c221891aae1f03a48bb53b581c20a94056917f019e45e421f84dd004e007c3f788a5276a45cc220808d02e6458cac4c75b0ad94ed683e80cf22f23f3c01a93b5218e561407291771ea6559e22184cf08414ed63f788a50fd621ac43a82a501c202b48bf80cf22f210fc26e802d02e25be4221917701de03a47658f53276a5cdc0d4955907e612c430f84ea854b02b48bf80cf22f213747e7810b20620a94ab391730a4e5d4409687ef114a10fc2b35567854a40c4056917f019e45e426e8fcf02165d44ab390c72b1610fcb949751009a5c3cac45729aea2013401e8069021611248bb80f3284d5c3e292917b087e00f403480352e56153c23684951d9645dc07585d92b564d8c43787d11112228c05a84f50ad6004c30b840eab1314948bd843f2ea2013401e8069021600d48ba84410a9e3b2c075958926c6458c3f5834502555a0623684ecaacf0a94056917f019e45e421f84dd1f9e042c01680272d0245d422095671d9603fcba093a122f605f429291630eb6227aab3d68122ea11041529031009a02b48bf80cf22f210fc26e8fcf007a01a408580352b12458c0be96f901c203e43e0969b1ea64e7cab35589a2ea110421f8069021600d43ad889f2e56562429291772e1312548bd5589809a562244fc12d113e15a2b40c2a520620134056917f019e45e421f84dd1f9e01a4085802d006a5a04acd87f30fe21f9c096852522f65d0476585d922ee112424a972aadcb00b4af156e18be217ccb965681887e00f4034810b006a021407080ff01f256acb4d8ecb1ea61f44ab3d72b01224b2623680b4854b40c402680ad22fe033c8bc843f09ba3f3c01e806900664b248ba853b0666431c15291732ace038407f80f9020e56ac3da8ecb1ea645dc3ee886f0976033420882a70be65d3a152c0cf22f202b48bf843f09ba3f3cbab974d22460a94aef55679f9e00b4ab391772bc63b2c0d0965d8b4e45eaaf1c499017d559e056917f019e45e426e95671f9d5626ac485d8aacf013421f8069005a2274292917b2e823b2cab385d8a59340c4056917f019e45e421f84dd1f9e4b2422091730a4e5d4444e558f87e60c942e585cd03f6448a44ec567113a559e3f888d6a59340c402680ad22fe033c8bc843f09ba3f3c01e8069004e007c96485330666431c8be95670ff21fdc3fd884b26c62294070808d02fa458cacb875b025215a2ac4c7f102814b2681892c922fa559e067917909ba042c29c8140a59300d4210804d015a45fc0679179087e13747e7803d00d200b4013801f0fee1fec9b188a501c202348be85392ace45dc96484cf218e3d4c0be80e322c63b2c3ad80bf0ad2126c292917aaacf10fc07990c70ad605f43ad9162923745dc284c0e91ea50b56085975a819f1374056917f1f9e00f4034810b0a12431c16a9175088a5c248bb80f3087a033c5259031009a5d82067c0ad22fe5c248bb843d0a12431c07982d522ea111426e8fcf007a01a401a891b084212c4ab3903102ea41f4b7c80cf2ad73d4c02594ad2a75559e01e806901e6559a48dc0f30a96559c81840cfa18e03cc7e7803d00d2033c48d93b2aacf01349d9d36310ef203c0e042d589ba02b48bf8fcf007a01a443b9177089e0b54818817520fa5be407080fd2b563d4c3ee953b123312fc8be42d5805a3f3c28490c710ee45dc964844f09ba02b48bf80690216009c00f80331c8a4ecc07080eb01ca0234765813f1ea606043fc87f322c620943f3812b064a0ca4891829703ee0a0cb6e9685054e559c16a8918aacf113cacf850f0b561bb29d9cfcf015a45fc219805109ba00f49d2c0692ed14b260cd819d1d9645ec4ddc1032d1924668a285f3041521de03480ad22fe13747e7803d0a12431c07995ab101a41f40c781c08a1345f448c91750a1240c4056917f0c8245dc21e817f09ba3f3c29e84b91376112c8b983cb081621dc3fd88d6937712e429e804d00d2009c00f93a1011a3b2c07080f90bb24a9c7a987d92dd124662849031009a02b48bf864122ee10f40bf84dd00d2009c00f84452742023476580e101f217647a987d901225bac8be4509823e168c2bc44ef80a241f421e803d00d213bc7658195012603bc9d9972689df41f401697372da2564a26ecfcf02b201ac0b1815b02ce0594863903122f2458c83e84dd1d960654049850922e6016c8ba83cb09de45dc320c44f2eb9142601a8e4508965974af583fd0e7a0daa277c4772e4e1f4443483ed0a56564a26ecfcf02ce45e40b190c700c601ac0ac80ad22fe00b4013803327421114225844f22ea45cc8bb84dd2e6e24641e596e1081a5d548a244dd897245f2056cfcf004e1424056816302ce431cac49178815b142432080ad09de448c7e7803d00d2009c00f84dd22f2114cac490c7137602342b980e101ee040c2998f5322ee)) (q (ReplayFast.packedGroup 6 0x3f3c765917b0232046c32080bf22e6126c020917701e60022056c10b28e21fdc0ae804d000e020c034802d006a03941f8818f0322064c7e78ecb22f6046408d8641017e45cc24d804122ee00260579362800f02b4863800920fa001c8bb82a522f214240818ecb032205ec16a81471ea6045c818941707e3025c0ae9562854b0b5405690c7028e3d4c072800722ee002408b903102ba41f40268069021600d4152917507e245ecabc9173008210dcb5487b50fee1f6426e48c5896210821f8c0e502ba042c01a819303825c7c40485330fb21084258953a854b02b486381471ea6039400391770012045c818815d009a01a4085959908621fdc9b196a9007645cc765810305490b5605690c7028e3d4c072800722ee002408b903102ba0134034810b0886113c224917522f245ccacc96a90fed051e00391770012391407e82a522e614248bc83f11d960b543f9882b118a45d41e5970d086e11b424d814707d9231607e802d006a110c267970d08465a1424786bd29a602f216ac009000e45dc07e850922f2045c81880ad218e057416a43f18012045c81880ad218e057483e80eb03220fc40e04509804e007c0bd844f01190fc615291730082002408b9031015a431c0ae804d00d2203440787c52d5210ac8bc817b2df10a9600391770012045c81880ad218e057483e802d006a55e4224917b03260fe4af1846d1d9603ac2844007815a431c0048117206241f408d811900d2042c016803501e602bc1528ecb118a01048b9800701ee0fc48bc86412ea25c7a320c1932e8245ea1f8c027003e05ecb8a4007918a001c320917f006a002408c811b015e02b486380f320fa00cc7a983f122ea1f3c25d87dd10c65b8420643f1918a01048b9803508820fe4462804122e611040858069001241f408b9031015a431c01a8119023602bc1528ecb01e60574236849f22f6064c40983f12e3d231601a80090232046c05780ad218e03cc08b903102ba01349d24865888a02323e7c0972dd1190601a80090232046c05780ad218e03cc08b903102ba013403487cf0c821ed23e7c035008200fc8b9957b224519060858009022e40c405690c702ba574a057c42b087a10bc8bf80af22e90a960c88093007603cc0ae804d0f6a1ff40c440af9c8a10d421d91730c8245e2056c0090236046401380351c8a05dc0569177015e5be49d08ecb054a10f421a843b085e45fc8b9917922ea1906ab095cf0e410a9683e8117206203e47a98093007603840268069054a45d425d96e902e61f748bd87c502c25722152d07d022e40c401d804d00d2042c01a82a522f205843da87d90fe21376a9d814107e312c42998420854b41f48be84bd2b2605ce23d95ee815f02bc067d70322f102be2158009022e40c40579175088245ccba880ce828f148c8bd40cf822e40c40b0810b02821fec45285670a4645ec2d49180815f002408b903102c202b48bb810b2dfa02bc8b98117206205842158085009a046c034802d0bb23b2cba08578815f0f2c08b90310a760584085917d09725664adf9720815b00240bb8117206201340348027003e1904083973b22f202348b9816108561144221804122fe45d429d83cb015e21943da80ad0a465972057c03310de5cda056c009005a00cc1f683f108da172c2e6912303f60d048b180bf0eb63b2c0578b0e801301a4085802d004e007c7e7803d015a45fc26e80cf22f210fc152907d02e6051c0b8800922ee041cb9d808d22e6110c293917500a2514cb4d846d032a5cc2004c2a5028e05c406791791f9e002429391730f9e014402591751ea6110407c96f88f9f00b47e7907d028e033c8bc80090a4e45cc292917b2e8a05cc056917f087e137401e8069006a1f049cf87cf010a03fcb958ecb08da5c923e7cfcf021600b4152907d028e033c8bc80090a4e45cc292917b2e8a1374056917f087e01a40b9803d26c61fac09583250f824e7c01997411d96024c059826b03ee448c19488c522c500260a38173054a41f4056917f019e45e421f84dd1f9e00f4034810b005a00cc7228009149606540cb80851d9645ecb3896e32e8211b47a9917300964d8c3e087eb1056563c0974009854a051c0b88173015a45fc0679179087e13747e78069021600b4013801f2d3604b4028804b001200343f591751ea61f4c43580f9011a11048b997272e7e0fb20a3c17320fa02b48bf80cf22f213747e790c7028e45dc3e7958522e51f3e83e818f02164b5483e818f007a01a43e7844122ea56ac40681c08f9f14948bd907d031e00d4b95854f08da3b2c284c09302931f3c05a41479f9e0a9483e90c7031e05cc056917f019e45e421f84dd007a01a40858035028e3b2c0498509089205243e0969b273e4b24b954149804e007c01a8051009645d47a984cf01fa10840a4808c8a1305cc056917f019e45e421f84dd1f9e01a408591730a4e24dcb4d41479f9e0a9483e90c7031e05cc056917f019e45e421f84dd00d2042c0168027003e040c28491730a4e5a6c028804b22ea3d4c22184cf011a051c06c450982065b920b9c2a5019e45e47e7803502e6149c292917322f6142486380f301d645dc76584490a9d1426070802d02e25cecba093b482e714248ba80e1054a02b48bf80cf22f210fc26e8fcf0216009c00f891b011a292c0b991630eb623c444f491b854a) (q (ReplayFast.packedGroup 6 0x82c8bf8007040e045c7e7810b2246033c11b9163065204bc3f6884b2b2d033e003808b006a006429980092062045c08e8247019e246a105c035001240c4003808b003214cc21285f1040e045c7e78069021608e411f8245228a448c8b181cb065204bc3f2881f0411030607780e32e31006610380092062045c7e78007021600648ba80af018245fc11f82450416448c8b19179065238c400380c122fe08e48a2804f003245d41059179015e081c0049031022e3f3c01e907d011601a401a95c70bba5cac3e08ecb08da4e7cba440c1803245d40578207001240c408b8fcf007a41f4003808b00d2042c01a80c122f20b548b983e70ad208f41199163228a1d6c027889f2b8e5cac29287c108da45ec9cf974a8ad30b548b983e7018245e400c9175015e081c0049031022e3f3c01e907d000e022c0348035224615a4ae3972b0a4a11b48bd849f1d965d243e887e90f8a09e40279163046e45122b4c2d522e60f9c0609179003245d40578207001240c408b8fcf02165afa277c6850bd10f9e0049031022e3f3c83e8007010600b40cb819522f65d0476542d587ce002481882d5029a03048bc81171f9e149c00c9175015e081c01e907d000e01a4085823d0466458c8a2875b009e13ba1f3c009206203048bc81171f9e149c003912307ce08dc8b1834d0eb60ca467343e7801240c416a814d018245e408b8fcf0a4e00648ba80af040e00f483e80690216451402783e709df227c2b4818f10e2228c8638f5326c64b24b8743e7a246173400c9175001240c416a8551029a03048bc81171f9e149c1ef8611175617ac32e86850c162ebc30b8bac85ab03048bc80092062045c7e7852707be184400c9175000e022c01a82d512361c346f7875b22c608f489185ed0b9a37a216ac0c122f2002481881171f9e001c11b823322c6448c1a6875b065233ba060c019041645d2057c009206202bc8bf843f00b645e2057c035001240c408f811d015e45dc0338207022e3f3c83e8007010601a4085802d047208fc12291452246458c194820b22f20a9409787eb0fa6206ca8d96b904d60f9cba484371d9645cc24c80c08417002402d9030803300248188007010e022c01a8e45003210c4216843322f245cc8bf95612df5006610380092062045c7e7907d000e020c01682d5228a08cc11c917f0032063c0cb8195218e45ec76597452a9a45cc8bb85df0a4e13bc8bc4019801240c408b8fcf000e0b548a2823722c608cc8918329040e41f40458069006a09e43f287eb10de206c8be820b081600641e581e522e6172c1fe420b80a2001c041802d096212fc7a9820b01b121c60049031022e3f3c83e8e45032a57a476542d585aa3d4c0038083005a014410580d9001240c4043927102a913760049031022e3f3c83e819509ba3b2a105c207001240c408b8fcf007a41f403481a9218e063c43893b3218e001c041802d01e603ac105917690e30024818811f0af10b5648c80092062014410381171f9e00f4034810b05aa0064205887110de1f9c3da80e501d2431c8bb92c9025a0a942d69178a593002481881171f9e41f40cb965c85ab014410380092062045c7e7803d20fa001c0418069005a4e94208840b0be60f2c8bf9173047e0914891916325924d8c3e187eb103a09e416a81951d954b260038083005a03a407192c8a74b0024818907d012e014410381171f9e00f4003808300d2042c016887110de1ec43da83cb01d2038c8b992c9a2ee578c7654207801240c408b8fcf20fa001c0438083011601a4016806b00c6059c0b2917922c608dc02d823d048a45148ba912322fe17cc0e585730a6605348be82071ea6025c25f80cb2bca1042103c0d901ae12c4153820691df0d8cb8d813e80130024003808b0a66021c47792c58ae645e248dc4212de21092477d7510011033e38696828013033c00490c70b624602152c007011600d429385252e565c248b9420bad1a3b2a067c009218e45dc1058161019d082e0268007010601a4085802d006a0a947e78119023602bc10581410fee1fc49b185d9007e3b2c05e968f2245082e0038083021600b407780e91d963d4c05e970d22fa1a5c0a087fb10ae082c8a292c504ae23bc06d48f18032078a105c10b01d23d4c0778ecb02821fec42b87f9104a45f410588ef896216621f8c3cb2e41082e0038083005a02f40458069006a5a141538257041623bc2f8823f08460fc2152c009218e001c041808b00d2042c01a88f1123603bc0748ecb1ea65a14153814120fa45f43fc87f30fee209442587e710e60a948a2820b040a17c400c842322ea292e25c9720923723c402688d70fee00f4034814726c645cc003808b006a10f4217917f22ea108c319974691e312c408581410ff6215c2cc917c89bb001c041802d1c8a065c05e93a722f50b56194951b04d602f2152c007046e08cc11c9163224645fc19482792b2e065cadb40ad810e020c0e34009a0fa0574026810b28e21fdc43980ad1ea60024152917705aa019c26e84b1099e45d420580132ac513760758ecb037a04ec00380831c8a1372320c1cb0409137601680db01b206d416b82d10937567c05f43f1a2ea17cc8bf42d5809a057408594710fee0024b8f42a5809a057408594710fee0024079971e828f010421a93628013001c0418069005a00d40c781910326) (ReplayFast.packedGroup 6 0x599432285e6ae9f5c7c045844d03ee17a2b29c39f2ca65454b299739873e1eb441e8d5f1ac6356439487452e9e5ce4600574f873e52d2a24c7450d3a185c2fb94490ebd594eb298b80ae9b19dc13a574b873e30046af82f3107a53446ac87410ea25cdab9cc69d0c2e5ca4ba256538f5a0e7cb9c825b2676598c9a5838b0b52597c38c81b7003a01e4b2980daae8b1d7cb9fc35b198149ce12d8691107a1b04a68870d2e760b6c95693210bd249cc2f7573b8d220a1c2f485ef26e711349b957398f5a0e7c41e9663073a597c39e807f00fa012402386450bd95c8e1cf97232ca61d04b9bc69d1ac630046a387290c2e19dc2af86cd2c4f589c3ae573186da0d4ab97c2e32e5b03ec188572b9abe358c6ac8d47048f1ca41235729ac4e4c42b8fc5ef2cca07dab8dc6890d6a116c79a84d72b1e291425453498d864d22b8cc26107520e2ab8ad311263e2342962c5952589539630f87270ce257d452e82e51226539414e570f8d161bc2b84ccff074634f2967c261259d5c1e17695f482a3045c0a857038c3e15b2b7ed3e111fa4a5c48a872d0cf2518c1be87030caa4bd2b7dc7431a715bd617286f2ade719e439685d2addb19f49ad56eb83220f1247fc71f063e23fa42dc7430e4a216c42c87b7122a550c971535b85ce4d6c9b542b7849e174c2e8875f0eba0d7c1b0843703c2205440b881f0f820bac1e280e52a3e0adc35482088adb1a8c2b656e98af215ec28e846b00715b9e023807d008a01ec1b6834cadcb07a40ed56e18e3619b2b6fc6710c3e4f0445b86e108ea1b2ab67c61f2a8b551452e56c98e4e1cb470156c7848a191aafac69f0ce2297430f95f4ad7f0b9c12593f4a9b323f432a94d8ad63095c345866cad5f111c210533d8d16119499e56ab8cf619f460556a58cf619c46cf47858b221e1c32f8784ac5358a436653ad8a164eb2b4ad5a527022362b05c3152c1537ce30f8df2aa93087caa440038862000ab47c2292d914b560b192d491df057c477568d844a5b1ab42c1792de5512e3a6944a9e9710ec7a547ed8e5e1fb22efc6730bbd15b6339856cad070444b8f459b812e166a119c743046505ce0748172aaa7025cb73552580f65492a5cc11729711946328955291f31a8c47c524182c24902718c43f1c61227e02a889e84f3059413c47cf81d21f3a137c0ed04dd597607496eaab330584acc428388d20a0ab11c1792d5557be0ae957caadf038cab755cb848a572aaefc1612bbd50e63a29438a74f05d49d35031888e40c224bc451092d0f9e1c783e6abc703dcb835581847e5602ae8c44d2dd9573e22596f4ab931d44a68551b843e546a370c6710dc1571e0c89694ab8b05e4ae255b7888e5742473c6a711cd564e3429622819b038c066542b8b0e50aaa9fc0e92a7d54e607a9538981b19cc60648d782b6235a467c749119d04e60bb8138802f03dc00b558f813e5b7a005c04b001529162208a44ab1b03dcb42483d8e9e20f2a48c73d292151962209464a7fb110c9fe52d988824b62965c0472595562636180d505c556161769560ab070bb49e995a692330c7c48c432b8e560caaabcd4d309220a7aab5c1672d7d55861d093c32db1553617f94d6aa6321544848770a9b34a5c1bc548d87265362327c6490c9e5542a43c25728b5514e22f9262a71f09049c754178d7a18329dac2430c8d4e9e2a68152a54705e495153a5887603d43da539782060312964c44f0ae54b163498788a5475a941a152418a7604440a04017813e556436180d68007014429d80172d62000cb3f52378066054a0fcc1f7298607e20f1c2250b9a072c0f151798d6a0c3a8a2c0fb01b65abca0350318c06108a7bdc10f02ce065ca984f4b897a13b2722c68b0ddd38c60b69588910b22142764de985a219b2284c17b0a1204ca408c81d102133be07e80da99cf090c951491b8206578a48cc31d007123160e8958291471ad422d86890cd9227e0b893968f3f1b041d7879e91170b0c438c0fb12011fb62c194868c5b116424045df85e651cc2eed3030d9d15b617686cc8ad3110c211454f8d821e7438a866c85c305dc0e342d985c2199c16c44dd8d460aea264c5c10d3a4c7a253c68d1e950f9e967873b2519081e10384a485ab07ac0ed42a5a91a12aa14bc4a709561a3c52242838a3615f2123c74d0abe512a119c7252c79082e7bd9241097648da103c697017a12ba0fec6b10c11033e48a930c8183077c89140af83121ff43f24069886a0f2c25c970a8033056cac64009a6c6228c2b54007800e022c04380190a664b1400c8533040e002481881171f9e00f483e8007011601a401a80af01820a94b95852522ee11b48bd854f1d9603bcba487d10fae1f14446805109da23148ba40af886202bc8ba40c180325cb400c8533040e002481881171f9e00f483e8007011601a401a842109620304ab580c1000e081c0049031022e3f3c034810b019e04b4b4d87ef009e22948a2856d046e08e48b1875b22fd033e0049031022e3f3c83e818f10e206a486340c1800e006429980092062021c060917701e603a48638f5303520552060c035000e022c00c8533084203047658009206210942f886bb040e045c7e7811d00d2042c01680331c8a1324105917f019e08f411984dd052e458c48d812d0cda1d6c38687eb05060d4444581fd0b9618b2067c0092062))))) (q (q (q (ReplayFast.packedGroup 6 0x4eae3a688e0a4171e9c3d48d5f02721e9c8b2920b1a161da4b3393ab27861b0412b83af107a1e9438b87410ea2356439485c10d3a185ca249745040223cc47682db116e237c17286cd0a224fdc33a8daaa7871e9c09c91652416599c685978918aa4eac9e1520b8f4e482c6b1537f907622dc15c86cd26fb0804a59520b8f521e9cbc686c104ae0ebc41e87a50ea24dcc6af872924163564b958d510d3a4dfc69683b901aa4df46748d1ca6e7524451d93732af1482e31e8d510c3e351cb95855f1a5a482c06a85ab0b5e06e402d84d8a6ff1a7430f8671287251244798201116e4dfabc6c7a90f4e500462a8d5f0d46598468e8ce92eea35429e1c24f05da4f0c1bc578b8c2228eab72c31d2dc95e261d08c54af0f1ae43a7860aaf0b157c29757838492231abc0c6bf26f958ae394962aaeff112c1fc577d8e9e5b6ab72c2592dc90a8e32f866b05454df622d937caaf3095cbbd869704ae170ca4881f52af15dee2e1869129222f44bb5577984be08440ed5777808e010c14d5775a9225dac024802b2ee700c401b846923a55dc626d8457118d5dbe23786ceae9f5704ba785e8aedb0f54ba745418e8e1502281c50307f95daea488a3b2e9f11341fc547f89ee116c2554ce987d633a295dc68925754d16b3e92b6a1af02c43418274928f021c04083088c7f3fbc774819b21cd04e609c87a90f56359a1c1c683118d04e61c181390f4e251c31f83ab2801421e0d090e696bf2f3c1768b5e8c7f1e9c9a28ed72cce0d9c12d87a70716421c19181371fba2b5c31f818f21ad2cbe1238b2e928f251c1d691658f4e2e024a3d3450f4e251a86bc5a921ad3b5e1c6947e928f096c1c5838706360c8c8b283672cce04dc1468ed71fba421c0ca8947128a4c628b2c3672cce45929a8c6a126a15cfe30b86ccaccf5cfc6b1537d89ee136a9a2d6670f4e4df49a255ffa4c257fab4cc5790af61c7c3358388a68b0e1c1c28667268959a630f8e24accf1e9c1ce831b24ca4df61d68b80a4cb0e2c333866b26f912867ea9081032a3b42248c491094219b209cc13924ca1eb2affd319071151768448edb032243629bbd08d21ba064476e536fa4725d929a6c5912b414a3633895fea4cb0e4412d869507121c4cb4c516badde02fa713c7d9274933a6338861f0dc222d4366413982721eb2613c45b26912f461e9866c954b04040624a718cba211633284a48273164409c42cd87a60ffa09cd16b070604e4166830b04c20e2438987890cbe499209cc591059a04e418d873b0f734a341c4413982721a4c3dc42cd8ef61df41c782cd027118fe8db8fdd033a149486b85af23690b36172841d0782217c9e08c03059a211459b42cd8616107431f940f04c24dbc9ba82cd236e421c0cb8fdc827304e4a2e8bd091ef4ddcb33819d2cd1211633b8b2916762b0c30f94de90871a8c366413999d21ee4601813919ee2cdc70e8a7114de389c09481df06b60cc44218845106623dcb5f94391956388c13097190b8a1af49a647b98f722a9409cc2f306ce107409c8ad8954b33a46138bed185e2a9460886710c3e04a41ad83eb0b0a174445d88bd112a21142988709065945ae8b5974f0f595da60f680389d973b2c863576187a60fe283ec3a9259d3b2e765819120f95d6622b866ca2d745ac1c787aca70701bc44684eca2d70e0c9c1916b07395d5e2f485ed08820f4434783f8aeab021404481c6ae972b0c1ad8b3aae73370c1ad8cd4acd3599c0cb905eaccf3e4c0c98fa6aca72cec58f962f8e8e157c3b05377a19a3f540c79080a2d71df434685c306ce10748b5826126ee0b34a2e8d60859b10741b382cd0cda117c23596691a3e2b6460180b10b0a3b72a2ec41d06ce2b6460182f3027345b483d81990326065c76490c502723f329bbc367083a45ac3be9376a2d70edc1859165185b45acbaa8c2ca7070e743be938307524cea9c1c30b0efa0d9c20e96610af215ec28e846b026e030c9c18cf7166e36fc09485851fc54e0e56c9383286b3f8c84681951db94e0e2c28cd518e204a41768fcc883b5d746b24383ac5e0e0c3d3974b2e710e0eb17839f083a096c1c187131ace1a54b4c441dac5e594c6b3839f083a50d4389871f0b224e0c3c447b999ee30b459b8e1d0f7236fa947c08b0ae520c62b9860728b910761cf94b51aca0d9cbae841d1ac2359431e8d5b0c2e46ba20ec39f296a35941b38b8313ea599c1c3928f070a598cbac82670b4216a41918039083a20c2b17d6532eae5da4b17974b84b60e7c1c597238e321c7ca2a87a4ac5f5d2c1cf88831702358c6af830b0e5220f431e8d592e461d1434e86171a5a4694bb085a90b4a43448cd83bb097258bc3af5769aeae359a8c9cf57097e464abb3c63f2ecb04140e3516b85e60b9c6554831861620c42af90cba2d60ee41dd90ca906338447048cf1184a325c30f8830aec30e7c99d56e1adc215dabafc08b042d45ae8b583bd21b5594eb2997572e9d5d761ad8cc2a9ab0a84b8694d4aeb755d42f384472ea15d66b338387070a199c38c945aaeaf0e7c3be933a8c6718cc11d85e8a6774cec335857aaeab0bb45f3574f8b22129a9bbc26107220e3c346873926ee5d3c190838aa6ef09841c8838f0d1a1ce49bb866507161c7c2be53778b8619b4232845f08d611a49bb83f92cd617ba9bbc2db26ee0b8aba9c3f92ea3) (ReplayFast.packedGroup 6 0x597a5e8c20313bb0eb45be4203840627746844a1187d614c24eeca1113ba2dfa508c3ad16fd277e946918493bb598c4f3965e9173184c9d74203822622e4b3082028bef1a7430b87450bed080e1ad86730e5e080c4ef8c05120a240c46188b7115e277445f93d283db07b4bbc49dd916e20ec33982ed0d4615b436786110c2e138435189dd1a0a1afc1ec80c729dd277e33989df120a5b524efd3c113be33ec5e88cb093bf22dc41d867305da1a8cb81856d0d9e184430b84e119921ae4a7780c707b2277667d84e319f913a69e0885c840719cc3978a112daa241448188c3116e22bc10184e913be22fe34e86170e8a17d4988875d106e100c2ae8a1317ed13a61d583ad16a1080e45b836106be0d6cb81856d0c52185c4ef88b70ada184433986a305da1b3c153883b10660e7c3cb879909d2080c305860917f22fa446294b289d30bb433989d913ba345c5fd84e9049622fc3e08273102e5ae2508c35b06b219ccb6a890512064f0441d88c3116e22bc508942d1dae20f465d542d8ce61e5c3cc83ab285a0bb435197030ada1b3ca56861109c2182c30494ef118a55d406383d9268e5832a16c3ab2e3e30c442e831b071a50b4626560d9a2a138c69254ad9976352c18d838d28592846397869d0c2e1d142fa856d0eba20dc201855d14223b5c65c8a138ea256ba508c797075656bc62548b9822622e450896391426240c45789eb1a012846a56960d0ce61cbc9718903121222bc3de9615142152b6a56960d873e163c99d54ad84b61a5c339872f0b1e117cb1c96e10d721b049718903121222bc3de89eb2c2a589c6475273a8e64cfcb064a138ce65b5245cc11311721cbc5099615295a1cbc509961524e64f4e682883d18860ebc5b7527399f60bb439786730b064f4a45cc6730e5e22e4b6a8903121222bc3de961524e62846b0683c105da5ca245cc6730e5e5b544818909115e1ef4b0a88b92e3e589c1cf8a10ae3f345cb8f8c4491731cbc33996d5120622bcb0a88b924e70e7c4efc83d13be276cb2f48b98ce65b5448293c110ba160c3978903115e585448487bd1082224443e97890e061d04a68962724e61d8c2c1825b0ce61cbc6278c4d0d724bbcbbd84651862311c19684e3117149ce3a094d10e021cbc30887570a5a0f7c93986b90c162314bae5789ac2a1d7c308962724e61ae43a7860b0c12534446295752ebb31349a3c6910bd549ce6278d4b24e64d1a602c72f0eea51cc2c18c04ae8b0b4c3054a138ce623b43db96d4942320f45098a112cbd49ce1d59272ae6f13a407586cf0ca6121a9e9d3d30ee9052604980eb03220522b95c3b9077e43cab94cbd717f65c7e3a794d0ae2b1a3c2f34d8b821e04aa664cd8b14763322b39c10f02c659cab17c03d008214c2a77c6b90e9e20f4305839f29dd589e17683c0ac2b185c3a2875ea9771a3c2f554b3aaea1cf42f64bd190ba340c62185c32ed6524434886c104ae2f42a56cd05073e20f29d5c43d295904e62e093aa8227044c09c8d649fc710741b38fe31bf6503c09b9377010252daa24d2d1026d4f0e131825f00714df6271862ca61311949a452a185065daa94dc18f07854a361dd90cca4170e84127837c90bf0d6c42f41a5849a435c0588861077a069200dc01b0fed20a6296889510514596ad6970d036504e6089813922ca47763d58d60a2cb044c6b351638d4e4c7a1fac03707ea5c7a41bc729106d27beb13931093d71ca4b1748f98a2252ea1f4c6710b7e1da49e088c70dc2094412983e907c64a8245ec6a103fd22e6293862c912f1b0c232866c90bf0c54a80485d87d61b8241fc5851b69201e016813283470d4c41f8123112e201c0d1483fab820d4c1ef81230a6120e61df90ea906f1d1c94d48358112021c32346d1906609d22e9c67703be187c94685d30e0622e21e7d17b154a3ba20ffc4e30d9506c6350861f0ce20fac27186e1116a1b2a09cc113027206c40ff8d0c857716ac2d8910c83ff1b143d681ff0efa300c56c82bb072f598468f42bb85e609342c290d7106a21fc98494991a5d07fe60182f30576165496284a70e76354cbae83671986077c30f91af03fe44ba15dc24d0b22347c33b84a71aa6187c1f586e1117a22b441b88d52e9a1b4423d91f92c2a47720d8c1130d8a1eb439482bb072e5d741b38cc3062a0f3c3be8ad902520cb441f8841252e217441c8b832cc2330c56c81291a3e16147f18dfb2b5a4ddcb8681b090732b646618315073e0dec1e181931fc604dc08dc11b0af10f3e661836715b204a47ed8dfb21aa42140c9859123590e5e08986c5269a1eb215dc11302723432089c1390f4e1ea48b2920b0226357c1cb83672cce0aec185888322c5044e6b18d5f1a16044c15dc6c1075e20f43d287410ea2356460082f32e6d044e39488832f12315412786a30226356435c874f180227bc4f5820310a6217c479837907820f14381831706be0d841e788f926221d7410488d10ac6207c41c87b501ca0aea1e7c6110c3e182c30493c31aa1080e351883b116e22fc9be931082271d1430b869d0b821da4394824f28920d7c1b08c0113de27ac33b971511f24c4410188d511a6234446d88c1115e213c41788390f7a17d43ae886106f209d415d83c5079e158c04b811301d64a82a24c7450c2e1a743af972918014f0e462873d2ead482e3d3920b1ac5)) (q (ReplayFast.packedGroup 6 0x309c68f54b382721ea456c547b984a36b46138c968663598409c87a92a321074a3d85a5022604e43d4943f0d165464a208903115e2104448872f129a330c0948331065a077438487030a621d7c1ef85cd0c2217ac6a9494da87e1a2ca2089090f7a240c45789052782096c3978949129a2be4b2993190a2a0e2c2bf839f0cca0f0428182e50e021c0c3a286ef0eae2cc43188b28a8f704e43d481132a321074a1f95192882240c45789eb031a2c7c7f1ccf102523f8aa1fc583287d5106397877124da50fe2c38af8a817240c45789ea8da31a04a3982e704961b4448253aba8e649b460853738f620f149adc2eb0f8117463ae85230ba149ce9d783eb2c390af62af8837057a14b23abc8910e5e1d942df93af07d623843ab852c8a0724243de8903115e0f04281875ea3ef184437751858742315a874c2e5054132ee35b83b693171a044c54cb998820d6c6574c2784960b9c86b4bfbadde030a5e8c6852985262e125935a930f03c411793b28a07184417286ee895712ac28184ac91ff212445fc6690e41002621f80089173096c1ce48119022300a424c31d11fd208e48c8720902352446a945d78bae354a28fc6570e0e0de2264d0e90b5247da1c3c38b070e0c6c1ce43e993be45b21bdc5cd07dd0dce0ca8eb686570fac31642bd8c220f7c2f3420389ee309a0a4c04f00960af209cc11302721dac3d641398226080c0a4832b1aba1cbc3b2943f0ee224144818833115e21041cf883d074231446aa86c115a61e9442f87170ea232f49fb8d431a3214444f5883702720ee430a837321ae35349b98bfc86570cac6ae437788b2231a195c3710e5e1dac195943f0ee2240c4488841115e31443608b7d075e20f43d28d5515a61c3438c875110be350c65e85110abe27ac41b852f06b2184430a81231a9a0d4451d839a8657093c397943f0ee2241448188fd121220cc44892970f7a5b649058379197a1c2438396611a3219fc569935b17fa0794694927124fa350c28d855f2ed651ec29641e58cfe1abca2041498226080c0a481e507421cbc33992e311fa240c1cf883d0ce61cbc3b28b7f18a6355c36087a50e2e1d446a2851102720dcc264845727ee15dc68d85a508b24c2469541f5aa7605a49d541e58e5e19cc9718905107622dc47e929712121ef40f2883327822b542c381cf03ea20f46298bff1aae1b043d287170e821d449fb8d451a3614449348315197e4dcc45c8d4e83eb1cbc33992e3120a24243de883b116e079462983af16fd0796339824f05da5a54351951f0ada0ae41e283c10d9e012c072822513ca05a41b1843d10910526089820302921cbc33992e3120a22dc48188af03ca0e841cf872f0ce64b8c48188af108222441b8876b107a313c56886c10b0e217c3d28cbb0e1a1c643a88d410a22157c4f588370a5e0d6430f812306a20d4c6a581f50735079634e81e483471d7428f86e08293044c39782030ce64b8c48487bd11fa4a5c48188af120a22dc461883303460524a0581cf17ae2d041d788bf107a2fea0e7c24d05e62184b75974c82931cbc33992e311fa4a5c48487bd120a20cc0a48a9683471cbc33992e3120622bc4488905116e230c3b281a3107a0cac2c3940b07d21b0412b87a50e2e1d043a893f706f615fc93e845710221c2438383772c5e073c46386a11a4d2046397867325c623f494b8905116e0de493486550a22350468988111a450dee397867325c623f494b8903115e224448288b711864f04a7b837b19721c24bbd962f039e352c42e8d1687d34614627432b90461b0419541a38e5e19cc9718903108224149e087990346095c1d78a7f2cc22dc442e8b792ef6217c5b141a38e5e19cc9718903115e23f494b89090f7a210448288b727821d9441185872816068cb308c4510ba31344c3837907d20c543508c3117a25244bb583d524f9261e12483772ef630c41ad950087d30de43838315118e30c422b94912ed60f542bf41a3916e0df4a7b837b0caa1964618870906261c0c18c81a30d9a184430f8a3b1899068e4c5898705ea0bdc0d181bf077e0fa43af978b1899068e17b82f51316261c1e1835906c20fa4626869103ea1cf40d151858be21a7430b87450bea46143ae840324e5502e2c3872f0ce64b8c48487bd11fa4a5c4818891120a22dca05824f05da15b41bc83c507821d6c38494ad831e14ba411c823154d0cae12b872f0ce64b8c48188af1082241446193c106e21daca568ad10b8a4af4563885d159e1a44bbd866d07322aec235832b03ba5a8aa56c69d0c2e1d142fa88370eba100c56692738aba284a0f2c6172c2a0ee436641cf8bee013c0e74149849a0bcc43092732e9a0f141b081490b060792411c72f0ce64b8c47e9297120a22dc41d824f05da1a8c905951f0ada0ae41bc80970c56185c18b8319031208244118802a85b015c02c860ea7a719ac14f528d840a208c3fb41cf915e19cc3b285c10d3a185c3a296150bee23843ae93050d960d7c1b081cf2b664e92664c69d2e7d32e665c8cc9197546166278c4b1993185c41b481189c659020f2c72f0ce64b8c47e92972c1624149e0885d0ce64b8c48487bd11fa4a5c48288b7106621f412682f324e60de41e282732e6e0d7c1b08317038220440f24bd18ce6311cb4a856d2e0632d43088a3b1a49080e1018d0704062f444f18c0593c2) (q (ReplayFast.packedGroup 6 0x494a9adc5932c051c2e3b3870a900b1da44278804a69f1ab497a4703a6ea1c0c2be5323832652b295ec69f0ce651a2932c61f0dc2148c3ae51ebabee23f28f4c5870ee1467e35b92bc9fab1df47ea485187461d0c3b3835b062a1944b15865790a2195a385c6510e16238442a8657922258b2328c6570ca14616a9888d89fc71ab41d2950f25e939168fa91e10a4e3fd2704c68128d1376e04880e3016d32e635b96b0984b08d41844ab98d824d3a512c7510f41288604295a893df47347c0900e93174454807819b1e2d25361ad9582920f4cfc1e148df8e32499245cc8b90715217e1d69264900b147c46f47578c621bba381c51b0a3a4f0c33645e589f2116c25445d7821a056c2f245d3872252122b2c35b0ba5140e35c860887c70bb442143cf8ea204e21bac69d0c2e1d144f742f985da0be2198c35b2b090be635186ce8577012402385ee856f5da4ba741a78e520faca0a885c82731b04b484113822604e43d48d648227598409c87a90226347a0d2c5112f09044e089833102721ea4a208907100a23f494b890311222414419943f06e21dac15d839b034a0be42d085a90b4a069c1ba83b907760adc863437586b60dc43b5839b0e5e0dd465c8d4886eb425c430855f1849069e28a857f08d6030c6018ad9049a435c9ea80b1077e069a17cc1a506620dc4089876b05760e6c09c87a92882240c448943f05f2157c3f691f10b5616bc8f590e708ee0efc1e742b7a1ca1b943ad90ea834b0cc41b881130ed60aec1cd81390f52510415b8903115e50fc39789eb05f216a42d28d49120e201447e9297120a20cc28a857f08d6030c1f18ad927aa06941ba8c030162435c1de81a687c7197c35b88fd252e140c3818379049a300a17cc18d1a9106960d28c028577044c09c87a928820adc35b890527821cbc34582ff05f20aec2d286ef0c224ebc7f142bb85f20adc09c82ff0d6e044c3d49441120622bca1f818d1a92157c41b86111c8a16ac15d83bf233d0be615b825702721adc17f93f927a21a2c089867f06621ea4a2082a712121ef448188af1082241443e93c1287e1cbc4f583e307860be4bb985650b42169437785030c221d043a293af0bae38343188e088baf0bfc12b86b70a2a49c42a985572062111c16d82dd084606bc3188bc88acb27ac12b93f9031a4c8cb29845710be064467884892af20fac70443e385fe095c345867f0d6e0dc4397876b073e4e34a6a970d07320a7cabc81dd0bad0be6345826b12121ef447e9297120622bc448890511021b1439783c107860df4a3180f10caa196438487032c5e1d843af85030ac6159411784e109fa0be4028804b098628ca15bc11302721ea4198944112121ef447e9297120a20cc4a68c7115f20e8490582b71316304215bc331022604e43d4894d18e20e84a2088fd252e093c1bc83170e061c249058af9030a060c3ab9739144a28841af836106b624243de8903115e2244482883b278250fc397826b2eea36d433c82b70eb61894297852d031e0f8c9b94a118f624d6a4a6c75706b6044c09c87a906625104483880511fa4a5c4818891120a20cca1f83710e5e1dac508839b1572376c2d085a90b4a25348c28cb98a22157c29791e9197243928c2d47b163d376e09c87a90662044ca1f9441120a20cc47e9297120e20145088ab906e21dac1cd875706b6240c448872f29320634a5985110abe14bc8f885ab0b5e47ac8738cb981e62f9e0c7967294231d5c1ad811302721ea4198944111fa4a5c4818891120a4f04a1f83710e5e1dac50885a10b52169465c85110abe49cc2978be70742482c28f8ddb2eea0e64561818f21c9376e59481e5031e06546ed8eb50d6a5c341ec4fe3883a5dd46a94cb9866204e43d48c5707421d5c1ad811302721ea4198944111fa4a5c4818891120a4f04a1f872f049e0de43849273129a33c4bba8e08929b23f494b92711299284609c868b022619fc3ab87a90662510447e9297120622bc4488905278250fc397876529320634a5985110abe20dc93987ed0c220f7c5f383a114212f9e65c97751941284628f9499049e15ec2bc84570e22231c2f386af1bb525368c28c57294234ba3abc1390f52347c08981390f520cc4a208903115e27ac48487bd11fa4a5ca1f8a11129a1454a77857f0b42169432f87569573482c55c81a517cd284608981390f520cc4a208903115e27ac48487bd11fa4a5c4208891287e1cbc3458fe329de16842d287572ca6325c42f83a1049e33c41e183792eea063c3848a111c111d5e397851524e215fc3328469230a140c3ab87410aa51d5e48487bd11fa4a5c48293c112061cbc1e0850305ca1c0438186ef06f21d5c223824f194218c421154ef8e5e52640c694b3992e37541d094a18a3e07927f1c11302721ea4198944111fa4a5c9058c568a8314442a0494d93d6325c61283a129410cc609c87a91a1a044c09c87a9129a0cc4130876b070e0ea45c1494d82720cc435b868b05fe2534282858f08be4af472284a525de171cba3494d82720cc417f86b70f52044c397943f2a3251044818841115e253420e8fe30b4a3914308875f19861c0ca804fe393d606347f1494d822604e43d495192882240c457872f2e96594c0c685a512994eae2c79594866304e43d48d0d2cc204e43d4833102261cbc9d58905106652cca61cc0318ae) (ReplayFast.packedGroup 6 0x1cf438894ef27ee3452932d3090b4a49fa6ebca9f24ca044ca3a4af18e2249f254fca9f1c061cf43888dd70e8653cca20890f0f6e53bc57854f3953e375c3a18e030e46161c7f1490b8d5a093c1d3890b2fad375e39e8dd71aa5499639e8d5295e34fdc5784dd78f16044c6eb4e17a88653ba6ebca9f0e1a1cf47018d4b0d521c8c9ab8d4d05da19cc30b93050b06499254fc73d189a1cf454f870d1aa61b0458ac1130f392a7e54f839f1c061cf456787230b0e352ca87932890b7216c1e14a9faffa53cc701873d1bae243c3db95292fae53bc3878e1715e22a7cb1c919f2bce2c54591824715fd385e39e8b209baf1d0c52e932925ea385c3558dd708ca13f49a48bc2a9e75ff438994f30e7a5ffe1d18d02affb1cf462657fba4fa31dabfcc7450ce6185cb2757f7875a1e82701c73b0e7a35426fbc6a10d4632026f9cdf31bed37e66ff8e030c3e37e2a29c905116e15b2932c5810c2e1d1434e86cd11aa22b44579265106e3454a298d3e9c3f185c3098e1e84db09b424457f58e864992bf9c445084953e60828310803353e400c57f1a6060be2bf7c35b07815c76228971cafdb0d6c395875eafd71194bda57e985e64d42bf3d3570e2e4fda94ec0d526924a7427d8424afcb1d0c3c657e384be225abf0d2ed29dd5f7e9769440a8c32454a2053938f4e51828bcd17919f9075e11a81d7057e084a8bcd4e31a01208610f9392802b1fd4410801490e30a1cb3540dd81f621c48bc80dcafbb11b4aba57dba3423f64293918ea3770ef48dd54898d1214143774907920e4f8243dc0b10d0621ea9aec11328c113e627c86b526b949de13094888bcf02c4342873d0c62179c2f483df03ba49dabc8c6b704ae0bfcbc882a0a5374a6c19657cb8d125f2aa0bd465282d51be33e946eafb30eb4b2f57d78e5e47a2beac43906f5421e0cd908687eb1a3c1fa553589fa54d2b83c3a52e0d3d2e0748f4aaaa7039caa9552580e654923abc6850ead1e563a58794a9f71ccca7d54ef8e5e53ba2f2c6890bc94ebe39993aead931cccb6454df8cfa537aae5c0532b954ede3d393b6a88b1c9ca2243278e560c9ab65c03f2d955f4e0418646afa30fac77c53b78b225f3c3c092850e1a4edabe7c65d0cbe4e269c4879caf9b1adc17f95788a071d3c281574f88be1a4cba757cb8a0a1bc2be4c44b0ae55f1e27c84d6af8b2b0c2c28cd4af875f0c2c3858315dd5f0e58e85851b55192e32595a4a8431ceca1057c18f3a4afc3d057b381125ecabdfc8c52ead5ef61628c24af77014402685429b7b1cf444888af05790aee34682ba9b6736f430f8db2af7302c47765643948a1822a3cc6310bd54a0628a84652502590c2cf9478af6f030c235926eaf6b035494e57b38102143abd8c3df0c22508ab0fc7a92c3d1f2e2df87cb2c7555a6086956886f3093c1bc53518cea4d42bd7c2ff0ddd5eb627086eeaf571a7c36543838d560e0a3abc6b10ead5ea633f867915e1550e47688eb0f6e2454aa154cd8d6a5332b3cc1612cf10dde33f8376af4f16fc33d97a58ed21ab412788c6ac771c9cb1d53cb8d16119435a84fd25be4f2c26b8305256921164228572af470ecc0db48458d121414229844b108a595abd0c46709b5523634a948caf3f4bd499486ab1bb90b6e12b86b705fe0b6abcec61711cd5e6e34387ab25bd58463439610af330dc41ca579789c218b2a0fc5790af61c44a0f47958d56165c3ca578b8d5a5e2a76aced521aa064484257858b1e5e12bcac417030216dabc9c65f0cca1bb2bc8d70d05b95e3e3a986bd0c15105e2db92c90b710a2e3a984170aa509ee13d828b0cd95e3623580beaf171aac63f57898c6a1d4c35884170c115e1628285b8905316fc1f58828af072124a6457798e7a0af639482bcaeeb092c17490d6aee71a1415bc73d056d5da638b879caebb193ca3454c98b8a5322ba7c593250b4a143c0574b8d621d4c3188608a4cb1ca49325729804e5ca2ba3c68b0dd95cfe1bc93810ee957e639483eb2bf15ce6358853e834b1ca40d257378ce61dd2b94c07302695c7e22b857ea9931454a6441a383462972b8dd4132deb4bb498656e1849e5872afcc61f2bf21b82b58c769049a0e0ab51c45f0b26498a1c1c459070550be394942ead2308e410c5673a63258fab29c6170be94d663a19358ac8313e4b8d562da4f2297215ec511057958ae22c9410ac4f02c41f5867d278221f441993af0916435c30884e12de955461d386ad049e55420d1c61f0b7e1d0c3b38729122624449e088af034623823f1c7670b821a943f1561d8d5e116498f54b18b0e52c2b06c6670541582e34285e6ab671a2c14f452f920622442975543aa861dd2ad4c915252e58b2a35d4e328d6590a8b1c5c122c551be30a94dea81350243b8453f8e8e157c288889b115e14fca378836ab2b03e406c55858d7219b2a77c58328251e7e3a8879f29dd135616684d50afd560e931866526a554c68fa92010eb646c2a80c7510e4153be51292bf26a55356b69882ca9670d6c3a188e8a95b09340b751b5a19646d215bc2bb056d528619b8720a90b145447fc8ff24dd3fb60c78feca8f74e5c1ec54638cd249ba0b7c6ab08b255520a8c16f02a151061d2934ea82b02c4368541190fa4f042df867b2f0650429e1ca5d109a217216cc0d505b11ebe18c83170f5e20540f053738abe)))) (q (q (ReplayFast.packedGroup 6 0x21743c8d3bb29dd07fe30f81fe8e1f2bc43c882ef102a19e40df87430e461c3c3c882ef102a19e40df87430e461aaca3483a518911e465ba8af1102a1e2c38997192e120bbc33c81bf0e861c8ca3486ab1a411c3e63986ad074a51a22e8c5d10b5616b488c45d1a49616bc883420197c2080229fc73b1a591396426942e840314fc2e881bf0e861d9c177873b0e261c4438684e52e32546493e978b0f1a244c3878c091a3a1d0cbc5878d12264f042df93af10ba50bc3088c550ece23941258201070637749e38de08e1f16fc6d18c892d56307c9758dca89cb384c1d18af10a7e1cec68e8e250a7e1cec69681bf05de1d0c3c8891327824ebc3138611285e2174a7d83eb0cf621f429f87670b7e1cec19286ab08b25ac4bd288c7119220742728c011ab2357c56b86b10d160bfc2c297970ddd1396177867b0b7e244c22c88c704924f04a7d803f037e4ebc3138625285e0fac43e873d0e761c3c55b8b8d17ca269465385850d1658ac358862d0cda0cfc1a484e5059a3ffc3e181652379389629f88149c271cec685853f85de4f8470982ef037e22b42e887430e1a240c47e891526b24de43c694411a0a1a6c712928121ae316c29f8c5ca1af4c2427e8d069c4b1aac67e4e13837e17443a187130e221c34b8c927d1c26240c47e891526f21e343c894410d361aac1cf8c7918e658fc29f8c749c270bbc3888d6f9ade5202456c743115935be2c085789953244c9e0885d1a8e58e468e45d18ba21f02634c73b1a8d3026a8c8c00971b24444578913278232a430f885d106e31bcb1c8c948ba32dd42e888178b0e29fa2e8c72305de06fc5ba85d10e8619e440b870f2902532c48288fd073e0e9443e891516f62d445b793590f1a1af41308ed716fa194c95d8a7f16824db45b845d18cf21d0c30a93791226244448793c1115e1edc2e89480940f58e454144198832135a40bc1bf0e860bbc40b88ada7c223f448a83a30f21205e0df837116ea1e2c177873d0e761c341d18a07115a22bc1da8b8d1a8e157c41b88170c2a2df4b9c8d58971b58e468e921107d64ebca1787ad240618446ac86b12c85154e388870d0aa5281e1d1891129e126662329534932f1164bd348178e864d64a8e963a902b1cec69d47c18e762e0232cc5832856589c482426d8cb209b212ac999161e16246d041bf98d2384c71282ef0cf2265c2df83250e461c4486b8d8315ca161c8f4890511fa24249e089150f7a35bc1f594fb275e2e340df8d7b08ca13f487c93491b0e31843a59440837f08ac0ee887d140e280c3b286ab08b20ddc31684890492073404a843d01de02ac05881e11812205440b868b053e09543e082e5074a06fc1e250f989fa4a049848d0518c20e943b64d6fa7ee35ba86bcad518d2384c177871327c223f448a90d717625c6464396fb2881435e86b8c6905de4f8448295190cf20fac43e85890e2215fc22b848901622ffa77ec0ef2779389677e8c6905de19e44cb87230e22384c1d193e1120a21f486b857f0af211942c08e2505fe34aca568bfe9c4b1adc7128d38a1af1c449fb8d1a9c27384c6b24efd9c263bf41d083a3195d3bf66348e1305de3bf465796fd190e0bbc38893f718da0fac6348583132e19e43918e13195e4cac65286b127c224243de890510fa15fc55a84571c4a122417296ea9dfb31a417793e111fa384c33c87650b7e1c8c388824f2a6e4fdc6e1961d24fa379a712c4570cbe19e41f5899309021844bd64e13932e383e3868dd78f524d5a614c825103a5522599c7110e1a156a535c4fd2611265e4cb8d3894d3184c5e54997932e1c4493e8d2a932f31a46eb899705de1c442cb8a691c1e4fdc54f8da894d349bc22f8d1b08be1cf416684570cbe265c35582ef18d219e43c587670b7e1cec192858307d653bc54f890514d229ac9e0887d06ee4ebca7d862d09122ccc115843d039a13940588c2903c2504440b83490f821eb409390009c0702c47804dd7932e35741778dd718d2380c54f8d1b2c72351254fc6710b060fac54f94ee9c071c446eb930d121e1edca7782ef2902161c9fb8af49baf1a7c177873d0e761c8c388870d1c06244c488890f278222443db90d724fe4fdc2c094811b822ce41f593af0c22184c6eb8e251c261aec28886090a62291491485a90b4a43e41ec819b2e1a3bf286bc2ef0e763794a4085871605380e3c6874b1a56380c9408d449c074de46ab4dd78c22184ca718e2498d31cec6b14be18e224fda4cbc9971a712abebf8941283cb16240f24a9fa6164df24cbc113132d26662c1858715e9265e6b2870d0e2251543ce49938b064ebc9dd877485e31edc9f042ef8e7a353c39e8d3329e623f448a8dd70e865104a878dd70e7a26644ca82ef073e0e8cb2f8c5e85df380c39e950f2ff62f843408aaf0b0e265c4c994f311fa245448188af120a20cc43e8dd70e862a7c97a8a5d0caa194c3558c9b2bce5904a358c69191a02c486b883713d6121c17882ef06c210f49de57fb8e7a5fec567546b8e461c44a3557fba9e623f448a950f1bae1d0c701873d2ff61ab448592f52ffa0e7c76b57fb8e861cf4388870f2ff6317c76b839f25ea29743558c9b267a31dabfdc3a325ea1aacbfd57fda882317aaf3d44118ed543e39e950f0e265c645bc550f9bae1d0c39e8af11a4a1aaca7988fd122a5ffc97a54f39c06) (ReplayFast.packedGroup 6 0x1bfc38392688907122c32684828f8317142e186428f3f53bc9dd94fa8edf0e8c305c76f0c161bf4aa7460ba5ea1bdc3b7438b8c1e182c1eb96ae84cb0c84132838a8a271ab49b5851310b21bdcafb45f98d4e17e23c8c77b29461b3239dd511026d1c0648a92f68df71c2438086fb0c9f0e8c327975d29b24b8a304c095008e01141a94577812a01f4023804500f65cc21aac095069e4a8c1aa42ef88d6117c15b426d85e62cfa0ebc74f0d72140cbdf860a837f4e041bc409583ae1c4413686650aee160435c86bf0f2206fc04a87470c12157c177873b0e461c449fb879f2bf22adc6af479f8abe1e7c47687b72902365c3708db88f3f1d1c2af88372c7618546aa426d83ae09b430447919c1e075a39ec45b2f8d025604a81d70e7a1c34998473d8e1a075c6eb8c690e7a06fc17793e1120a22dcb818d428e7b075c04a870d26ae025439e8d4318a2075c38692fd0f3d0256304809502251cf639d80950c12044c39e81d70e1a3154360879c8e7b18240eb8095037e0bbc388870d109a044c9fb879d0d823112387c04f1041189e30a88e68c131c340df81d7102a0bbc33c96d50c4e241445b81bf102a182417786790e2207fc9fb8d108c13075c38686090e1e4ac43d48d368e1f375c6e34609837e0bbc40a86792daa18240eb870d02722dd2370c74708121a9c47246279bae34da312c7a928e9182630f8905116e15b46244513a8e64cfc9b541d783ae144a0ffc6a103fd14fe345954c894b1da4b7043498e8a593219fc6890a0a080622f858f0949075e04a873b1ace1c449fb81d683fb1e449d741d785de19e40eb80950e46264c68f41d7837e0bbc30f809504020d240eb8dbf0c2a388c7008611156e3844a7181fd1bc508061a482ef037e185404a81d7040236ec6fe858307d61cf439187110a7e377c35a927f08ca13f41ec84d716625c34522811323d2487c7808905120603bc9e08891067d14fe1a482ef037e185404a81d7040236ec0fe8dfc8403144c1a481d704020bbc3088095037e07f455b8d2f29c63522289c0951a7913968c785cd2259075e0df82ef012a18546ad81bf05de187c04a870d0c22075c30486b11ac1075e0df82ef0c3e02540eb8d6088031d1ca2841d78c221ac438693c708be1a2430281d729110f7607d82c718490d2604a873b1acd07f62c1845905de0fac2368679012a06fc39e8711022652040d88ab7120a240c9e0887d11224ebca1784890656184407784e5067e291416683ff08020f740fe433f85de53ec01f81bf275e189c312809502260fac192872323c20cfc1a491bf200249cc1b0875b0a26488c2d190fd0336252ca0241fd8e1a154c70881fd1c1913962709227059a0ffc20083dd0b6509b604a870d1629080639d82011b461c3404a8dc50d722c546e24201812a080413686b9012a09b43868b151a2109b6a1f8da48403025468f8d110402344c0df87470abe0254177870d2902240c457963b1a32044c9ab42019a221ae404a811326a5025604a826d0f81025613681bf0e860bbc39187110cf202544d286ab0afe11945b940958e224fdc0df82ef0e221c3c13680950402520448293c109ca50bc55b8b7b04da2ddc9408b7289cb09b45b842018b02160ca7a8576812b09b438782010e22165c9fb80950b0e160c5038b92812b1c440df870f27ee1aac13687430ece0bbc1929481120a23f448a9441012a2dc2136c1bf0e1e08043a1876705de1cec19287230e261c4413686ab0b2e4fdc2728679134a35bc48288fd122a510429f80950c5b33ecb8c8c448a7f16040c697c289cb080438881bf0e1e4fdc2cb86ab0e860bbc2df873b0afe15e432f84570cca160427283a325ea244c9e0887d1a3a32a433d83eb2f4e5ac49d7862d1abe3154600861109c25eba272c7110af216042bf866b08ae06fc38793f70d561d0c177873b0e26342cb8c838b073e4bd4489887d181216fc33e88cb18de4db4553426d84da1c4493e857f08be343a136c26d037e1c3c3a182ef064a1c8c33d83eb09ca160ca778905120623f448493c110fa224448a92970f7a50bc9d794410c221b8497a86550ca6120424480ef0f9214fc1be973f0e1249cc2988be707851f26177867b0e1e1c4c3889719154e49f4a8c936d17b51b8638782ef037e1394a77890527824ebc308874311fa2454a20942f04da1c4c1cf83a315e214fcb8c963f18e914fe8bc8d048a5b0fac3a1869f0c3e1b8467488b32782245447992f507721d7a272c71124fa14fa136c26d0e2206fc38793f70e860bbc39d872309ca49f46cb88c91b2513962af87ed2bf249f46f0426d8e2206fc38793f70abe1d0c177873b04da13943f68af11a59139638884e524fa365a272c7230e262bc45758d690b0e3f8cb8c8c6284db1c440df870f27ee157c177826d0fda49f4687426d87461b1438893f70e76347438881bf0e1e14442af874305de1cec391867b07d609b49af852d0c4a189c449888f112a4f0443e8915113223d4a7d92f52f7627ac01f865306c2122477e848084db16042c2927f160907362729328812b21f49e086790b7e0fac22c8377275e53ec24481cd04da189c04a81e110321f22467c615119d2ade2af87ec934b0e8ca3447ed87d653bca3387ec91cb1854b1848c98cf2187c9f0885d8d3e1d0c482890311fa22dc45789150d9a1d7c1dc8a5c909b)) (q (ReplayFast.packedGroup 6 0x184473e8e7293a3011c0249478935b4ebc4d649c793060aec4bb49c3a7221e4a4bac993299525ce34f86cc92e301248c6877d22e524d68c784771da5232634f93108c8f1a0c9b6452d9396232429686472012279c3928743126a26fc1269529120a240c47e93c1115e24544b989c312e2278434f861f2fea29743af83b9260925ce9e085bf0ece2adc0fe942f0706274430889db29c6271a4b8c049067d24d646486470a5a279c1309513135249ec0ef89050f3e4f044e1946f29be276c30f85c50d7a4aec4f0492b8d0a17aa464d0090a5a279c323872528e6240c45787431192011c02489d513c21a142f595c10c22543c3af48c980fa01ec1b690090a5a279c323872528e623f4135876b0f1601e4362869f05e61eb418896d322e226fca89950e8c8f25c49e889e104ae402429689e70e4a010c02380490d3e19cc323829f05ca4b9448288b70d9a184430f85eb13a9191e804852d13ce1c9434888c913a914b629689ed2a9214b449a89ed0c8e52b44ba953513d9191e4f682bb0a5a24d48978ebf22620d6c03e807b06de011403f89ff12e627ec9e88a010c8e24ac30f81291fcd44c6804885113953afe15d90090086011c4d9896f135a095c9e88697053e52b44da82e51d7e26aa897c9ed126a5b9c7dec39312e13afe1d195f4926b27b429694bd2a9201f403d9537064a0dbc0ef8047126a0d6c8974935808a010c023804906b644dc8988fbd1d7e1df4899852b034224d2a9bd5372a932864a9ac69300860124a9a5537aa6e5b9c4d45537938654dc4d4838f137d54de1359799139640242bb809506260e8c0d1961313c154d622f8593095914b64f682bb13aa279c4e590092a6a1ccc29689e0aa6b4f444b8867b13961ccc80495352a2615dc18989bf074609343e4816f13a249c44e3553587d601f403d836d1352011c02481df2a1e44c2a96c04d284d547602180491e3648ac23b924caa270c6c2bb506987365b9a75acfb11d6a0654834551193ce543e1ad89a89f6742ec88485cd21ed0dce7d9837320d5402680489f49293161c4a454f586b646c2a79ce791f5606447cb4fe182d23f82a6cc7512a594026a6c89cb13ce01ec03f941b0ae6011402189d10abe42bc8048f11032a2492970c40925c1536608989caa97f27fc15d8a08a97b275415d89eca95b0e44a5648e58e4e239298fc5bf263e20b49fa4763a8861d8a70bce17106d0aee39c82baa95b095c34a9696a9474bb4a6d548980ae014c335866505c551ae4ac859712a923c62e688f12fa9515607e9454a8c30c8cb8c54558886133c287545181fa110c26796bd084550fe01d804b2cdd50b60748146a823545ca02c09506854bf613f947ca43719ecb0b5217a5fa486c25d9216a5fb12fc25e92128b930a341ce45c7808617242e392fca777018c03393bb02814f361e5840aa78f4a3409f53bb8fee21cc2055387885e4d8a9c0c43326c54de60c89682a6d30644b92535f831e043cb4d5359848a4d9a9a9c53b0f8d4cd60889678a663056cab4531b820e071a72cc53d2ac514c628885309ca319e4396932a9c9339647248e50a61755b405952fd80a652fa403c80701794bae0cf815d0381208e2e285c710454a2e07981c0a5030434a02523d851a0c2a91dc2230409488e30a86131ab94846029805705c546f6366930325c945e69e6839aa1fb06b40e350f9822634f286bc71d2e310b8607c82e09fff12c496c4f83867a3e0271ace351c67066c0c88e329c6f0d6cab04e359c6e38d27bfc07d00f20c22703c1131c0d392e0b881c69bbf1a743508dde9c931b247244e3d9c9638f267ccb3b19f204a47024ebd9efe41c40cc8ebc9eff064c0cf8ea89c4b38947dc819f1d1138960ce8e249dfb1c947f14e2583423af245cc6812da90e1645c838486eb1ca41ba4e239bc63c5a709c2e705e62672707d46111d5383633f87250c2e5914a094de3a22a064485a4de1a48a3dfc25d923a9bbb01cc03b85729b8f3de425f92349b8b1c94bfc4db9a49648f425d8f8297c31d4428a8be09adf1afc22d84de99d33c2c8558195200932a635597e4994f1ae43a7942c98d34d2499a4c25888a113c26b485d8ce61c9442e96d4983f0a0cb744c1d808e4a2a604c44500ba152c01a8420980b092c9c34b3f8d020e949a782e70496144c489890f10661edc13a819f2665264e4c98b3f180a35846af8591293234a42cb8d42980b357c2c8818c97c3015402c855a967f2cfc5be4b8d8e5e3f8a59fc9931ac2341c59f966318092cfe6838b3f11fa24541d4839f171a1d2c9a78c50971b2e3497a934f0d562f825c6c7431ab92cfe5c6859718122cfc0c64b8d971a59846c994ef1b8d3026b308da729de37b25f0cc9124e231ea5c6d499167f16043b89333297a1cbc340951918392cc634b936895e316141f58ffc9327264c5be83ad1a0d281e0898bae93272df4683885fae46217a4a5c0bf018a1a2cb7748ff897a55ba47ac1612ac5219602c886491db1a543c448bfa4de1994a4d47bfadb21efcb5f4899849a0e9c305c6ad0c1522561c792ce909b1a541c8825b2a261e2232bc32f1082195a411c443084917e63a685f890430254334846b1045206645f857e902b025428a875111fd1f26288874b0e150bbe28d851d0cbe0bba383c46b056d1c1623380d109bd1bfe2df867926364f82245c7050df2) (q (ReplayFast.packedGroup 6 0x1e403f860908da143c33e89a9008a010cb4a8a01075a24f477792071fee16240cd92050b5243ba261c01f072629b433f89a90e621d94357807900fe1824236850f0cfa007429680db0086011c0248e3f227a3d24761847f12ba504c48288fd06ee12941598a01075a44ea154c07900fe007c304846d0a1e19f400e852d01b60e4c010804700fa138c15484c31c7e39047a489630f7e44ecb6b911d061e0abc89347bf8cea0ac415993512c3a2342261c01f098614b403c804500fa0c3c1768fd2898726a400f852d00f201f419484c3061e0bb48b444c380f601f41b742a98cea26a43b2873105524b8a155c04300923dac23f8e688553138c33a86af08b201e403f801f0c1211b4287867d003a14b406d802100fa241447e8881116e1b3c36586110556130c71784032c3a140c15482151e9d0aae27186750a5a008403e82ab055e58741098e428cfb026c1c98a7b1492252404d801f14de182451889a9072629ec33987310a5a269c3df8a2309c62aba304c67d0c111efe04d89a90a5a269c1c98a7b003e29bcad388fd252e5b645058905116e15b4308883300f601e403e807f054639f453096bf13091cd61d6885e8cfb1cd433e852d05da262239ac01f13c119f61c989ed135214b403c807d003e0c3c04d807b06de19f4376cd5d06b645c40898a3c8cfb26a4398852d2b4e240c48488af0f7a19f44d0835b2c2a0f044cd839f2ef919f64d495a712121ef448288b70ce601f403d836f0a5a01e400f830f0962011402180490ada0be421e95111f9a459c76483c7033611dc0b188128c4b0e64bbb401f9352007c304c09b13e9007e03e807b06de279c03e807f003e172c304801f06b6011c02487a92789007e0238049003e24ac4ea401f86b601f403f87a92c3e007c304c6250c85007e0228fe9009246fc03d801f004601fc4e88573084a472c293815328da28da2e7c39313d91396a60890510664fd44ea44ad8336063c74944a984265e1a238d2171ed63db425c8f688727026c9db89f485771ad427e9636813711c415d809b13fe279c3a184e51226243c48b8833109e1ef41d285cf14ae12b42548a010726093c4bd88612dda24f2256c5cf13ce14b403c807d01360c3c23889ff008e4c544bd94b3095a26d22e7c9e70a5a01e403e809b061e11c415d89ff124a011cb8385cf297e4c544bb94b3095a26ca2e7c9ff13ce5c1c1d2874309ca245c3de890f109e244c41984710576026c19889b3072625dc0e7893889cb51044ff44ad871e5b9a254c743013627fc5008269136911ce0ca908288e324944f642eb88f6462a13ac78b0f5909a618a955083bf1e3c416409b924a27b44ff83a50d5a0bac13487432882244c41d8c05122e1ef4487884f03be09ac2968f7f05ce249402280430576026c4d996e7071e24e4a5f83c5095221840728be71ce9026e4ff83a50d5a0bac13487432882244c41d8c050b7e19f4465809b0d0e092c17382b9122e1ef441981df04d614b47bf807b00f2011403e807f078a09d413980e508e23f3cb73819b124111c60228047009201f403f84a908e6463c2728471235202d461487d488e7115c02180490efa12b4497847308e225c2254c19b033e3f547ec426983be27fc17583a50496249413494411226243c48b8833109e1ef453a82bb14b626e4b73838f12822814b76886084d324944f687490d0e0aec0ef89ff074a0bac125826b0d5a14b400e802114b629944dc867d0b8a1ac4b73838f140a09a4bac955483bf0bac135852d1efe27fc17383a504961ab44928767008e52cc254874914ea0aec3438a5b14ca19f43df81df0b8a1ac498f8a052246449422b83810cd912a64ff82eb29662494a20891310665afc53a82bb14b50bae4ff892505d6173c34396e70c1212a4bbb969705ca096c48e44a985d624944ff85cf2dce1a1c29689c712de260439387431efe12a2304c2eb13fe5b9c304896f13020c543a195508c130bacbbb96e713520b944ff82eb2dce5444ab045cf930629d4bbb868b05ca5a5cb73825b137a38dc50442eb924a173c4c18a750d1627fc4928043008e1d0c1758a0904b60e3414f89bd074a5104172835b27210bae3a189ff0d5a24940228043008e01241d3824f2aa21e3caab934f0dfa0c4c18a88eb121e26f442794910c120df452f894506b20f041e1875f05d606445f389da8b9f3ef437687ab072227fc2e782e50e6a247650289ab0e860d6c1d29391269d1cd617289ff0e6a0c544e595508e6b27fc12786ad074e555c0228043123a0f140de8e250b22388a2e7c687057627fc3568043008e0a7c9e482490cce184439a83a70f1e22cc2e789b32a6a26b44d745cf93fe1ab41d380450086011c02483152aa21d0c4a08a5b12f23f0c74490010b9e5554be58471143125e60948a428e6b27fc4928a05297e26ac3a1872706b6383c3af46ed930227fc2968f7f124a271c7de896f0e6a1a1c3a184a986b6510448888af0ebe50e430889790d621eac37643938a5a01e403e8393061e5dda151c047009252ea14dc6970ce6010c023804905360a8c17284ad0952160427085dd2e6d39f629680790086011c03e869704b60c3c14f49ff8a5a26224fdc1290349182e1d3860a93971d0c4f3460b849e182a492c9251395274634289d0924b1cbc2968989074a279c3a1934f121e1edc8f4892493b7) (ReplayFast.packedGroup 6 0x16144cd887a865f4edc53b87490ece16442e0803f007a56844db87370cae285cb1c8a510a224a1c1c88a03062a52941974657a76e29dc2c8803f0cae129c3c3878914b21eac38894fb1aba49fc45d8a2d10fe267232bd5a1136e1cdc01f803d0722280c1d183150cad17562ea88b52c69175633885d4933b00ec02084590cea138c2424613838607140464531808200f42c185308bab00fc02086130ba9033e067888e93372244420962f0e120cba4cac2190436022c01b8422902b05840b38f8e803b007440a4821803a2082432c01d10c9263e00e8c1e931b0074bc14989803a57fa4c2c01d2795260e00e967293030074a42497b803a5f62381c01d0e0525e600e965e909300744244977803a4eb244fc01d113d246600e891892e300749c7496f803a49824b5c01d19cd258e00e9318919b0074466495d803a4cb24a4c01d262d251600e91d29283007495a4039803a00e2046c01d011924f60b0935285d724f4175919708ee4632175c47f05d524f67688ecf08ea3b3249cd17722ea12ec7a945f98d6632ea209cc53074e3422190c01d06460c8412d94cc85c717e4987879485471ad427e82a32692035433582df05c64f6c180830308264aac0e1814b037124d60af813e925f19fc55747af807e1eba2f6c0510bd923c611588f08e1f03ac97546ff8eca1bfa33dc03f0e1d0cae33d832a83ff19c40ff46e18e4e1b82495c68b2f2101f6271807c924b012ca16438b8cca0e2a47cc72911f11bb639386ec86df03f41b74467885a4f32022c4670089190610f864092431a7c6fb491d812a5272465c09529050d3e04a834e86a302541a8473f812a1cfa438c095288920a639988288f5f0c543d748618e4e49ca42fc2272d951f8e3a487e286ef1d941bb43838ece0e0a42ac7312309159639585648fab19dcb1247bfae56277a382c7432a891bb63a196ce80070584001467d8cea4df2327c01d08a6090c9ce4625acba4ea40e0460f868e21c2304c0952d9917b60799386818311dc06045cf82b6043429e840b2cfd15de87683bb236114b63a5864e8a2f1624a0944e5871e129a261c16b02d21d8200bc4f7283a136400b95b886a702541a944c1803a5c72254c53d2d0511c63ad8f1088171f7c43980cb0026102a20fc17928ad0fb601d80ef0f8508260e596b90c2a082211ec23d0682596cae243938076038c3da436f899e036215ac1610f8d0ace9cb80bf05225bba155c08501061912154c0d50d860ea4a2342a3803a1b0c3a9841f0c1e5ed43828211265a145c0a6855a85371c94398932481a75984b8640c181d64da2054c435087a486204dc17b282101f622c86a1098101ee03d90f50772438203dc3bf237501e621b83ec809305840af91c8808f05840a0404584c6034c0544021a3462a9478b401d8a5a262400e8021137d00762e7801d00920e8402294910aee0c4c1bc885512124f844ea4045804200741c990688087309c419890529d90086a89801c803f3d1415790c0803b0e4c296802100fa007c33e801d008a18440218a6d143a0a8c52f86130952299a021c0450c22007433e809b008e01240218079141e17b42f58a0d0e1a197458a4079803a010c00f8a15008a187c50c4043808a184400f82a30536010c4bd89770c3e2602021c0450c220a8c296801f008626744ca861f1341010e0228611054626a403c82e90d46092c39880430092177c27084af0b02139203cc29b008a1844151852d00f201f400f830f13520e4c0238a571c260e7406040458a5a01e403e801f061e00744d4809b00f6011450a829b12f6384c1b786ec808b0114296807900fa007c18789a90726026c03d82ed00fe0dbc53a8a4706b6044c8b8429b8a5a01e403e801f061e0e4c73e862480ff514cad340458a5a007c00e860913520e4c4d1899d131e263439886a12ca225ac73e83990535008e7ab9187056a451a00ec0230c12007404d8113144d008e00f852d00f2010c024807d004601141878934808b182400e801f1456008c03c807f08da143c33e807d0d925474a3a86448047182400e801f145614b44c782ed00f2007c296807d061e182400f807900fe11b4287919c803b19f400e852d003e01144ce84e30d420e4c4d1867f1352008403e8023120a22dc36586110951008e33f95a4803b14b400f8045133a138c3508393134619fc4d4873100f201fc304846d0a1e007406d80430042008c024807d042a108c4cd847105520aac25f8f0922b211fc15942ab8a5a007c022899d09c61a841c989a30cfe26a4398807900fe1824236850f003a036c1558f4f05671dd42f9964485530e4c29689a300863c0c23f8e0d1341011602282a9073e0acc03c807f003e1824236850f0cfa007429680db0086008c024883d084611c423b8e6d0972399a159c39f0cfa18242968021004601f403f84bd09760ad441e82150846454a154c2a9003e01141c98a6d0cfe19f44d4804300925a5450082b3097a25741d68ef308ee480a159c01d00f214b430480db0566007c33e83ad12b90ace02180491eca11dc7324045803e0aa44d4807900fe1824236850f003a14b406d807b008a01f426182b31e520ca41b28f5a85670aa400f839314da19fc4d4876500f201fc304846d0a1e25743df82b105661f54b0e88fd2b491f5600f852d00f201f41878e468f7f007c1c98a6d0cfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11142124a6994d22f1430b8bc29f4f3ebc87b910520ce43fc7aa96d094d3187c534487782ba05a481b414781e601340ae814710ed3e6607b809f1c2655627c4d0cd0d92444a7b4c0f7013e556406d8f0302712d3e1768b5509c62d4a3b1cb5f169e1d8c5ae48398d9220e47b4426d85da09b279fd05f1e7e166c86744258d7e136c26c8463084902a607981c1101a203c3e285ed01513d6e0268f5a9eff03c4079919a9d8703c47614f6b9ed63eba1a5c34b1d853bfe1df83bd1fb93bce0b18ef29db73f441dd8fcc9d333b6c74c810f25a917468108faf220a174487f970120cd39ce3cb837f0e410d2e07a8e72844f08bc113822d069644d277bceff0d923bda7b6c34b1ed93dd6028804d209d0d2e10e834b16293db6114823122553dae7d386c91f6d3da686286c921bd3d9641c917e87270f5c21040cd87261f640664f5b80a2013c814405780ae08d40464f5794323f8276cc0f31db13d560b2816302b640727a9c7eb0fa65d22500c053140103068418ed30182463a7a7c1cb24753d2608888ee9e8703bc83f809300c603bc81991911cb246626f4d2bf1bd20ec2794cf29249a10cc91a4f29887a10bc91f4f2381c603bc7aa4f218fe25a7a784cf590f9e465275fcebf01d603cc7674ebf9d5603bc8644e699d7e3cfc0718eaa9cbf39a478480ef01d2397a784ceb301c63d0a734c0eb01e6039473441e783ce0d4a781c7ad0f2e06d277cd16f0776461a779c16902ba3e22777c05301ee023276dcf931fa63c8c2cd8fd69db303947bc4ec3aa7e54e47aa4ec1847609041a94ebf81d603947304e99a0be42047c9907f202a54e4b564e8f8ce61c948de4e89a7c21cb4aa04e7d85e60bb45ed40199fbe3b6c7ad8019206d39ce0738f429cdb1914653808c9ccf1264ae84e6580b211040464e47822259ea721c02d02a539060a987972bd538fe0258f309c6f039c0768e5e9c5f4c2cb894e138272036a49ec04d12790066048801892db0bcc176896c9c1f01449c04df7812e06226adce891cfe16ac7404ce7855a0ac47904cbb82ea054a614c4752da1119e25d87cf2bca119a60fc1af29713016602916d044e44ca602c229045a44a258acb15180a08bc110914c980b2c548a1822522dd2c561118231045a451a557d14f044245c2162c6e5058a48e253dc53b2b3256fc2084a77858e08d41094a75952202c45a547638e4a0d6c3b196d494e74f54a79400f855e003a2e7c191031e3a22059c4bf0b9d006600c80b294df14ac23f81a115d9287625f8a1c94db29b45378f1708ea3c02537c47708f6489a536d21f1e1611fc9244a679b7212f425c8f7494cb08a4116912c88e711cc7694a618486250252fc7ab15a5296e93e8ac894b30e845534a578c7a111c96c975094930e8c56c4a478e962b32521d115032e3ee21a4c617069129061798bdc947b19d445b887d09025ec43654a378b6e16cc260c17d020e1302518c257145528b630b8e169457170c348866c944f0254a5048998d022262511c66b0cce4e2250ec0e30b9d07de217970a83a7074c0fb4a1982ce05ac0b68fa8942f09f414782ce83e31264081844902ee246c9cb968b011a00c40f892d68bc307442fe8057089a1784965827b1292581a296c3150e6214b250ac0952915283e0ed8038941b1644a0f4a0b9f3241940cd8e9883b3076410b49f593ea2b7a504c315198528162e08d5a940706540c88fac940303ec04649ff93fe3c4c74281971d4927fe4ff90b103423e824ffc1950332402a4fac3a7189106eeb3181bb036a03e4046423980ae08e404649eda022063c88c49e78d461a8434e8c7893c3477c7f8852723e5277e29c897e93b7420c85586c92171209e06a882693ab198432e921093a3010401f803b1d810b4616893ff0cd91ee604a831b071e1ee24e5c90f0f6e5f5a4e3d00f2a2e494a4dfc469137b11ac01c437d849e0e9c1be49b9a3d65f5a37ac7ab0de926de9908212936b1a7c12682f307465b4c300955511a25dba3e4c737062a1f223b7c24d0edd26ce82a84771d1d26be11f824506a518c6318960a935b0e8c97a927929ed0b5612c82d487ab11341ea83fc93570414143963293530d3c18e8212934f12641fc449badde126a4d1c0e32d25268601d80ed26c5266e0269241086250924bfc1610ad64ee402348bb8cbe199424996ef2ce10056088818880230bcc1738c6a801f088400a87dd0192003c00893c690870e9ca814601849a1a7c17994d52e990f8e12786a305da19cc9bf8853120a0de437e92e48573180495641f58916093c3b286730d460bb4999890511fa242441d88b7118e4a5c3de84dd05720be41f1920b078a0f0407484b7044a07d2174c2e9108522d651d887f093e531243fc0c3018a00b4a73487b8076010477f8ed90eb63be23c4c68f0cda4bec13383f500711e1e01d803f008200f47e08e73093e3efa32bc1030a1d17562c4832f87464bd4487884f0f6e1dc437e890c83bf077c49f832f2cc2285a298c3ad26850cbe52085890cfe00ec020872f0eea2414481887d11221224298845724de29420efc1df148109de0f592f283bf276453981df0d2a1a1c346897f1aba175452c41dfa76e29dc3528591065e25fcb308a1703be129c3c38a590f5617546ae41df8d0600ec01f8657140609341d181df04ed195e01f8041007a0e3c4db893f0e6e) (ReplayFast.packedGroup 6 0x6d406d81751c8517460c7819b1d3d099e13380da8b870ee48bd4019acc2006221cc91906a100663b185ab087205ec30380192e1a136200cc43902f615cc22987630f4e168436280190b861cfc9bd87971f320a043cb85af07261e2c40684f08b8728eca8b44398ec616ac21c8b4f185110e63628393169e1d8c21c8453137a53843e086b9166110e63c585af0b4200642e184390f321e5c3d281811062174480486048f4b2d3c3b187a50a065644b8847a58ec610e43cb85c30b5e1b141c980190f1617447b292e9027213c221cc5c305021e2c41e85d10b5e1b142d583930ec6006421c92e90d821d8c00c85ab0b5e1e2c41e85d108720a445a787a50e2a45aa21cc4391fae20e486845c39be61d8c5a785c30d221e648b54df38b424dea614d70d0d7e4072598c69122d526de22e8a2a901b06cc09c8e4125d238f23b1c76302f6168408dc11b02651d8e00c85af0b421e2c31f86c782262b2a302c7a70b421e2c2ae811315f62c1c5878b110e4a512c585850305065c4200ccf51003113c60898b748923013471f4433815210cc9d9445d88965d821c9c08b136d0a563cc81b481731cd44c780b90732089e18e835281731cd44c781e9073100665a787a70b5e16ac2d086c50aba00641468285053202e430884532e7a26f42b9874f194e1ae441e817b02ea19b4302846d2582117424892c71f323be41c6934b044e3b0c3c58294844f1e2c7d38f3f0d8e1d8a05cc019051a1e9c2d785ab0f161b143028c290172026cad68f830f2e1d3c78185d12bd23bdc7a240b98f4e00643028c2905320a14149828d0172089c38c828106a5089e3d3873f169e16bc2d585a10f16157411387991c82124459883931df22032113c5af0b5616843c5855d2db620f47cc85d1036e13c205cc7a7003218146148299050a0a4c146839901721c643cb838481730a042d785ab0b421e2c2ae80b902ea089c3cc83ad264e0e4c406c5d109e33d545454227adb620f47db81b5151502e614087a70e7e16bc2d585a10f1615cc225945f0172089c2e886651eaa13c4720880c98530a641428293147657542f583990e2612443cc83848c0b37cc00c44f189e215cc303808b085618140a98033042e30a47bf8e2b2766058c70f4e2b80a2013c8aa4c299ed63e24b2490df21f641bc8818165185118162788604901b13c42d785ab0b4215cc3038831085657c42e882270c0b3bcc3028f7f038220347ba87c48c0b3bcc7b58e2b1f12181487d4df3969e168405f80a30af52d3e04280810ae5006600c85a10e2215e2513c04100763b324dec4530c8a26de0438572803300642d083da8ba3044c6f943db8e2e15e200cd66100310a560898e8716ad00662d080190cca15ea00cc7a70d8a1e942e88e41073200642298573010e5384322976b29225dec01b9575290d00662d094990f4e0e6404d85a100320a542bd85a11f0e0becad88fb2852b168436280df1f250a060c0928f2b6100663d3839905020a1c7f08019144e07a49fc83db0a3a26f200cc281052a1e943d385af0b42026c1cc833b03d200644c780711df117463d28e410b561b141c6825b29a24cdc7398b4f0ba2114cbb68573010e0204a7086450d22523c0f58a2b136e24041ec838a8ba31b1406f83670b423e4c7f084650031037e51092390ae500662d785ab0b421e2c14a82871fc20e4c75f8fe708d6037c08985d100323a6222ec285053219b4b77829308ba026c7ea83989fef5bbc7fb43bd877a46da12cc25912893ece99c83529f273e1c2bd4f6d851e4f62113cf6d044e4484115916e9f133e248824edb91ba3e7c0c88e829d0f0bb474c4e35895a3e4a719ce9503363e52716c18f03223a1a715cfb321fe3b6c88390210a7a33aa714ce351c5a38cc714818f1c553a5e0cf81931d2d40a634897509403090c50047638d8a0bb43b1501daf4202fa05cc0b90176081a80ac347053d3d967b291aea0172a3430b8a909fd73fac0c7909495172a345458a89150a1b845485009a1d647e40ce8ff2a003197ca554e798cba583231fd0010c7e06740cf8e78a0033abc8438faa83730eb40dc4daf8c3e185c6d74ff788be02fa7eec6c51fed3ede47b8f550d923f74b244f559eaa3edc859818f20193ede0ce81931f453d567b5906f032e444a1c9d45f07253bce7798f549d773edc75d819520dd3fdeb3a92b89fcf11142134fe18502525a759c1951d653d165348f449c8305d47204f45a0de44247a2859b222d2d3e0bd943280332d3c1df945d00313be63cc81b3075e036c12e94069def3bdc362863d1df13f5e77b8ef88c0b11d488196d120dd17462d785ab1fae17421c9d7870a060e4c3024fdd8d920efc1de91b29d3323dc74c4fd7969e3cfa7eac91906a53f4e79087e49fa32dbc1d18b829bbf1a7c6ef4fcd8d820b725f4c2f317d13e1e32f93d288733e1cb244433887210cc9094f879f0e46aa7e1c16302d23f7a77fd19323493b6e7e18fae9c3f3bfc76d4e199c3e59a470c4fc3a1b20ca485d4fbf82c64d7a7a6c051009e012c7a64fbd84765cbc1854fad850e0c2a75fcebf1f593ee6919842d24393e1e1dd91d49c7f014471f4f559eaa3e1c0af8fa89def0ef41df91b890ef3bdc43b4f6d844e3db277bc15d02d240bc364903a9d9b3bdc7664ebf81e23afa7d6cebf01ea03b47594019877e0bcc00c442589b2)) (q (ReplayFast.packedGroup 6 0x28c2a780de83735064160854e80230044007801928ea11840dc92b10e2a57a475341b9801e11842cf80112ab20064a3a8fe70b0215740dc8595095702e45d041b98d8a11842cf801103720064a3a89bd1662402c3d2924c88c306e4007801928ea1184255844f0c323f9c26684cf11f65e0405f46198032003c0dc8461002251d4255844f0c324ac435f87152bd235bc47d80be8c3300640dc801128ea290a255c1b9003216e2140c76321a506e600780ff02fe00440e340b994ce371c6dc401180321b14add828101be006400887bb001e12ac0dc8019002202e4ba7850787360e64149835283731c7c9fb40b9ab760eb405c81b8854307ac2f740118b46006400782a101fe05fc25595bb28ea1e2c3628393137a16b42b9830f089629c43ce870d07ee0042257c0e901ea3d62008c01113b63f747c2924d0b364972255c00f2e1a06cc248c5a3001e03fc6ee80bf005e263a230c1030b710a86add81ad01735c14ac640119c56387c0cb89da801f003ca54800f02ea1b1400c9475002226f4add8393169e4b242b9844b095e576c2d1879d0f461c34a9581af061e5c5472f8b310c0a38d47158fdd05423d92007c0110b1e118405c800f0d8a0064a3a8011137a15741c98b4f01be16e4188936128320b0434b97c10a9e1c3424697150b7213dca3a898b15151186008858f003200443629475137a003c05c87d70b7213dca3a8838817300440bf85ad0b465f24257400f803256ec36280df001e186400c86c528ea00444de858f2b7616e427b850701b606d40188461075a5e543dd80b90d26513c25540b987360e6434b8a3b0955003e30c80192b761b14a3a8011137a5e047f387d7001e167c1c995b11d2d003e30c80190b7213843629475002226f43eb97811fce124471b95bb0aba0e4c20b97950432056458a800f136e4ecc05c91a9077e47424dbc03d0076356a3ebce610b3e262a30cc5ad003256ec3629475002226f423685a32b7212bcae6879d0f464b343868719075a06b49c981c50c320c3c1858ec104760e64afd46199c6a38ac70f81a11446276cba487d71e5228744468f02817318a430c8b2c80234edc362801928ea26f405c8393169e0c4406f86c128320b049b080112f821c344db87191d3229a490049b7936e053a4bdce4328324bfa05cc0b91e8600642cf897a9e871b1405c844f169e143a05cc01928ea1b144de8019002202e47308a7e9e471afcb1b4ba1974e2e946e28ba094df2d3c0e34a2381da3d0a212c0ed01de467205cc5a301710aae0768f22817316b40bf8011003251d436281c72eca03e41558e351c56387c0d0801928ea10947f38011017252a450e40b994ce11ec575401181720064add83930d8a037cad880110f7502e600c86c5169e02e4227859f0a1e25ee958871724fd02e600c94752b761b144de80df0022377471a8e2b1d7e181473081630382202c9db80b88543058c0e0880b273e3c2c4ed95c717ce0c941358394817325ec1cc839b064a09acabf40118d8a0064add80df28ea26f45a783931bba05fc2d685a3293e023471a8e2b1c3e112c0d08a6f24563f74a2780b92f9e288c536918f0542004454d40b9817225ec1cd4ea78b3e1092730ce610c09173e9eb85cf1d4e3e92785c3ad2fee1e8c38c94ea943b3ca482a8f0b200a48d49258a1d1ef107de25c81f69cd319cc2ee92e49c6f38dc7344f458b12161c5c84e9784323a5a79fc16302d23fa278bc4bf1eed3c0e53384ec9c6738cc0c8818f1ced3ace85a900f032a3c5a2e8ceb31f3617448334eb39d6617440c88e7e9d673acc7d74ed9a79e547a74bc6051c6a2c5401d8e968bc7178c3364e619c6a066c715443381de03d40748e60801f434c7a39025001e430a054c0a9276610cc7dc4e9789223ca474b8ed927653be619b819720c5290e41c819d833a290c80781931f4930a634b82850cd912b625693dc966318144ed8b31031e30a277bd0d3077645c276dc69d0d462d6a46ec8dd06e6064c0cf8e6e9c6f03c471b419d9486063c0ce90b49487290c8384ecd832a065c7744ec3832a3bb2754c69705413a9e0cd8ea89d330e6c1cc82872b620d4a74bc15d02d240f2743d05d206a1b2482a434b9d860d2a541d19d22b6471c82a8f7901ce2a0a721c2cb25fd390640690e69c7f03145394e3d831e3fca71aced31e361b247854e2d82ea48da715cfd920261b248024e25817e0a64b774e1fa492468c364925a9c27468c7ec852b231d37ce1468aa499774d940c4498b9c4a262a614cfd90d92404a1b9cedb06e530968859005031e42aa598c9db0c0a063c8024831870e0e6a3b1cfd9031e420a31fd0031e0e06548544605a566434a19bc19d03263e5a0eac33703a90a562328c2480331684a4c85a10032046e0bd811a8033006414a863f2b1e181414ad4a9052918fe5a785af0032181405e802d106118161c98ddd169e0a540ba808d0b42114c3d385af003218143b1839b0c7d0a5614a8a8d8f1613c241cca8d15122a1c542824715210a565a787a70b5e00643628f030ec604e414a81b310720e6c7b48031005e29ccb88945b137a1812541c15f001d20e670981b2854b12bc0188461054920c665d81b2901b3a5c77481912131076695681d906a51f0671687c11f4512b671a84ad032239d23e0c19b1d4d1e9654284e315051d8e1d6934b036e) (q (ReplayFast.packedGroup 6 0x3d362d285d09e8f161c28881290abe14ba4fdcc7d18e630dc2c389fa99b7336c1348c7a9e8b1cbc3968d7e99730bcc2ee48b1af3a22c4b6a43e387420f8a16dc2ff271a0b6c65c970d255a3e1a7a1c5e5259a1cf279ec58703eb0e840fa425d88ca371c12e82589e775bd4a764f379e264bd2795d0d728c20ea465c82651e553cceb50933c910b03a4442953a9e5b0ea446d4f2b88d611a4a4480389e270e7c46dd66312f1234e8fa90470a7247fa417c8d311b6213c41787bd039d1cde288873689f3184427c48cf8e964f8433c8905120658f446188af0c2a3c4c4674f2785da3c5e30b8e8e8e031c0447e437d874e58b41be4f138a6a1d72719c7650e5e1444a5797d69c4b38cc7124f039d62173a77cc7250b82079271ec48b03c9201684e8e3d21d51cde39b88049def441485481911e0d3afe35b82ff2e1d23667fa90ed031e427a421c3a710862362758c3730efa29ca73dd3ed21a5083e10795e0941719cc3bb4a03872223b23c9c3a31efa1e4a38eca0b14063ac40c78e7a863b15e49ba87a50e3907a61cc839b063a07a41a9471da6ea1c7275ed5e30a0d38ae7f0835293db27b485b46638e361c543314e259f523ab40ca90608e3b0dcc75c857a8cc71c7440c44df8cc6208c26f44a38cbe199437540bd817a389406240bd894602f24d3ce2b134e38d275cc65f0cca3fda757c5390a6a407a753c223045a4522752d60129b62eba74cc35b16fd3a5e1dc91aa8c7718ec31c808c9d231124bb04e89824200e2377c65f0cca1bba742c43f0876491a717d1b5219643c41df918286df0dbc01895668257059c0954015802a5964a9d425988ca09646e34091812238ba738c84906a121c630f88709cd74ea4a9d4e619d5e066483142a18d220a820e9d66b03a6562272fc6c314611c0e04297d285bb1adc381421184220b72724c73f0e41388e3958e229c6f1c94a744e238e8657cc3af4e1fa882316a402c31510092e165c38b8b07d62e123b7c6810edd3836355872f2c790fa636a83e89b8f1a2c9974db98752260a6dbc65f0cca1bc26d8d58f28f5079e18e81e69b5f42dc78c819520210d5e1ab974b255935be7fc90a1032a3bc236ec3a524ce5102158c6dd1f6a3ae40ca906c855b35bc15682b11e6d35be79d82af20ed339e6738fc7055e3c9a6adcf2d055e3f2a36ec6dd1f42064474246dd8336063c75243bd8f7e0ef486e43e98dba19b21dec7bf077a0fa2614cf33055e40b25f3c42f086a48525d0c6b509bd2cb659690cd01da3ada596c0f101d63b42545c453089e1bca183c35b19690c16029805909b10c0e182839c86030c04181808c860b0c14183808c94e30eb45124a6f8b0e2e32533c67f0c15290e1d083789447161ca15948117f1210e93c88428fc709343f14a1d8ce258a22eec6730bba5802504cffb1dea0654851447388e63f624dec60307312656b1c8994936f49bc938846b01b510b604b8624881f0f2c216840e936b116c9fd49a7832a276a4cac0bf0147028c93743218e3a0c824c6c0e50381262e39293048c4b03cc31248e58e8a2392323c5850c8d23760de88dc930b08d4989498182c63d5a4bdc6791d1121de5048d0c907303ac9bc42e98cee0ba220fc6751369046608c841e9043087cab84513874a144a3ebc15b2bb90b0607f82c08f9711244d3473d8d6a1cf23d2c71701351e465f0801c8bcf1a0c2f342b5809a0ad2399c7390f21196639986588f471c9c3e54209844a08223cec69d1c19140628089848d2702544c04619812a2632301c08d123226ba05ed6ef017914be999872f0a5d16568cb83b92389006631f84bd0031153e02c8549104101ee03d8ef7231113363018994802b025c00a44aba9324fec2bd449381de3d4a05ecc29017912467a28b990b0a2eca230d20f239a0ee48d1441388263592054cdaf0151105e97b930112e50f6e1ed84170326067c7524417a0da066475c42fd85da0bcc5ef42fb85fa0bec0464337882e3eac19b8fee882f3be4873818f21310f6e78990b1032244421b9c37311ba0f6c74881a11f210f6e0cc81971ce10a56338867717f100667958e6b032a3cf2007c00f02f6006435f82950ae50d1675e8e2281bf569ca21926a815336dc6d840198032003c0bd8345082e4b2436294750152037c4bd8581169e0e4c7f3855d062212aca46940e868b006405486c501be003c0bd8a6e81bf56ec06f40a9acc22d3c007817b2d0e02a2160d4b72bad02a6007817b0ae6112c96486c5003251d44de83931fce38d451382c10c0a3afc4ed819110721814a3a95bb043259b47ad836d10ee2c5405442c1801e05ec00c86c528ea26f49648e490b460f6c04d41b9aea218f2008cf17245d003e00c9475002206e40079705295206bc753400f8032004416086c501be00643629475137a0064007801108c206e42cf82c12b1a0d2c4ed8e2b0c0a12441a28be68923006400882c1001e5634a3a8fe702ea11840a9803304363d3424981b90b3e0d2c01a95cf1c56124430244938032118436281b90b3e51d44de8b3089232c5401e8163015111862d181b8858356eca5441b9802205d49648011037252a400c81ab0b7106e60dc8019002205d43d197c914e106e600881752592006424885b88023003c00c86c50022118416084a3092606e406f42c1801e004436280190202031405f829104fe) (ReplayFast.packedGroup 6 0x1c261cf93f70e4a150438487378b0e3442384d3f729fa241448188c3112222bc2bf86271a22197c15e8d148a83313c4588d16884f1ea4add94751bae4d0c1cf871727ee0e5c6ab85c10d4e346c6298401849e22c41bb86fd13c90e5e9fb8d2b0e4a349c687867f0b12170462386a92e3e4c7200dc01b02290c5e8f391b12be2109a092c6ad065d006e0928d0b024a359c0928d47024a006cb30874b1a5a347435593a30f2a244c488890f1122213c28f96b11a76161439b8cc1062e5f3460043179a7606166b18d5107d623e200dc1251a160ecc0928d671a8e31541cb93a30e961e542cb89131222210c7278891115e006c22c97a72f4a19bc69d8d63198235442c297788037006cb308daa80370e5cb30930d121e213c48888af1136165c6378dc1143e286c1d1920b06f206140c183171b4627ac2a08401126a101c00d4397af1637946e98c7f0e8e093c1d3955104d21e3c3848cdf116620b444788eb2cc2372c6cb858513d620dc61388610c220e5c60c4125824a59844088d891b0a35c439785870cfe1dd44818891115e363c3a3855f24d62adc66582211b192046b308d0119f6162479d8cfc8dc3165c1f2452d9ada1d2c29645d5afc24c320f5c1eb09dd14b662c8a6f1ad5049609296611a92344c33f8d231a8a1aac392874313490496b3081251a7a347c39785870cfe35943ba89031e8e2adc44888af012a21146a94125824a59843a586e10d5617542cb86ab0e9620443a58da1074614b439288ad1c1233346ce97cd18151b86687867f0b1253b448289032782224469086e11a560c1c28888611c2e23e404a8d250c220f7cb0548458d0a0af2370cd210e5e1dd4a058d2a87cb32a41f0d2ed29f90f56355832e824b049462583d51baa38541d08725116259846d643d5acc2079219fc743269d0796533890b1b35049609281e484431a14bbc41e598ae243462341258442049444c833f03ca0f542c785052f0a16cc0e1884483cb07944f443d59b8636946dd81270742161c2af865d2fae2154370890319aa36f46da433f91321ac41f0833f27ee1414b2b959307a90f86358812707c21c944e543e19c0a1cbc4e54127849e370c6d287250abe0e842c385112fae50244818909112222bc3de9323106e4d041e2861118220b94ba34125849e04945198a2f1bce37343a387250abe0e8428885872fae49a4a04890312120c5c18c8185112222bc3de966111f2069499187611b320f941f08127078a0d7c50849e99c0a3be46fe41e58e5e07924f2c8531485272e1d088b083cb28140f2490d8e961aac986890f0f6e5f5c19785892cc2319244cc6af049e1d2c1d3890b0c162264aa882690f1e19fc33c86fd11fa1dc4b3085811b3a302c9508ccc824b242c305867f024908861108c4718ae0ecc3a586ab261a165c48787b727c231341d1832f23b216041cd839905065984bb54221844234f4305867f1ea922c62c48e3c8443242c0894115822a08846a38d5f116251d46ac8d631a5a091c69d48b18f161ece0898d3a896f19d409e88d126a1088608a84b71a020884add94751a8619cc2fb96d5120a22dc6a086170ada312a2fbca5314a2324c79e8dee84431e2c11081131bd908863c585f7075e20f40898def1a461a8411045f78f1617dc4f381130f6637bc110ca351bd628e411047b393ce374463a8f271b9d17de3c586b90e9e044c1f18c8282930bb40a481f4896f045425b85f728ea3414683867319fa22c468445f78f1617dc0898d808bef1e2c33985f7075e20f4682811319fa22c46c145f78f1633f40898d8318b619ccb6a8905116e0bb49a8966119f512de08a84b71aba17dc3d995bb0e4a31446aa8d290b8259840f28d188f67045425b85f58f1617d22fbc78b28ea17d60898d36896f12cc3c584b7027256ec38b93f70226344469a8d210f6634e225bc6730eca279c2fa96d5120a23f44619297096e311cbce8c4e896f22dc41d824f07420bb417c851f1992547c46384b71a4d17d64f289e918a63cf469c44e793ca27a46298d1b0b1207d2259d4750e9e04e435c878b07c610160898c48844317043b286730e4a185c3a292e51d1e241448188c3116e22bc2fb85f50d9658543ae8221080a139c259816d0f86231c412824f04a20812408c3a313710f4ebb59491006200dc1e989448f671624271879c894b47948f18539207d0e5e51d8dd8824b59846c84115822a35246a38d431a021a7c69885871a8a1d0c1974115822a04946b3413da52e0e8428f84a4824b358469786731a7a3d1c1cb86a10b1253b427189050bba21f4179867d07be2a7c4084115921a342c3d68d2d0b2e4c348ff891312220e641cd93c1112222bcb308d79022a35746ff89eb0a2220dc2c288610c2228ec70d4115a61a244c45b888110fa24442cb83a30ca21d2c22c867509c6267403e9351139605bcbd584c500a2101c17a82f704a6094430880c914761f746fc87b32b56144409e812503060c6408a4d799b82368c41b8611147636ca4e5c3a3116e20ec12782ed05f25e9425b84dc921b1d2c48689cb0ce61a7c67e8597046658f43978d82939735e46c089cb261924361d1874b121a50f469486ab28d226e433f96611b3d24363a586730d3e4bdca34890f0dfa1cbc42787b7121a16247aad6611a213d4e33992f70c16243c3db96049e8f35946618f471a79)))) (q (q (ReplayFast.packedGroup 6 0x161401040cd85da03340928675027a138c2ac42119c0a370c6f381130b0a19d409e84e3289e21e41958e20808b2484b30859104220e8c02282592b42097c52e8913121e245c419884f0f7a073c5ee8bd92786161422c84e3147a2fe212fcc6d083e2f8a12cc3a304b229744898911122e21043de820d186a30e42c2845909c606c451e8c3c84b330fc64987c9190d011663e8c73008a2144ad08c3684230e9c12786c50422568418582ed2aae1e3c1e2882d11a2097c1be929304b2165c9a88da884bf06f40c9819111ee21fc7684259982e309c6ca4211874e093c17695570f1e0f1444788d104224d44110837d0662064c0c78ccd034a333a110cda119a61f246d44211874e08441be83310326063c66b81a519b108466e48cdd0f923742022c04518c508361d18743062a1cac1ad929b135904961988ce0819b0cc466a4045883e2f6a00dc0cd1a16011400d80cd0249080e8768eed0322427a092c78b0f6650c2022c0cd0036049498480450b4e5262022d30909f61b0c06a84652fd6016402288fb04424a72022d7eb00b20354984846509be359c69d82031a3a161427e8d5f0cea1a7c27f84e10d8608343d682590b6e098c46886cf05ca08444a281b3008a56b405e88d88423097c1084263922a29746b142598b3e0e4c4c7979523f614240f4420da746359a0ddd5ad0b9d049600d80cd024a138427e84f72732357c68e8c550cea093c6b386ad1abe0be43c788d08293111c5004125803603349cc8d6718aa04940de81c303da0ecc0dd81490b66163c68e820d13320aec280970d259a0e6c771420d8d5a093c6af82ed2aae0f120ddc1c3038a119418285c50d760f6426b80d10352106c20a81bb24fa59844a280d307f2083438887171a3a3b8cb7895ed1379088601b8944824b4e641d9812483db16a4a4c41e5983a0a7a0a4c5a3293104960db81b52b5a034c38e40cd8036033409281398f5250c2092d661024e049409c8d07062e109c4828903106622444578d010e8e13ba09cc78b03da360a092d661024a049e09c95bb0e2e4992092c1270292344c2c48d43024a312a0a4c5f71ab9049e3c5812703ca16240a48d3703db044ca184149a9da241445b883b0cfe12cc0a48c49145a313a0a4c3a10d460bb40a48cc913b107966228d19138234444e28f3c824f139c6ae41258e4a4b94482883b07421a8c4e78148819b006c0668125024e36246c281130a22161c6c797d7120a240c9e08891115e07944f588371ae2218430884d31b19049e092801b019a13f46a49309024d079608984f9106d049e27e83050d6a2664b3080d103ca1c9409385892826240c45781ed1916157c08987ed106e328430884d283db1624392941311fa4a5c48288331ea2309cb6c927d04b2147428d8c2117da5dcc2af87ed17f1049e6388da50226049a0f2cf511c0a09546578dc30e5e19fc3ba8905106609646138c2e824b006c06684fd024a4c2418b83972cc207b42969413120623f444888af122a387c0f28b8d18b907965c68c6113d62adc1ad8c5f044230ca092c01b019a13f498483b309fa0c144cc82bb2cc20344b869575024a0794131412587460c143a581ed024a31147a88ee304b20e6a131cc8318ce324c39797d710a219fc1d18743120a30ec99589a510fa025464786530cc618c412c8c8d0c8e2f7a0f6c58129310456392875c819b07b46b081ed1a1a07b400d8d490ce612c44f989f71a7a161c505811303ea241462b887d01aa080c3618d1f2fd64c24aba84e109fe045413182572ef6354c3f683eb03fa18843118561090603347b7426387360314bdc8c02822b14442c388770732330c72691ff0252045471941ed803607b4683846504c6080c361930909c2350c3a58d371a321cbc2c3867f065e1dc4329890510fa121c24080b107d62ff45188d4c84c731444858d3683db006c0f68d010e9614dc10197eb2612208c98484e108ca1b0c34f82630e5e3d146b58a310b1232e46034263a6121384bf5805908ca1b0c06a869f0ce64b9495e8905073e22dc36782e5104e0b7cbf18263128914de20092f71226243c45b87b725ca1cbc3988f45198e316c2b68b3f0c2228ec6034401874a310a0f6c1ed1a621cbc200852f8e8635120f6c69f0ce61d2c2978203134a5fac02c84650dfa1cbc398872d0a6e23f499985810b1249fc141898f199a367438f81ed253914de1d195a88a5f0e8c7a944ef988633fc2c3855f034a23e441b963b02520f7c3088d0319625244a628bef2eea33ea213d7370a2e161c6b544018d3e19cc4d243978e861d2c6c343178e5e1c946c1418587464bd208ac5370a5d006e08a801b0f52375c35995bb28ea1c3438b83971a16351c6ac8c5527ee34746b18317112623cc2bc857f1a76160432f82bd03090c5e69684091ac61aa42e088c32d62239c3138c010c223544ba384ef14760a1cb338316872f1ea49a1839f1bae1c5ca3a95bb072e340469193f70802312c39288b11a2510066498e0b1b521abc2e08400872f1ea46eb87170e1a51d435993f7072e341467e8d0919f619fc2c4926d120a21f4461862711ce184468186852c161bac1ef9796872f375c38b93f70f524d0c1cf870d28ea56ec3598397084e1c942a085c10d4e1024384840124da241446196b106ee189c4738bd7049231343088a2b2e8e13bc92f828723cd) (ReplayFast.packedGroup 6 0x13f41828f33073a262214dc2df197a0a6c171c74b0a5d0a6e171890f0f6e0a6c97242e38d3e3cda16fc73105be14bc78992bd1a850b7e1b3837105be35741ad8993239d0b7e3a587311e264af2129c25102de094c00d426989b64b0c634425384a635841b3841d23623ccc1ce42538ce63d1c6a4425182de006c108c7ad1e6609a20c1c74b288231420b7c01b0e6a060c00d816f0422094c6b342119ace351c696859706ce599c8e7416f803608440b7831b2cc25464b8c8251120a20cca614251afae09446d242af985a0c2c1e2908303221d8c43f8ed282df006c0c182112a320c6cb8c966102de312c15797d71b3609462c48250855f24144198d13184e2fda0b7c8db073e546418d97192cc21d2c0b786ab261a165c48790b70f6e26e41288589032631942898c0a84a31dcca768c0a82df236c1cf951906365c64b3082af05be5f5c3978587137224140b786550d4a21f44198c6317b6196463c85e718ed084610881830036598446d839f19861cc4128851729623692128c9090f7a0d9c20e90930786063c0c881bd1fd24594770421180360844b3088db073e0942110c2ff0d6e5f2a108d66111b60e7c1d4821082df1ab4691874b044205ba0d3c3a526d5060e0c1801b034e381c129c31b2a325984b8c8d2d04a6244c4198c0118aa0a866138d1c834f006c0c1831b0542010ea8c81132cc25c640d38c211916162402142a18036060c18d82a105c61aac18b96612e320c6437b8bf71a265054625431991b60e7c8f58254862f4c3448787b704ab5f5cb3082e90b12095445c8c0a85d31dcca7e94ed181d0836beb8c0d266608342c49605167e302a171cd2306361d2cb8c82af0b0e2e3462342df86e25984b8c88db181a0e7c157872f0b0e4af44ba42af98262cfc63942a1830609dea8c801a8307060c00d4269873a098eb3092952d32262406185a92e5229ca12cd6612d32262439d85a92d1629ca0c1c18304b1097e355840905c60abc2634259acc2236c703839f1a5a094c48b87bd06ce599c1e182590b2e351a12cc1bd211e06440c78edf22ca3f92129d30d1a8d060eb3088db073e0ea40c190f904a30a6c35582510a5e51a433f89b91b350946355829b261a05bc487867f0f6e1cdc3b8418383060846691874b04221924110c67f13723642108c29b25c605bc48186ad112227ea106d2e326661cbc2c48d9e839f3d341b941a7822636920c1c1131b9905be3a5946880370114066801a824b2d3ca1d40cd8b225262022c01b276e0334022801b0306341a066c045003603346c78d851afa1644089974f289e35c40d88d8c819b598400d8045019a34042cb930d122621f445b859119f619d427197ab0c22138c22c8675024a16144fe8d83131e07fcbf48d7f04ee301a092c48724b2491405585b107b503366b98d7513f235a46bd85110abe16142c88283034e263c6bb802f00661a3439c84a7056e04dc1ca8cc5054204a4bbf9006808b006c9db80448193586c6134045803601142c88d3d0226507a022c0c9012a164403e95a1008a35743a183a30ca234a435592f512262ff4126838326b6346203ec6870f561e02022c0c90b225684022869f019a0e8c03e824d0cee0bcc300882f2c1e555c36783c5015612d40de83da80fb1644ad08bf70b22568406682a700fa59845f840cd9a460e8c3a592f71226243c48b8833109e1ef40e78bf2819303343b485910306357406491dd1c02384467b974f289e14443a3855f062a36fc70e8585105103260c18125019205bc67641838b221eaca0f416f90a23572064c5910192507c3d58cbc81930324092cd211a6232dc2c8941f0d561eac9868d5d1222245c42087bd041903360668591024a37c470a8cf1022604a41ad974f13de16146d641258b2234f428881250abe044cba7944f02de5f1466a81a719e905be69e8769062a04a4092855f0e8e14442c887a302265d3ca27883f138d04962c8828314f233e44c7811300665d3ca2781371b8638841ff8af0819b0114092816f2cc21a7c1d18a5d1226244448b88410f7a08340c18ce3199e06c42c28459019a33aa0c1c69f074629744888841122e1ef410682a700fa32ca0b7d661054e0e8c1108d4500fb19d41d1816f04a2094c27184590d3e1d2c2cb930d098a244c025887d133a01f40c183190f25049609287430d3e0e8c97b8911122e21043de820d196904966e48cdd1ba203261d187c880fb4c3448988b71102165c3a584e300fa4d44262840705ee50a406440cd89c628f2022d6610b2201143b480cd024a32ac64b8c7119161a1c3d585110b0a1e04a278caf012a32843a3855f18820c544144125819a1644022941f0b221eac6428d5d18f63244635855f0b2e161492785af169e0c72066c045019a16448ee941e819b1644a0f86ad074e093c2c887690f561e3c3288d5d105a223c4758743269e09a448785790af64dd438887170cbe115c3328369024a0844ad08bfb019a09642cb8da7184e308a12cc3db2bda27fa108c3a70e864d3c489826919b6334467689970b0a0af46794125947e3394b5282ef1be903366c98c271829011602280cd250e5d3c3bc935d1a7903360228591124203346408c71195e322c08981b1289e3282066c59105da084406695a1024a12dc1d08da51822044c41782e9289e187c6da4125983636646e680b10226)) (q (ReplayFast.packedGroup 6 0x3af405180f7013e5c342e385810f0e0a1416784b1298e5884612974108da15bc5998eef01ea40a410e863d16623ca493a8a63009a414220ac3a9019a052c93789b70a1a36da1bec4150e325c641be4221ab1e5c3411093e32b1915169f590e08a83052c3dd42118b3a0844455437da53e503c2899517082a58841be85548a6f1b2492b452d82be54b20cdc19b1d6913363e08eba86fb1d4ca2843219f1a063c80c429f83223c320e7d0af03223c420a5c0cd031a16a41be8509039e1b7c36b80cd099a29cc7588e29073a0e647b682ff0b4214b402a814d02960c0cbc4827d036e0e14190914484fb09f4143837f053e26fa296c1b30aaa285c8a244cd8a12073c36f86d709373d44241c10109050df6066837d0a12073c94f9291036a06cca8b85550dbe1b5c1d984150e2a4514167825b128e503a241c2f122d50f663fa8046839f073c1ec43578206126a142c1b3036a155419185c7059e578a0e7c591039d099628a855506ae155a0e7c0cd24de11ac2349271050a14242418055029a4a7c01c85a9039e0d9c53982b1095a38941cc830704ca12f40d783bf1e3d120e93785150b4216942aa85570a6e1bba1abc75311c50a162a08509019a5a2cb8683570efa0e741498285073216a42d085a5036606dc0a6837f075249bc4cc846908d61bbc01c81db099a5a443a995ae86af1504b45850906fa03342a289890a5a49bca31927108d2568c45d8483125640c41ab45458a120334937846b13761bba2a0d6390199028e05189ba8a37059428d45378ea6111c471452f9d9e41fc0c890c88a5b58e4bdb451b82be3e2a28cc6691d71144e94f81b28a1303340c6837d0b221eb2280c285053219b2191c5190646048227fc70d0e22155a27dc0e909f312f4a9d42e39dd20b8c84c44efa01a4944293922485430a8465b44e7a86a139c0cc81971ced139e74a81a11f29137e3a187491aad134e720880d1cc1131e87981911de113162a48544802313140084307860e34aa262c4b9097a3dca004c75b0011077e43d81de8337066c74081911f39066e0cd818f1d4112d64c08a19096912de10d8219005e020c06d445b88b64392213d0e5084e425a25ad0db02ca05a47d844b3897a3dc214fc29f2552076a241d58d2f4512067f590e288b73fb484b4007a3aa3a5c003442783223b9a20fcee5212a0644871431d9ece0c72200c3a30801107611b92da86fb0334938837c880f185c30f8c9886fb0df43c58113196d0f660c680cc86fb1e9c1be438388761f1a1bec407253e0d9c1ec878b07060eb41cc837d083742147ed818f21a9101e1ec80cd0ea2101c1d68399082a06cc7cc8a72882b503c09b95172a49101e1ec81b487b710ec2b543d9819a0e5e2d4818c870722fc066437d82260a821b4cc65190a138c639431d84b61a5473c90010cd90c668f9853b20890c5e17685dc85e3040497e95d885c706547f742df9e16006a157cfe92126065477042a9a13e3b0c7fa40cd81920332150c35b1a7108463ef9712819b08440668a0c8537065480341a788ca49f435a81a70e3625bc33642778e860d6c18a83a32b5256d2134c3a912f1098e3a692e084b309841d48f2b070d05be00d816f075a1e9cb8242558d522392129c5350a7a41020d3c05300b22e82066c01b02de094c131816f003603340d3419f84aa09640cf81931d25096684081911da1095682f90cd03323aaa125d3770496067c0c98e94849741840cc8eac834f1df43bd87790f56094c1b8966111b615e49ba857b073e0ea438b866528922fec4ff88dd1326092c17192f7122e1ef40d383c51896165c73e425387221e141c8825b04b10336066816e84a30b9c61141a7a882245c3de83a50dba0f140d382ed1aba0d6c5f5424b86160d9c616841d1d9245b40cc907a83071cd4021416f8086032639a801a817b1a0c2e0824b0d520322021c01b02de0844021825111b654646b3818309fa0c14a8c83a917ca02541298c6f016232b464a812524fa0aeca4c851d0a3625bc05e957519124fa4bb985a10abe5f4464f4253824a1ad427e845b0d121cf47a185e51ea2106c20a83fd0eae18cc1344251803605bc10880432a3209446b38c5503070b8ca208913106659841508c00824b1ad4ac78f351b61010e108809502de006c0218125017a060a106d441167e243c1788bf8817b198c05e418385c6006c0b7827704a259840c197df0419049600d816f04a63d4402180bd89fa0c1435a846511b649f44cc94991312049405e871727de06b404d85ce84a7010c108825302dd060e7898183121e1edcb0297d71909060e0c18c4a84a7006c129801b04ee598446d9499073e16046069333267e0aba021c01b04220c6cb8c801b02de084402187ad2a320c6c04a829b09fa0c1435a82e306e21194b3083190cc625bc12a866d0ca62414342887d05522f7c6338c830c8e3232154cbd7055218b46268ab718910aa66368c870c8e327214dc2e30d5a0c62128c3a901aa4bc412882a883071d2c97b81828087010c10842538752035497882a91dae094611a94f9036d010e00d831b00850846128816f00360a6c171821106ce0b7cb3391cf06e2236c4c983a904a50a6e1288d6684a71b1446d927d073e1c4438b871b25ee512448b87bd28020e7c36283c513e206f43b18989247a173a128c25102de006c129829b05bf) (q (ReplayFast.packedGroup 6 0xb165cb8b93034a2e42156c78b083d007e00f82998e9216ea0ebc113162101fe0898b0e803f007c2dd85f50f59008e3d6878b140d007e2dd801f0f2a142400d87910f59007e2dd87ad003e1e442dd87ad003e22fc03f85bb0f5a007c3cc802307320cca011cf510f5a1e643a885152b9249bc4b189890cbe54041ce873f090212b42f5401f80fe16ec13a81d70a5e0b143d6883d10923d443d684830ba2185c40284cd07365c342838df30532548405f916b005e1b0420e8b5100460ab400f42c580fe16ec0eb852f0f5a1e643cb8f51012a0ccc4248819073615d42408f6d058914be1cc82a186ce1cf20ebc07f0b7609d415089791ea20c6c04a87ad0b021e643cb896f07561c842ba866d2a3219bc34c81d70906174430b852e854301fc2dd8275054117460898bac8907044c5d842a186ce1eb44bc896313121e643cb839d054212067a88501052615d49a38e48866720142408a7309061b24148833284eb09d42dd44db87462b12256cfad058b174416284cc89073d445398481100a120c3648332883f3a9447e89151fa20d521c5d30d16ed0d5634f874d25e90b1636484ac81432cc446c8df30b9d01fe03f85bb058a02843a442c5ab5a15542238264814301fc2dd8787058a0254050838b2922107c35f846502de136c3ae839b1ea21194424927d0e2e5b6c1aa85db1bd11d762c086111ea21e2c9a5896f0cda19bc297c75d04da14bc17486d382262eca297c905120622dc45786cd0d462d745ab883716b1107e20f87950089107e2c082c50c220da61b4839b083e1d743be86d305d2240c4578b75106e2dda1c5cf510c7a20d43a7834286d34d2ca8c830b0eba09b4297877d0da63a3c3518368858b3d44a07813700ba3e040448087010200cc016851d0c8a02fc4a2927d0e9e20f4ac3838b058a3e1c1ce85611da91eee84d84c903223baa209d4fd172d028643f94910e0620d4316407f8b0201fc2dd879508261eec3d6878b079e02823ddc5bb0a1200743d64763a4de06d432f84690e6311ac0a682b688271e5400d86d70c221d8c2c08731148e1a7c56b841323d61dca3d9cae5074e2ad23d1c7a315f9104e3988ad7158e19cc3b98905120622dc45788bd15924c242098acd106e27d23d1cb0516062bec70b8aea8f2b1cd43d64793822634423c3c7ad0b751e1698188bc8efb2e5c2718ba48ee75cdc3978725161d1d8e6ae8af3166a2c3470b8b1886d30da45ac8b531c2e2d723aecd5d17762f3c5d78e1717291d363a1874b177901fe2dd807f0e931eb436bc78b0d8d02860898aab126e2b7c4998b0d03ea2c4203fc0a100fe29cc73895212a5e0314a4896c680ff02842dd807f0f5a0e6ca48863d106a1d3c35c8f51012a1b5c4d7881906da15d471540a18b7601fc1cc87ad14e6028439ec561083502867a8967d2dfe57c406280bf1d7220d4a1b86910142561203fc07f13123d441c6831b012a0dc43d6934b12f225bc18587991ce615d433686990bb60d4ca9080c5056212b4136899280ff18443d6934b00fd0a867128113054101fe3d6878b022601fa398cb3b167a2c7c57c8e1716251c763568a4725e91c6e49d81f515611c561d18a808e131d2c39792bc8dbf2a4c1978a808daf258c42483988da72e9c2718b988d4f1a7c3558b0085230a44552466982262c4a331c113176901fe5ab8bb3175e01fc5b34659975652045d946558b0e282a048c0e301210f5e28a83d6891b123474842b58a720ad2328c1611335153e218893c87af0f5c2a74649886229ea084c109089e25c2319c1a9297118c658c8597160118b62c796868c4701740e34027804e01cc099410182020bc44a5422782c2509a109c8c5044e084a310c6b30a3517fe2ff863c84cf0e6c418831b2e32099a300d66d0b9d17de85190f503223bd22f3d5070fad073e0e7910e8bcb0644763429b9e1a0a6c85645c99d4e2aba2e3c6d30db65bba2e2c7431df915b605185619d322d8a2accb7f0e862e0a2a0ca69064514de87a8ffb031e428a156c2ad031e339a14fc29f2219146e37995c30de10cce86383331f9d1056041808727350c8e78d911b032242e2154ca75172d09f63a196190ec1079629b924282970894707405d86ce01740a58a0c833b03fc4ca40cda53e545ca07808904c9028e870909303223b8202ec0cd0146079402e819d073a0a340a580a3253e173a0cec0a300aa2624066c14b019a028c0ce805d020a0e6494f8995055106760a580a3253e0e6446c40a3819a063420a839900ba028c0ce839d0b92168c066855500b213fc191828f11b649bc4b194c904f910560ce805d0146070c066814b0a6646c48238ff50a36235c3fd88a5050a041429985a30b4e15548fa91ef07b62984a98419d9bf6028e066805d03664a4407d89b680bb03340c6805d033a0e6405181e58356236a051c0a300ba169c2d1819d07320e7412d80cd02960dc40e281c30aaa079420a8daf0aaa09944c98447134d10566fd805c83cb1a2c0f286f281470334051805c86fb0df48fd437f84b651f21beceed03423fd2142d09f1fea065c8fd419d80ba03340a580a31bf60aa207ac43b0a59028e0e2899480bb03340a5854107320df407a85cf033a1514051814d0b760174938830701a602e207ac0cd029615041cc839d06fa096c0d98ef3064606d41bf84150502173c0ce82930532) (ReplayFast.packedGroup 6 0x61653f8333030a244448788910f6e53bc57788f915e90616523829915c22bf4355818485334c3420d8b031122240ca7e41cd95ae291c12e835f120a240c47e887d1186224448a81cd05320ba416a863106d2106e47c930d16050a6652384652612135c34d86bb0f1a4bd43d9829911f22b841d38aac85332c3458382991615073647e8915148e073423284d70d361b0c53e92f485d31a9c174878c88270e945534387883a2caa13acb0d160e2b7c34f827485d3244c487887d0f6e0b541748af7160a19f459a42e984ba1dda16acaed161a19f457d41eb803e55d400382d50aa616ec2aa8a7f131249bc3ca814d09aa00dc235976105d200e422681eb07390b5616a8007003e0f7c2c0838712f20e7c1d48aa70e3a244448788910f6e109c58e8b3911f22c421c3c00714fd0da6577867d15f90d7e3ba877328790b5600380c284bb19cc33f8af2834b107c57940c98e862b52003c01f04ba55d450980c904ba16ec00f957514261e2c01b83f9010a113416a8007004606941cc95f10836201422d875b0905008e1cd8e3e800f0b5401b83f9089a022c044808509aa1ea42c080bd116a04cc1af81a50a3a1e5c1cd831124fa54bc765800706d21b2401142d5aaea00dc1fc844d0a06022c04484d512c626244b78979269654bc0aa87970f3208641af8387073a4bbc16a846b0aea3a221c3cf5111960d4c2ba85e286bf3d44a0280bc84bb007caba825d00ba010c2aa814d05d349bc26a80370cbe1c1a12ecb81003e0e1c1af805d0086186412e81a505d10d7e1c3801f2aea16ec2c087ad0cc60aec20988fd122a0d7c5bf4387803e55d42dd838700ba010c3ca926f0aaa135401b86850e610e1e00f95750b7616042ac8663099a56bc3a987ad0576104c47e8915095a0e1a266c581003e16ec33195750f5a0aec0928b730dc22dda209d4ed08250a8602e82a088d31c9446743d3aed60ffa0d2c3d309a904de2b08544806f00c401b8469128902f609b940f006a02241fc401f803e02f43d485ba817b160405e81a50b7629fc56b866924e2132656383b395aa1d0c392941311fa2454a208ac90d560cbc5538db91589069605e801f0b02030c56b8a7f0666069412c8af515de1b845754259948e53bc47e891507662bf4a2086ab155a0cbc12c8ae0876753bc47e8915120622bc523930d16061e8c2af8ab724d6184457f8bd1157906967a8872f148e4c2415d8403034a2aa435683a51c120cbc54d933d15b5069652394ef11fa24541d981a528822ab20d2d4ef120622bc44d88910a2206921d9d44115690cce5238aed160e2c3c33f87250eea23f448a930d28822bec9848aaa839b2a249868a84834b157c0d2926b0bae150a061c6690b7502f606180430b76007c2c0805d0c3202f487c83331a3a4e8c1d994911ac634ec6ac81cd1aa10ece9d18d1d00ba1864bdb839b1dc61a4c1d9874126125e7c4898d591802342c69685c10d4a5ac2199cf510b020ba426f9271084e23f448a9441070e0ccc1cf82da884f53f4a6d94ed1b410ba62c082e9120a23f49e0891509be51041999309070e0e7c1d197091a0a342467d942f0ec6340a1c3d32925ea1aac693433388024ca462740bd9ea2010c28a805d12f226246dc926f24fa232c1cf838d08ae1d041998e070ece30046ac8d1d017a3152199c2e911fa245487c932928824bd43558c7881872e0406185bb0cc616045bf874329fa23f448a927106660d7e3a18fd125ea1aac5b9433396e61aac25692f485531d141af861d0ebd097687c85ba8187007c2c085bb04ba030c3318b770e9a1d9c09282a9174e2e645d9930d0b2e14442af89111ca6488419383eb16d652445e342a98d161c94a7e8fe311fa24549868b9b171e2d5470b86b705fe47da092cbd31762528c19940c39ea2097400f85bb0b02198c3a6842709920aa443f80c308d6171c2bf87112c1604942cb8b9b174e2e3c55b8b9e824b198c1c3839b13c20492264cb9d168e2e4c5df86ab0cfe1c943b79469171212b61cf897885530aa42cb8b9b174e14fca3382e8884f1d345de8ba50b2e1322154c2a907ca2d345cc84cd17650aa65a18b9b099a2e3a12ecf51003e09747a8801f0b76198c3a689992e1a160493e8717095a0e6c53984270f7656b495182a91daa1d643ad8b8116ee3f44aa1883716e912b67a8927d0e2e1d3435a846512f225bc336866f0d0a1b6c256852f169a2e645df8509176514be1cf874d0e4a0ba410694690eda2414481865310fa2244297853f168e2e4c3238bb68a7f157c0d28123033514be5ab9745175912b61cf8bd3095a2f141698e512de22f2a154cbbd055214e47454509978e02c42af97d08a0f157c4f583591c5d1336058855f1e1d12b65e98bb114de2d721c3c74d09922e041f28725095a3f8c1cf8b5504c20e1a264cbd316962e945d886811c1910862108bd4895b0f9471b8b430d062e3a210cbb50abe2f020a8c68b04ae0bfc80a853e824b3d448f991ed0992477c84d87bb01e601040c780c3018a2a940928ff10062171c042917d02a247f42109045045e153c8f2448188b219fc3b2837722c616fc5e1441f925a24c456d81f51551107638d8d048533371429a8745083d007e00f829884eb1d2c197401f803e56b42dd82750f2a107400d441f8d3a594a20ed4d90f5909d62dd827509e10cce5de930d1749))))) (q (q (q (ReplayFast.packedGroup 6 0x4bc72387e5206a1f640d48f59095e13e21d8d7db2e82127c01883d301890e1e1228940800f001c2de43778a4a159a1b0d38b0af10d5602e85a90b46155400d82df0f06010a191c6e9061d0c8616f81ba86334efc00782f1803a16da129c23504a50a4624d82f105210c5e261836107850bfe2f388d685b301549f942c587423b6452141cf906622dc0e742b18d3a3c5a0ddc1bb00850ab61ad8be8854353c4b9c891083a7074cb35823b05b109d63928743257909a600e85b484b316fc30f865a833756f40cd4253918a26a20e7c7d503ba1cca0ddc05d0f72006a0d2c1a52446328c30f8ca4834b32742038c9a8337100462b418581d212ec205417982c2043446b85252d65055e392964e820300740bc800f16fa00740bc9475072656c45a7859f0ed6375c0ab8719030a29fc35981012686066c9b083092a321584712419b87623afc1cd8351054105e60bc85810ab2066c5c18b7d095a18620cdcb7d055a2e0a0bcca7f003a2d3c2cf858f030a05e44bc85cf0bf215120c2c17b0aa65cd4251857e82f30ed453f8fd10a6d055e545862082a308ac89c413d8d5a0e944e141318d160612092c6850c761baa081c95d083200e2066c13d11f9028e18a87e2810f0bb4520401d8b220072011d39114b900762c080070b4a033401195bb01460074b0f84fd0a0a4d0c00d839f154e2b5c56a8ac5049e53f45638ac9091624143578376803b001c066802301461694add94750b02049400e8103154e2b5c56989e7010e27641c3401d800e033401180a30036007402e4125ab76138427b93bf02de040c5538ad70e4a06944978ad28207250c59c893f1aba2b940fa8ab481471694785408785da185c4c5402394fe001c2d280cd28ea1604134858f276200dc2148125014614343598dd72686151438b83b10afe19ac9ff802316ee053c0a8819a804752e40aa81570046021c01982ff042e3f32051c5a50b1e16049d894752f82040c38b86c10afe197c335848d06ae028c5bf4125806e51d49d8842926c225bc4c48963024a143428586b31bae0fe42a2870d0e2e15fc32f846b16ee18040bc8087043210a40cd8f830ada04c41a38a0e82f313844bb966516ee066c5c08b7f02f22dca0cdc19b062e0ac20bcc123281e546413a8905120621f4448853f058a09645a24125a76251d427097b302aa2e040928b750376157c82c9254829f1294129831882072df45a889e717022dcc5ba8b6f02f2195412781030a324e5c32b87cb120a23f42bf84510e22053c2408b7082f32ddc5ba86551206224429f8b7e814705e40e7820301460e641cd875b292218f41914151873205441cd41bb83763572092cb93177a04945dd43178a7214d41908eae84d3001c2d29431019906ee5ae8edb062d04963ce8bb8819b04940668ad6824b04940dd8042824b2e04066c0070b0209a427e8505024a0d5406684c915b106ee00385a5037601721aac0cd14fd096633f9306819b049400382690a0a0332092c00704d2141427e850b0b4a1604092804306aa00dc1fc85070baa165c5778259160d175657d825915d5141e1af92550a0e09642af8aee8a0f0f9457d435f96362bd458785d516050d563b28b1f16262cec57c87470abe144455b94ef1caa2ca44818685112222bc19382bd012a2b0a092c00704d213f42d2812515122a545438a851522157c2cb925482f3173c7c18202824b001c13484fd0a1a16945c1812506aa16942fa89ed02f218b2092c581024a0d5496e86e727e10d565bb859716e50b5e9f382d705a109d6511865884d3163c134858104ea09741af88fd122a49c456c86a701924bd4264839f12f21c5213ac269000e03362d285150376033413a41bb812a1454424857f2992197c335866527fa0d5c0dd855484eb173c2bf81032f1909a62c780070b4a13842c0835504ba18c41af8a4711fa245413a8af316322a3c5868d5d28824c3455b855f15662c0459191f504d2119472f839a84eb09741af88fd122a240c4578905116e291c34f92f70d9e0e7c172897904ea2b542838acc8c630d5456c46198e0258021aac581008618645be82ad2c0223f448a84ad06a918660218b828beb446478c8191216d04067a8810086af3d441ab44c59ea21312178cf5105e114067a8850085b73d4416d43e99ea20fa22f5cf5126a9178e7a88dc68bc33d445fd45db9ea23f82168cf5105a1175e7a885e08ba33d4445d45c79ea21e22159cf51056517067a8927684f73d4413d45759ea254022a9cf510f49026e7a8809a8a8b3d444a545439ea2222a06ecf5101b914be7a8919e8a133d4455c45039ea2225a26fcf51257513567a89144899b3d44451445b9ea2232a226cf512ddd109e7a896dc85873d44161441f9ea25b8a1a1cf5106850b3e7a882ce883b3d44b42441b9ea21b621d9cf512bd50da67a895e886673d44af642e99ea2541216acf5129a50a667a8959e83d73d4448041cd9ea24b420c2cf512585033e7a8866c818719ccbd540078b1e001a00fd4fd2c023572003c581003e0f7c00380c30f1655d42dd81d70f5209741af890510fa044c79182d48187001c00f83df0b0255d40f580c3019e1454ad7874115ae061456982bb15922b1c35583b30dbd06163b9890510fa2b1c33e8a5a819f160400f800703d6030caba83df039a0aec0c28b1d16722c4458280cf11f1) (ReplayFast.packedGroup 6 0x2a11fd4952a161d441d941bf837e4b8a11cc1932d0503de08b80f702a50846b3b8142840f10ec2ec418f844654b20c2c43b02da1f0a0b5c3412cd5056629c814282ab01745534147864a0bfa05ad49906c102460b5843f276501ae192805c802b045caeb400b802a40d40488159001646840b38fd9022e02d40a9400b8122005481a800b21a605a40b191711fb2045c07b80910016434c00a903502c63f6408b815902a5002e841809100d6002c8d18015206a16b48ce91a7028e07140d48f59097a2214236847508f6463c76980bf00625dfa0a3c00b031a02440ac801502aa40d207bc54d0a8e1072069c0e51cd62632048c00b031a005481a800b01224684060c17500aa054c019898e8123005481a80911fb259b405ac00b0319028e22882388123157400585b70122002c8d1855d002a40d402a8a37235210fc051853307a5028e00591a3002a40d484181971ef6043c3f287fd2c8e06a405140918016468c0488f7b210502468b880911da6002c8d185250fde229c3f287fd2106065c087800b2346162c236970d014737dc7ac40918016468c29287ef114a38c43f3880b114e1fac40d8015206a0244051806701d6038c1bb90d31eb214cc0d4836f234e14d48ca40a3a352114400591a30342005481a81c121a605c4083889f047208fc8a4912d0b16163419496b908fe25ea048c55d0b66002e00591a10b46167c8ce8015206a56b47ec80911eb20a0486980f302c60704405939f0b3e46742d190d3002a40d402a803701a6163cbbf80c08123434c8d3908302c6063c216400b802a40d402a855d003a169c8d380910a6614d48ca966d002a40d4841919d0876469c0b8855d1fb200f40b3810f01463b4c07f841f00163d6425784bd2a7622143ee846d0fd21f14062821d028e3994bed812c814700f400a90352106469c8ce8171084a065405181c50352002c7ac84bd2a765c5c3ee918f0f8a087473240a3802a542c81a409181ee005481a80550aba00742d38185016a420c769919d0876469c00a903502e215747ec8167021e55ac29497db0a4202447ac80f90352071a048c10f012612f447f80912e260844236846f08fa1f743ed957510c61fa43ff91951b16061c0518410830b420c07b8015206a01542ae801d0b4e467421d91a7083e002c7ac84af097a025c44280cb0fba1f843f488a1111a215c279859d0cea1a7c05a8fd9007a059c3e283db0ace362c39487430c560d74b1440f7802a40d402a855d003a169c8ce843b234e03dc07f841f00163d6425784bd2106025c44280cb08da1f74b3880c5005a575c0a3cfd9076200f40b3917123020a4c53287c481ef11cc05ac0152b5a40d200ac13b030a005405a919d0b3e469c8d08539003a014c16c81b312b102d605a8207030a0054013801c816b02d47ac8207030a434c0bd91a7210612f4aa585330a7a181c8ca40b5840e061486980f3002a014c05a958f06d25c3407b801d2a2e127c0bd9519231e469c84183950036051c254821d10ca46521cac185002a02d4103970d093e463c0208053003a545c04a96bb039a042c0bd80f721a60574299856f0a920504b7c91950fee08742f640b5830a3b4c73d818521a603cc0ae81c110164e7c1ca9727016a463c2369575232a469c2549082872b024c84142218382083e7908808840f3f640c290d301e65b148414185883246748418111030a168c8d391a10a7210ecb3c80470fe61fdc9cf87ff0fbe081c7ec97db041e3b4cba1849f013e55d4784420f8222109404981952d26061c998826b06e20c941ca9180840f06142d191a1234e14e48418111008e1fdc3ef8419233a05dc01382071da6109410780f909f23d62107c43b02c2013429c80470fe2176410e87f710ea25fc1078477231e39949b39195235212e430e8648841f0874b7b84f5232a18ac4a091a8840f06142d191a1210604448d385390832467421d8177281e025419995d7005a011c3fb887310ea1fcc41587f9103a25fc07f96712e86201c236918f292209ac7a580691eb2465411085ff235230ac47883412259061620c85b3089e3f640bb91a32106044420c919d234e102c76980ff030a46542228865040e12042998606840f03fc8ce84b1097a3d6404f970d06d2563cac681ad04ae083c96c9299040d12060888599115222ac3fa88750fbe050403580632a7613b47ac846d2e190616088842f097214f42cc88a911561fd443a818502823d6403196812e19113e20c919d234e113c8ca84b90a7a1664a9388d6889f468c841844f0a4a46840bf81231c26065c522944f0c0e14cc46b93310fe60c943ff818b06e20e648c0444fa346056c8418111032e04b43f788a7083246748d396b50b1614f42368475232a55d48c744198b5a169c8d391a1234610648c78523086e391c84144198b4e12342bd43d3ad86420a16ad70d05aa563a00ac5b70b72420c08890d307a6468c00a8ed30e1e024c65d4015acc2434c1e99083089e469c00a84fd083212a41b091948833434c072970d1eb1005632b84b1083212a400a9195099e3d6220cc11102ba03947ac9455232a14f472c80132775102e2128199012611ecaad80b4880f066404988f4880302541a141798a7205e21e9d1a30326420a1d8c17d01fe3f64841810f032e468c8d385a70b46071c8ce91a100ba059c21d83250762)) (q (ReplayFast.packedGroup 6 0x513c1c785210a524edc59445298aca2aea290c7810d2a2a5a28fc273152e280c562425984b22b3a284c4e31591141e9d884f988e6063227bc1ab117d1396ad384df91fa137648a841188222a9c0649440882313741b88411083229fa208c69f148e104497a44dd958a0e8c52e8ad488230e7c53f88db158909ce56a81d38cee0bcc3a181d30822105c1d284dd154d074e30f8acf09be18443a1867705e61a7c97981dd03a6136c97a8913106609cc1268ac483a7137c30b861f0c221d0c179826b159e2b4423e92f32846130cb35802311d20e7c53f8aa703a65e3ca0b44df89be136c27244df85e61b143c587ad001609ac26f839d26e2130c8d844e584ea2b5a26fc31b04d61b143c587ad05025c6453f44dd90ba2b5c562867705e61d0c20b839f112a19dc179874312e6235445797ed15750fb63d38668842310ec29c8210879b04444ef42a98e560e8c1ad8704837f169c00e409da7c223f494b920b120622bc48293c10e5a0e8433c81bf049e1aa430a82a90dfe25ecb79809d079a1eba003d5171bf6001a102c205104a0fb2264d58f2e6606ca261cad506b62aea260c9472ec912ee3c184730f7112ce5678ad315aa2b1c0ff8ac8894b56ec5b7449b8b460402140c6c505e60a02094d34d025201745c1412982524d3402e846d093612945bf885116dd129602e8b628253129404a805d0722096c39d836708da12cc65f849b025215847ed44b3894a1c4c2e98095073e1ce41c8825b0d2a5394257c05d16f1069636282ed034912b645b887d0cea121c36780ab05ca535a252c3912589126e9ad8d1088231a7c20840cd8cfe0334936448d8e4a4b9cbce448b8a2a06342bf859f1b6d12067ee921a83d7199c33080fd03d511f61c784e5254a11ce2d285a90b4209a21e9c2ed0015009601283d285e300941784007804a001a18cc025063109a60128268889f00943494103804a040a092c025024904060128100803b009400e4037804a00da21cc0251ce104260128108883f0094260441d804a184a20cc0251b710b7601282dc860300941804303804a0c0a17dc02505f5102e01286028813009421c4405804a4d621a8c0250b8d0a8e01282a2861f009432742ef804a0bba182c02512f10b66012898e856f00944c4420b804a0ada0fcc0251305053e0128848811b00944bb4077804a246203ac025274101ce012896a80e300944b14059804a4d9a02ac0251199014e0128948808b00944a24039804a00e2015c025011900a6359802512de137a013c58716e9009601580250f4e00a2012c0551252009c4ac805d00a6016423984d914520094527802b00e201d4022838f20fa0c3c20c893880ab00ac029805908e61364013892900aa01cc4aa807700b901ce039892900ba00ac029805908e61364013805500ef01140fc838f029d01ce029805908e61364013807300e201d403b896728d611cc02c805312c207e4105855f12ad07e60138ddc8057014c02c847309b2009c494807300e201d403b81f90056010c4ac895512ca259c240930d121e1edcb9b872f12ad00ae494802700a6016423984d9004a01cc038807500ee329c18282d912b2293402e804508de107c736840b1dae0c3c0158efe860b014c02c847309b2272216cc1f9004e003c653847300b2014c16c896512b612042048011060a48c4271858f12a50c16239805900a6101429c841c85b324a4013805300b211cc26c8735008907e601289e280570094227402780b201542aa802700562554239892900b2014c4ab96390172254c2d08585002100ae2398304804f2f84013402980b211cc02984d90915009e02980551252009c16c805908e6136402e802500e600a4015807500ee0db4b1c851513920fe42ad80b90e321d4c2d087ad06a20d4c32295a10ef607e2239c92900e601c402c805508e616b42d385b10aaa0c840e3402588e601cc03881c708e611f4012876b125201640298055008615549ed85ad0b5e122e05c89c8890324a42c3895688e711cc4a8447d92520164029961f0f524f6c9a1895108df0eb40224025804a27c2228c7a926850096494846f00e201cc0e38687004a1eac22880270a320dca012c025125201c42c980bf08de01cc0e380271e0511be2c8846e88e7014c02a81b288df24a402e809500f911462c89284889f25b44be82e7133d10b61768e68883f0eac20f4429a2c2063e0af818e883f52244ea8508883b12cc916441985da2642208d6d311a22322205ca4f0c2e2952202c05900a6015482684bd1e610dd6355876e86631a043058aa6802300446f042c585ce2a82128c251192104e61768aa6824f049c09c82c500ba2b4c162805d0e6a0cc2162c2c50272031c3d39475277e52340b78acb15a22b3456a8a970abe0dd2162d27102720b121d8c05d15a50cc65538ac515aa0cc455d42f980ba2aea063d271018e0b160b78ad2818f049c35f83b10816031c3c582c4818f0bb406342c5880a4efc0b78aa6818f19cc3b486a3049e0e8420892e30df21bf41628a43018e214c45b88c705f2115c97c4411849e1a8c3b4890511fa20ec45b929709ba0be428f80c709c25dc2205d27102de2b5a1e9c095123220621d8c7350f1633fc08993bf02de2b121cac05d15890d8602c803708510d762bd85790cca5da2194c46513321ad42a192de8527127c16042818616) (q (ReplayFast.packedGroup 6 0x4242bb4051833a47d402d801521da04140ce91f503f605d407b807923ce014406591ef085e59b40a980af1fea427c01a81c1102600f40698809101e11b49d98f6310de21d4bbf821d09e647841e58477081a3bb430d8eef08a64802065c01521da04140ce91f50b3e02bc0fd80f7002a43b40e088090ffa59b4065419d802a04ae2ae82f0820b03ac0828eec81ef0054876812b1fea058c07b85bb0a96479c8f78533033a07ee00a820e833b10bc03c801521da4a2c409880908da21bc1f8972123c20f24bbf412b81ee00542dd854d013503de00a82f10b3e0632057c175002a43b40b48163236203dc7fa4079802a43b4ad68ff502c612c484f88d9021e02bc03c81c125aa20243fe81fb01973fd484f810f002a23648fd852b23c20624047809312363bb2057c015096247fc8f785bb097209e203cc0f101d603948c08eed1ec65c34ac6848f093a0b0a00ac015015e3fd403c909f033a3b0a03cc0cb015e14cc8fa812b23de10ec7fa909f021e55ac72285b300f23bb424f9575050229fa03cc0cb015e14cc8fa812b23de10ec8ff8ff5213e043cab58e4502ce00f4077827f2e4a11b4aba91e700a212e4140827b111213cc12c86c5236201e405b8009227256049004281a3fe04ac8f791e7097206a426c8ac884ff427c04980af1fea043c3e887cd0ffa09ec0d5818723b62894524427b819647d409591ef087602bc2998ff502ce22842b5909f0fd2362c12c94f48257169c0c680afaa16032c8ff81a9035659b48fa909f1ec6025c05785a7025502be84f8ff5021e47ec14280af1ef504ae84f8ff5021e47d40b38f6323de10ec07484bd2a7622143ee846d0fd204ac02e812d15923914aba84d882570c94a5a801b0255032e8ff85ad0b4647bc13d909f04fe06a40d583211ec6476c04b80e9097a166c06587db0ffe0e8c0c5427fa95209ee2d1818c84f330248f34117a362088c1168231045202dc8a89181240244e408b91e084b354ac04192b6847b09ac14040b7a36208a405b9138841f56b446c41fb8b3e00720c9cff50b4e47ec1be96c0820b03cc07880e523de46047b1970d2b1e1a5c247827f084e0b0cac640b7a362088c116823122a24604107920080f33fd401f81dd23624f7c1a6822904f2247ca4940618326427a000d1ef1dda03bc0be8105000248041c38405061e479c8f091f508ee00364d891fe800321ac8f78eed01de01541208001227207ec8fa94ff2a56411a000ceed23de0154120800d00c20002006c86b0fa647bc77680ef00aa10ac8f3800d0896478423b83cb07de172c11e8ff52e92427a006d1e7048200347fa806186825162006d1f523de3bb4077803b02ce383c0a59151213e1f4c3ef8eed1d8601843e7826b07ba3d8a000c86b0fa603bc7fa842b088a11048fa91e11c8a059c23b800107e601e405b85cb001a09acb5492cb044a45420fdc42b088a112c8f391e1079611dc1bd41d1863e0d3a0a3c431086e479c1e891e0822f18241ef823b020a0c3c8fa81171fea39140e891b102fa0e1c8f382b90766411c29d814706c9045e18791f5020a08ec0bb8117183a01cc823909f2c96479c8f782c70a76119c7b141d1861e47d40b68359086e042c016803503a217f41ef823b1fea1024722966b03f609ac144827b0b963bb412c91ef053a11fc17ac5a723f50a761f9886910da1f443f78ddb025a3d8c02e93fe84b33bb47fa8477213e124cabb424789325c32107d57b006a175a0ffc7530ae507be107928a83a75664adf853b081d06c6121805881873b0418840bb85f6095c34b8ea9053a02ec0f7802a80ff06c456b8ac90a1201fc12381d30822244c48788b70f6e07fc06194ef0c222c2451d84e5157d074e208890f0f6e53bc0e98a9c848f01fc1238b0e80ff01fc56c424789be53ba03fc07f08e651d45688ac903622b2c12c8b390c2e1ca43508675117a091c46a8b1d118222bc3a885150691096628481b100fe1604239947515921164565825905ea1a84397879d09021844a77892f0bbe24145538aa328320eac3488a3b073212b2240cac915960e4633a878529dd0bd65928b270f3a2c8212cc5cb2d921202124d7b3263501fe124835d0f1601fa124cacb159206c412c85090f1609243ce81132b0651d40079373162d09261249583163a003c9b942598b060924ac19475165e2c72124c78b03ad06c69db8259159214240d88b0f0b22129c59285bf16761d9c22c86a10cea0fac17a8485015609cc2088aa312261a5445b88c70d9e0924874431d84e62a8a17ac4dd10f106c612c8ac90a1216441c881b1094e0bd422c8675158a09cc208891310fa22dc24381ff26a202ac5fc82e506390e460d886a10b02129c17a8ac504e6104448996df109a2fe217ac4a705ea23b413983a325062fe217ac095094906c61f692a5036109669db82591592142417a8739072206c659481b116250e4639c809504e610442528913158a22dc1c881ff17f112961d192831612214456042f584b21ce423686c51676104448988b7096509662c88ad515921a842848675094a09642088913122222dc42093510d960bd417b8629124e147c9a68abb065b1d0c395835b062a09dc42889ad1f7e0cb228fc273152d096622c86a10cea0fb43c0944f0d2a2a5c3b4824d04b1129628f83ed0f021a542908ae915321294140452187da) (ReplayFast.packedGroup 6 0x59f40e340139da23bc41dc8edc80030004009810521d9004e00080511ec603a48f78067002647d400a904700823fd4086815b11a6011c3fd88a506ee0bd2028c00100ce038400991f5002a411c0208ff5021a014404f909f11a6011c3f987e71ef647ecba08e45266901460008eed00ce03bc8f7801323ea010400a90471fea043446981928003004c00a88d300a2004c8fa8015208e01047fa810d00aa59e402f821d00b2014402a805b1112004c8fa8015208e01047fa810d1c8a14948fd80470fee00740be85a723fe47bc0308f6301f20004732835480c3004c8fa80411fea005482380b31e965f748f34001ab960da49008001045e002a02fc05100aa004c8fa8015208e01047fa810d02b600f402687b50fe2011a02cc05100aa005482380411fea043401e91b10a5a004c8fa8015208e01047fa815b016e391444e4055802647d400a904700823fd4086815b00da10ec21b843f028e47bc8f0920111b2107c8d881410ff21fcc42587e700aa4f7c3eb856306c50156ae88e67092a0df2028c01323ea005482380411fea01648f380510fea566a028c051002a411c444805521da5a0c84f4055802647d40208ff500a2015429291fb00be169c8f7405fa13e004c8fa805923ce10c4020805100aa391400a90471fea04340ad803d009a47fc03084b9079a3d8c27980470c921fdc30b93632402572c05b4059802647d40208ff500a2015429291fb1c8a0054823957508da127c7768059213d016e00a904700823fd43fa88d680b30434ba49395008d015600a904700823fd4086815b2b150146009801511a5004e00a904700823fd40ad801321da0414110804111b2004e0098015208e01047e98ff48027005482380411fea04340ad805500a2168c020828500aa05fc0e280411fea168c8fd852b23c2112c015821d23fe16b48f78015208e04340ad909f002602d48f3405580aa29fa009c42f1cb212e429e801327764a9a02bc9b5052d01562d1817f00824abc1be4051825a01ac0974041a13e003600a90470222014400691ef008216b400a904700b647d2020c04123ea014400685ad23dd0106028800d23de0bd43f987ff00823d8c02a91e1086e148c00a90471c8e47fa02ac015208e044400691ef048e3bb4049805523f606640c44055801a47bc2d3805080830054823811100a200348f7810702ee025c020806500ce017c07180e71dda4604039805523c2112424c891b0056543420a803114760fea02ac00d23de01440bb8073240215743fc8867103a20943f98107002a411c02b915100b2479c221802b00aa08ec8d8953122723d3c2e681e3054e08f431740598be6074a02bc051001a47bc0838177002a411c0268057046a110c8f383cb03a61ec42f881c9042a0b2415f82990565010604b8015208e05843fb87df0fe60444028800d23de041c0bb804d2d4e0a9c02c918100e64804a7f9139047600ac224844323c2479c02083cb03a6052c3d885f122a2072410a4059802a411c0b087df00a200348f7810702ee0134aa991510146480421f822f29fe5aa4a1f913923c207c4776400d80a2003484f80e101f23d8c02c8061a3ea0054823811123fe234c25e8969008d0166028800d01fe3bb407c8f63213e47fc25e81730b4647ea006c051001a168c08d800d802a411c84f8111009a47d40b0843b001a016477685d90fe2016a02cc00d00a2018c8fa8015208e058484f81110526478402c8f63124a1fdc02dc8d3008d01660308051002a0da4ac781ad2a2a234c00d8acc801b018c8fa805102ee087403280591dda0a4c8f0806908da016c9008941001a479a02dc23100b646c2034c2c100a1016610e805102ee01a4236847723c202f405b805906820544900406980ca47d421d8015208e427c088806909ea234c1ec888880d301948fa843b002a411c84f811100a205dc8ff88d3079a011c31587f72bae480443a8117070e5bdc8f3406389c216ca030c06123c2018c8fa8437002a411c299805102ee427c08891ff0aaa011c3fb88751c8e0f34291806923f61d442d395d71bf647bc01a807901fe1744160880708da54647a58f6306d206b48ed819b05aa02ecadb952f2a6101e6028806323ea14cc00a9047213e04448ff804702c201848f084371c8e148c8fd85a723de575c3f88177009a3bb42ec821d06da045a034c05102ee1004a0740638136014403091e10a660054823854923fe479c2d683cb23de07dc25c886311521662030c53300a200548238061213e04442d691ef23fe01a42a491e70972166445488ab10c61fd443a8a4b02820f24031977f08da5bda034c09b00c300542aa83d100a2018477682930f9616ca030c01509fe15548fa853300a205dc8239575213e11b408880470fee21d420391fb0b4e47bc1a1843b01de13b43a98ffe80b708bc1158225230244e48a8828902d50146178817b002a411c87691ff020a01442998133013600d4085909f0a9251c411c968323ce1fdc8fd820310e6167cae791ef23c212e41f84051a3fe0bc4876810502f6005482390ed0266026c01a802d0216427c02891e7095214f4030820328e247ec4dd87f72b9e47bc439806923c1014622281ff2fe50056028801505e1014602880f700f20054876817503f652a4b3681531fea427c085816301a64b547b180f301e206bc8f7918123b6)))) (q (q (ReplayFast.packedGroup 6 0x24a5c8057001a03f406c808f005a390c596819f02be044402684d302f604d41a3813f009e016a034d10103223c12028c6610cbe0144034806b82de06ea034c65f0cc20144009800909a6017419c80950cba01a42da84c509ad01a6009800d035e197c3308051099e4e141a2405180260024269805d068e016c00681af00ae057c088804d064a01a403b80fd0a6605043fc882500ca036c035808f00d900d6009824b09a60034004803500a201740d78325068e015c02d804d0222057c03480fd00ee14cc0a087f9104a019406d808f014e0294035806d80be01b40cf8b2d009d01de23781ba809f08a401f87f30fee4e7c9b1842b00ee143c236826f009d01de1f4834480db106c4c2406b82be04fc3fc881d2d1e546c0cf826b08360c2a034c013001a06bc02b815f02220024269805d068e016c19280630b6a06ec0bd809b0a661d4c0a081330ff200b44128065096e036c02f80fb00cf5a3c0cf4065854e0b4c7a7805e80c716d42dc8797013501460068013006a0b5c004811b0b69013e1df8eb6806b0034009824b006a013c269800900c6026c02894b900ae057c0268ef728fe12c42dc8561076a0edc1a387b907020b2c2e0805b0f5a0b3c5968c0508c600fc36293bd2efe2f9a028c7970b7100d600984d3001a002402e81af068e015c02d815f0452049c009800909a601741a3805b007e00340d780570222013419c809528fe06ec29981410fee1fc40328ef70b6a05ec2628133006a5dfc5f393630bb20142032c4270702551a031c5b5009f134416881eb084d01260bd97c88027003400480f902ee43f2006c0092b5a0124009800d0012013c2638065053e019c125806307763ada033c2372a79019600980490012019419e823727c9019600680130092013c02b83bd046a0b1c1ee828f00ca0372031c00900260124006804f0496018c02b8111126a1fc40af804d040e3bdc07e8067046a0b1c1914067801a004c024804f0779018e114822d00b6183c0cf405988761fdc3f89363040e01460798eb6809f002407c8177038e017404a8339002e05dc07c81c70b5e014440c8753009e035402a821a809f05dc02888190ea61554aeb803500665d7c21140498012134c07c81770c4601240098059058e094a024c00909a603e4009823702324adcb11805d068254ca009c00d0012018404a806301f205dc00994b50c66410c026811100920cd41a092b70b6216bc00d91f10a6615540b081412c121fdc3f88e852bae5d5ca9996892a5e00d41fe821d22f627449d289a11e0d0126004806100c618cc00994b501f200342d78049009d01668d685c323ad013e0bb85550036071a024c01323e246b4030800900c605dc07c8325009230748fc82310eb601647a490428093004c004806300c20744aeb40138012018c0bb80f900c20c9400685af068e0cf402c81c70b62005c29985550026452c815915d223e3b1c8ab804d0222057c0a2822900cd004e027801322663b7481c91c9238a087c0888049028a019e3f882068027013c11180670026409c746905720a600fc0e5816d087603bc1028383074a044a009c22300ce013c201811102be23bc0a287f90fe2209440e806b0eb601a400981491e2901ae89f8f4f10420954b5c40698eb6081c2ca8149248d019e77890492412481401d80ef022203d2031c06300120194ad6805680cb04ec0da406380120184269833d04960d1c02d822900be0c9400694b900ae0444031893511de0eec3fc87bf104a207441096b9041217c42e5969d22250186030836700ba1584125406180c20022031c0091de2064417090f2801b00241a2800d00c20c941a3833d228218cc82d91cd045203e4088893511de11843fc8825103a015453b915f0c82546c10482a704d60c3492d406182ee03e4311405f8bca42fa02dd0bd03223b1202bce8d0322408a02ac0332bad014638b8342802f017402a94b5003500261b98059001203e475980171d063e3c01d811105c616bc14d881500ae071c95b80ad09ce16c44ff863f0a7203bc21d952d031e08a4118822d1f923f0480680510941015e1b9805901f23acc17185af035a016c1b9805901f23acc00480171d0616bc14d88151f1e044409f87fb114a1fdc43a89ff0a721fc402681c30b6218fc0778211087617641ed821d1cca25047fe84ef08ee18ac27a40179d660dcc02c8009032a16bc14d8e8d002e015c02e89ff064a14e417f85271df61104aba83d1148a1a3c04a85b1083a0a94b5b81f300ee0d4a02bc009032a0dcc02c8e8d002e03e475985af0536059cbaa85b113fe18fc10885271df6015caba401780120654782837301f23acc76685af053604ec92087f70ff621cc4528017035a016e2aa805580ba006c0dd83e72a3205bc133401785360654782853b027610c40b383732eaa16c42b389ff0aaa18fc29384b914963bec5ce83c9002e0fe2004c37301f23a8c7cf805b038e06a480d800900aa0a6a028c60900a1016e1b981c301f212aa028c28703aa5cb44a3807d22f1002609180ab06e603e40d6805d1ade27fc29c81c3024602ac192969f0fe61f9caef8efb0ff2212c3fb804d02ce0b8c0ca803d001201442734009877242040d890b30462565c00440518676101483990b329fe03b4028405981f206a472540558b5e3aca028d68921010106213958c802b) (q (ReplayFast.packedGroup 6 0x1ea423980950636116c199891d06a60e344d580b700a229fc25089ff0006027a028c7a908e61e9c05a8051110627fc2c38087132502deb99950d005e529c22640b588e61e2cb30947705d61e4a051c2ef0af5027e1368ba2812711cca4c400596f22b3c0028d51013e353402e80952c21023e051800596f202cc69f809f1a9a00146a986b329360f3c6a7808f189900160598d3f2c7234545678589016a340c0598d3f013e35346a78005189a1d0c3c58b7901260cbc15186ab1a4902d60598d3f1a9e2de43c5809303f102ce5bc8533013e353456780af80ba006c37a818281474edc6a8409f96f22b3c0518d5313a6275c0578d510e6a027c681801b03ea0f3c62640af81464edc6a940a5801e0bc2051c0b316f2028c47e88d1159e029434f80af269a2fe414a82f3262218446a78cc91a96538c69297e92d463452057c0af1aa102ce2578ace815f4b943928d4e814b01743c5801b0976010a051c69f122a2de4051839f0746340c0fc8f370e9634fa051ca5d1a9d024e6a98743073e2b3c13a8d4d0126340c04f832f0d563494aa38998813f161c699409380ba0ea462695190419023e1cf8725075a049c6818d25159e22c4b308d1480fb11f40aa406b82b601aa029c61f143900560be96890f16005404781bd0e860d6403e83c310b2245452e92f50d56014c571979b15b9014e1ac83c310b2245452e874325ea297c000869b04ee2aec02980350efe1bc4569407d8f16005403e408f837a1d0c1ac8367293e0c6c05686dd2e322a9a03ec1bd06b2216c56b407984ee216c57340779672241c592401580e600541cf806f259e0e3c76b8261106101d61cd8000802b0054039c4db15b101be2098ad8802b05f4789801480d7013401e928080ab57f4a26403b806e0092008d40f00220174baa80ad00ea01ac03782ae8023503c008805d038e041cbaa80ad00ea00ec02a8e7f032e3a7a02ac19903423e6a01dc073002201742d485af038e03e40709755015a01d4035976500ee01540cc81a108f6139c7ce803b097a012c0b6843b1e964e0c443822d044608a49cf8fc51f76376c135966a80ab01cc02e976500d65d540568075038e038407c801100ee12f402585af00aa39d47408e77045a05b4737953b1c4e257c1ad894e80ab01740359755015a01d42d484e70022065c01e807300ba5d94baa80ad00ea071c07080f9020e01dc25e804b0b5e05947498ea1045a149421d87c7270614d423680552aca3a7203bc0771cb6065c72e40778332068478e407380ba16a4baa80ad00ea503c4ff406f80ba1582008c05d0b52071c08380f92eaa02b403a806b0022503c27381ed060d004605a801080db01742b084e680d7017400a4069a806417421491d080cf35744c992dc80cb00345694063959e2b5c565879f158d0166938963900b101862488a7e80bf162439b405b820216e202ccaf700fe2cd202bc7a92f95015674d84751d3d014ea1095a100aa015c54d827300a62be202bc05300aa5684a278ad9082209cc4898aa317f213a454e4055812a1e043438ad280a70254be7878080a32a9c09c82c4809f0bf4128404982de11ba01fc0f1001500d62cf81be8033165c12f400380060062018c05306a1005e0138b8080270c3c03985b2801b01fc56340098d0a150c3ab40058e860e9c1f0934e8007000cb01970c800700240028ea300060174006906b09a603ac1a3833d20e642340b48013183e406c00b83bf21020d142998229064a050c3fc87f7104a212c40e959d06c610ac018907904125ae485985cb0dca4ed2018c0fb14ee5ef40e4826b03c1005e035807680270014006906b0012000c02e84d3067a42341dd90a0801b000c0048005035a03e402e80951d46005c006908100261d441994013802603e431981ad2142406c0268055033652d41c79519067a0c2c1848267211a13f435a821d04860344081815f215242cc08595d3087a1762009c6330a66406c15382c720f2575c08581450ff220943209099068e41ca006c009000a000c0d690a100ba0ee484c833d2119000e00482e10006001400484d300c20cf4846906b077e420407d82c701ae00bc53b4003800a00242698061067a42341a39073064a3a8c83580eb2972406c0ae804d007641e40e58003215a05ec04d800d0962004c85484cf2162429c29e968d028642cc3fc807300cd004e009842f086a429c85285490091004e11480eb007601bc33d888d016213b2006c1cb203608a483580eb02ba013400690a9002610bc21a90a7214a1524a32400d8b5642d2001d01b20f208a4751906b01d60574026803b000600d485480fd27ce0a9c320881f108e1ed41b1842b0ac603649f38031014e02940064035839608a421d8013840a217c15392ff2101000e751906b01d6406c0ae804d007612c400190a7099e42a4858805902b10036026854f214e559c21185332f1e17ec3e380cf086e125c85240058012004c2698f830026092c269800d001200d432f866100a25264721819f000a3bdc01f85530af900fe031822d1c862cb4a5c8057009a0a7c2de877b009e016c01f8185104a01941db404f8cbe19741a385db07390016009800d1c86067c1168b2d001252e402b815f022203f49f380d9054e0b4c018805f009e0a7c002806906de15a429985f12abe0502002c65124820014946404f8026) (ReplayFast.packedGroup 6 0x1c4c34a84a704b6174c1cf94e5000901563918ac500ba2e2c3a197070ce2187c621825729ca01dc5c2835b00a901962398023094e01445fc806500d22fbcb83907d17ad01a6032805100ba2a5a032c05116810036006801a8047008c239877b142a4d340288a9700d22d02011c02300ba019403c808710a22b2a03cd79900cb008c02e877900a211cc0328a03152d01961ca802380ca2dbc00e8b630746297448888410d3e0d6c1548851004618ac31489cd05ee0cb203bc3a316c901963bc805108e6280c5a0405397f257d415686ec80a31eac029806500ee0e3c028407780ca01ce239969880cb1eac0328d0700a70bcc34f874308e601dc1cf807300f600142b2872700f2014a03dc07300ee0e9403d826100fa2d42039c077000601ca03cc3e700f101ee03d88f300ee0e941cf826b0e861eac001807308fa09cc02e856116a22d8c39597ed2c2a18445bd92f32cd6020a039cfd1003e006c039407b80ee0e9433b82f30d3e000c41988b70d9a3324308861f000a4bcc0ee827100f63f44034827281071af47de95e080f74bcc39c868d04d611f4b35827300ba02c45bd8b5116e21af4bc7860d07ee0fd417440778cee0bcc032874308e62974afa84171226245c002861110661ef425392f303ba0f041e2827106b601dc23e807980da2d8a03bc0ab037a32c41a3837304e5019623983a3049a01dc34f82f314ba57d4489800500ca129a03bc7ab15a62df41b88069803e006a032c677039d0166239800a809b000c3d64027970601340138a7e809b2dfc39286730eea23f448a8a5d073e013201dc00d014900e6baa80ad0c89007e00f80350319007e27c803b001a145401c85b90b02164402c87511bae29c41e78a251abe31441cf8ad300ba007c04a88fd0aea4a5c18983791a0d0166032803b007209a4b1085b90b2201642b785150afe122c251830114025e8a02cc56f0a2a0adc93e926f0916197c33280590606153422d4065807216e42c8858100760034b1c8d5d00ca0dc446d926f13260e7c2359119216e01ec0c8805d13da3c64a8c95ad099101966ae8d611abe1d0c2e28c51261234a41ea8d06807300e4045800d2c7214540c6857f141a020c2d1828b2a5e155422384a31aba019c6b08d371abe34646aa83a30e5219fc9954039807607140de9621001a58e428a814d035613dc182927d006e15fc50689952b5a1994235803900ca04946db968903d210e402e82f900da2b64039807900ed01960328d61141236bc1d18992807700ec1cb808904d100ee034800d0a2a15fc32f8665007605c4bb286f116f900ee28a80690afe11ac50682690a9a4b4c01d811d010a0e141cc80f6810b00340428b7c811753642d1958280d300340348b7c80f72cd459b825d1c6d01a6034807b04d20214044c5a103190216b0f83b704d215bc2b883010915020e0c685a304c901a6034807b831a168cbaa826480d309a42b880692b625a24122800d00f6168493186ef16f901ee3798b7c80d309a4b1c818d0b4229fc03d8069000237cc2fb4069944a01361828fd0803b1eac5be400d8d8a58e428a927d031a00dc2bf8473006a197c332846b009a00742b7857108ba01a400680830142545c04d809507ae1d4cba8854106d202e45b94083801a1b1404285cf0bc202fc04187032ed60dac09b4085aa2e026c04a8753037101a628a857f2c720634362804d003a11742b786650cbe00d4239927d013e14cc0d9970d00b201a4042805d012a053ca6481b8810b145493e9639001901a674389db1c6a20e4302405983664a4426a404d8a2a15fc235865f0d8a063401a84730b22141c93e809f2c72168cb38957309fe155413292d92eb6295c044808b085602d41b681df009a01fc02c8af51fba217457c404d84ca022c044836d010a14542bf865f0d8a13fcab9855514ae5d6ca91818d08d659c42c0803700ba013401c95d7134e0764b7280c2809b022c044836d085614542ab87412ae61b1429980330216085c02682e5144210640548f1b00d203bc92640a99bbe02a470c85dd09c634bc1978cfc809b3a1c71a800b162a0134212822703c902d6b3885a3006a11cc00695952eca269c7438a2713b638d400395d702220aac0198a690002085c19e8068813f58e404f818d0a2a11cc93e800d006a52e405a80bb016e309205dc0b52c72027c0c6851508e649f4006857f08d600d4a5c967119d202de2718b72816b58e45b8809f831a58e428a927d001a00dc0a6926f08d600e432f95ad0d8a00d4239963900ba113c1058753274e1544166863d003a1154b38841d134e09040f3404f809e002a043d34d05f10206308861f14760012001ca8d0f16044c69c800301020f3c00d80870f521e9c063878b022634dc0eb8d211a6a12346984081810e1e2c08987a90f4e34dc69a8d3b01023122043c78b0226000c67f878b0f4e1ea408986b90e9e20f41d78d3b1a6e0f8c624408185da0ac2001c003060901b602e84c280a30ec45be40038006014413484e1075a0eac3c581130f521e9c3698483175e2d5c39286a30859014636b8003075a0eac3cb87a908e61e2c089809b175e2d5c19b837305da48f447b400388e615e40018dfb075a1e6423987a70e3e02b4a4f8a7f00220204036805106fe0e22028c39d0a321402001c3ab01260eb4056949f2eaa16c43cb879906e2))) (q (ReplayFast.packedGroup 6 0x2200cc74300aa243c3db97d7122e1ef44898881000a2ea45ab9519074a2d9c00c97ee80ab4c34a208b58801b2dcc392800325c623f448a8663003e0e2a004cb75001a01545b9801f001201f45bf8b7729de240c45788910b061a1439287650e8e157c288971b057a1c3404a805b064e375c5b6405b9cae126c72a400d801a01545b9801f16fe01f4392800901422edc5d585832e36020c5e4400d801201545b98459003e01f433f8b7f001a160ca778ab703fa0fac48286110c2a21f45dc832b09121ac427086eb0d162d1c0588a7e801b01545b9801f001201f45bf8ba90e4a11b453f800d0a2e5c6c4828bb5118651d43138b7a80ab007c5bf807d0e4a002423684fd13320ca415d8a7f06d21a2c342805b2aea145c53689030b4622bc02a806717522d140588f191e023c4429c89b324fa047cb2a4067956e0fac7018b4680ab2edc5fc8bab106e27ac0588470801301f45bf872500122dc434497e70a0a163c22f963927560ca40558b7300020154146805105ba1b445b0405597821d1c28297cb0de61ac43088bcd11ce230c47984210229002600483290d122dc2004c00916e6019c47e891500a9019e004800d29f900265b986890a0a58e49d582012ab2019a002cb7d00121d34044800516ed022635583e50466161c02f8681175a117c04f805080131d341b8899316ee165c002c005121e1edc45c97d700a23ccc5cd4005a8824c340448b5116e6098435b84cd16ea2dcc5bd8b7108ca266427e8ab700120012044d30d0d4a11a45a88b73000a09843428502810b007c021407980ba01a2039c01b00d301a405e40578d5a015c19788fd0dee1dc2034cac515aa01e43a183a304ea01cc392805300d22b4c56486ab28d219fc2978ac680f31b1c56c80532b7629fa039cad500a601a403986c70002026c04a807915b2506cadd8085159a2b4c040800f063200e411f940280f313f475f407395aa01a40298257158a0e8c13a85eb15a5014e56a8073000651d40298aa700d22b14000809b2922007c966807905765f9c56480cd158d01e604a973b00160bb4569405380a601cc0018aa700d209ac562947515aa02cc493809d15a101ce56c8069158a2a9c1d0860b00ae23ac56a88fd29fa160419f891111361c9437d874301122aeca4c818d159a2b2c33c8673106e157c3088a3b16465ea457f92890b2e098c38b82a1164101a603c8075009a2a5c53f8075158a19a41ba833114d62b22033d465017101861768c5280af093c1d386ad0f1d013e00194190006289402b87a111be4d0c027801b15a5015e2288003144a013c05a937b00ae0402027c003144a003c02787a111be006c5668ac515aa2964906855f1595013e0278057a6de015a027c003144a0292018c06111be1e6c02785050a1a15141d6800300620bc42cf834514fd01863a8800311be00c4178800f13b9013e46f83ad00061d44018805b11be0eb403e4031809e237c1d6875107561e6c001874f0e2e1c6438680310b4e0d72018c0ad2eaa0864a85851b09825d9412d81310d1654640bb838909460484030864303b600c4039404f91be0eb43a8950b0756000c027874f0e2e1c341b893f70afe00dc1ae80ad2eaa4dbc01c865f2ea6168ca4f800b28060694033404f80064d843a8804f075a2dda027c75116ee000c3a88531009e3b5c034404f809a013a02ad30d00a9030e2ae827c80c30a1c03d400d801a0182031c00d00c5010e0068042809b003402640bf801a2ce205ec00d15ad02ee0068af6816f003459e40b5801a2f3a054c00d1abd0286006873e813f1ac4098409b801a0e6200bc00d002d023e117822520e9022e001936f0075022618a87651222243c47087b70c95021e3a880032f810216001947480af2dfc5ba800d0006002c02b80850112022c0438bbe8117003404480032836021c5af4089803e2eea043c00328ea0bb45bb93bf28362d6c5aa8617072258e45a94085801a2e0440b800328ea1d1c2af800b00ae2df46e282ed05e619cc06f8b5b1692055c5b486c12af229a202bc07d16fe000c35980572c3e2dd49ab870d16e22ddc041d4ef120622442c18e17156e23e430883df2c16023a03ec00d170101ee006839c800f003400395d7012a0732028c051003e2fda028c0510a662d040068043152d014654b80791682000c298805080f3000c03a405180ba0c6cb8c8bfd00a22f5a03ac00d00e901de00683990001013e185804e80e717a42f786392ec101a602e8acc80cb472c8e685251fd1004e2dc85b31b6e128c0bf8012804701fc0114055803e344a029c01f159900360068a0c80a30c2c1e9402395f209cc54d401d8d8a0c2c09c8058801b000c3d5801d1ac200741f68023001a00742784023803a044c00183ed00e60e3c02e8bb4803b007402887ab1aba014c00687ab003a3574011831c80a700745bf40518f5600746ae805300a22dfc1c7805d04e5014e011801d17fd014600e87ab1aba008c18e801d16fe11cc00f96990035008e00e8ad508e60074ad0805d16fd00763d5847300460144ad08ad300ba0072028c7ab00a22ff4011c4730046129c028805500ca0e8c52e8bf9052a1d0c02988710626068c5fa406580aa11cc01184a72b421a541d180052e0e187ca7282a904ae30c202ac4730046129c00180652b421a544768069158a04a402a406991da) (q (ReplayFast.packedGroup 6 0x3600f806900360002001c01f001a000c004400d803a003400080af00d23cb40108035005215ea010c001001a02bc0348f2d0072007413480210b722d3c0078393061201641738050804302bc0348f2d003211cc16c8b4f299d0036000800d0032021403f9661036a344c05d8d1115f20e7c38440038006029200ec00103660036000800d1e5a01ca006c001003200341348175003a11cc2c78153008600cc0168069008a3c2c00780232e6a031a00ec00d018209a2006c03505b238b4000801905b216dc0178cef036e0004001808500320e7cb308aa700d21b1c3568a4725ea243c007804f0f6e003405e4019acc2526493e927108e600d438f800128624c240428069001e0c1415b801d00f602cc05580cb27de022430385530302005e1a981dd00c5004604f809d005500260568001015e000c0048068801f000446d80012a32004494f83670076003c1b8805d075200e400b8019037a05dc09a810b0042017401d86c701921b72010d0931ec240f404b81871002200c3fa87df09f6471c2d691cb0a72011a00cc0172a32144c0084017875200e4a8c805d05f200441cf803b035a005c0268027019e00a4a8b8268802f545c1784011873e546401d80211576000439a83a9007200640d781ad0062013400886a3002e1cac095827c806300c4a8c83670076096c135808b007a010401480b901523fa48708ee1007e557201ec0392a320d9c01d825b04d600f4024903d21c202d4af7958d1dc10126332808b2a320d9c01d826b007a40f4870801300ce57bc1488ee0807b54641b38ef300760dc436380c9269e245c3de8049101200f436e40498ffa062a01ec1c1281a0f02018d51906ce3bcc01c8abb0076405c7ca90612126013401380cf005207bc8444029814e132c677401980020ea401c8021001e546455d839f06ce00ec12d8371005206cc018804b003238ec7ca8e3920c2424c01e816301ca013423986c70116423406486ad269e009c48980cf08ae012484485ab0106026c1ab908b01a24244462808f012101264c6880f10ea189425e809909d611e44634019801e54641b3803b00920bc487080191e7e034a024c00f2a322aec1b3803b04b60dc4135804d0116009c0c588030ffe1f7c3e9880b09f6268c02485ab06ae12d44c68eac809343647e1898c8063546455d83670076096c1b8826b1e823ce47928f6102c6013415b957d0116398c013828d03160d5c3ff834b2ec500a60d5803100523c947b08f2f08e616bc7af81791eb900c680b8f95212611cc2d7908d02f2422a014c02908e616bc2d8803109f61f6c3ff818a8063470c7ef903702f24712014c0971fd240f408781871002200c3fa87df11ae13ec29c91c70b5a472a013c6c70d5a013404a8ad504d21cac0614021aa320082007d519001e008602e8000801f546401d8367239e0004029951900762aec01083a9001d008636380c9007201bca6e8911122e22bc3de802715aa1cac3b0843f124e0082013c6ad1c462b52010c923027a0c5c4c386dc802f139405f40119676253405b400f88e64cea004c031001e028a002c07900032dfc02b80050012003c5c1869f00fa19cc0008b7f10ba1d0c1198b6300fa19cc5bf96d512121ef448188af0c5218ac026800106b649ac2ae82f1037a0f1c17b86c914fe4d1400891c702ee05c401a8fe9207a019401e82b48013013403b8001802e2dbc0008029004d00060048a7f00fa2dfc002804d00be00041c6805105e601246f18020804f01f45bf80270009002600f800880af005c5b7400980fa11cc2c780010202015c1c680510092002202bc01700fa2e2401b8075170e33ecbb583ff17162e143f692290a72542c825404985e603540054029801e00a200bc01701ae0dc403e8b63062a01247e88b830df615643854049802e0dc40018076802f01f406b809300a2012400b8771120622bc3c58b7506e2016c0438b7716fe002404088368093035c049805106e201f47e88b83003e2ddc3a592bd0116012400bc01714fd012603e8057065e2d4435582570091035e03e872f0e4a2ec2049c0930006035a049c07d01262dcc1ba8b82812709ac1b8809300e9035e135837100e901262818b72801f1b140074005800a0122004c0090091004e0098048815f02bc02440d58d8a5d9a068d5b30091033e0988048805300a402440cd824a0122065c1a70091031e251804881730fa402440b58bc60122059c2bb009102c6bc98048815b587c02440ab93320122046c08d009102a620d804881474d5c024404d8d8a013204fc6370091027631a804881371b8c02440958daa0122045c68b00910226342804881071ba4024406d8a160122033c6f100910186379804880a700c46eb800e807701b42b0403980721cd462b4039954e1e2c042400facc2019c018804900063c2c9a58053276200ec00794752a1209241b08039010602e40f2806118ea157c6394067809a0124153806707a5020e005806780923c2c045405b800643e201dc00300750156051857880870b7c021405380064ac2027c35f017d01265be80a9003e01240218ad28093013c00195bb075a01240294019896212fc60491c0800b002400180050cc5003645c8050800b01f453f805516e61aac00f874300121b1400680050c9a1a0433f85f100a200642978d1105b60e7c4dc40558126) (ReplayFast.packedGroup 3 0x9803508e600340048003000207140e180070afe199423580c7019a00440508005003e1d52002c037103200940388004800f00340048001010a000c0e181c50026163c01a84730e3e1c5c28e8515000e01a40a988db1e5a0adc01c800f035a031403d8325002a1074a4f8213061210ac54185c9001610cc614806b1ab5005676089af00c1004e0068009000600641418001038a070c04282d92cc206342bc857b005e00cc034871f2bae0adc007807b00aa004c2d8806d011a102c76080b0802700ccaeb80130d8e013c00a8016801b00640068053001e000404296610045)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37295 : (runProg 6 (evenMask 217) (s37295,get4 s37295 0) p37295).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h30 h32 h64 h77 h78 h91 h96 h106 h109 h111 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u45 := (R u109 Z2295 109)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s37295 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3445,(R Z7151 u64 64),(R u1 Z4 1)⟩,⟨Z917,Z4406,(R (R Z7768 u30 30) u64 64),Z917⟩,⟨(R Z1764 u106 106),(R (R Z5100 u27 27) u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2648,(R Z5785 u106 106),Z2648,Z2648⟩⟩,⟨⟨(R u68 Z168 68),Z3684,(R Z7339 u77 77),(R u68 Z168 68)⟩,⟨Z1107,(R (R Z4737 u15 15) u78 78),Z1107,Z1107⟩,⟨Z1945,Z5267,Z1945,Z1945⟩,⟨(R u53 Z2762 53),Z6743,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3875,Z7470,(R u68 Z372 68)⟩,⟨Z1215,(R Z4855 u78 78),Z1215,Z1215⟩,⟨Z2066,(R (R Z5422 u27 27) u91 91),Z2066,Z2066⟩,⟨(R u57 Z2921 57),(R Z6862 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4178 u124 124),(R (R Z7651 u30 30) u64 64),(R u68 Z592 68)⟩,⟨Z1475,(R (R (R Z4964 u15 15) u27 27) u91 91),Z1475,Z1475⟩,⟨Z2348,(R Z5547 u106 106),Z2348,Z2348⟩,⟨(R Z3205 u125 125),(R Z7033 u64 64),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3501,Z7196,(R u65 Z22 65)⟩,⟨(R u4 Z976 4),Z4509,(R Z7809 u111 111),(R u4 Z976 4)⟩,⟨Z1813,(R Z5156 u106 106),Z1813,Z1813⟩,⟨Z2678,(R Z5861 u124 124),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z207 65),Z3727,(R Z7366 u77 77),(R u65 Z207 65)⟩,⟨Z1126,(R Z4764 u78 78),Z1126,Z1126⟩,⟨Z1969,Z5302,Z1969,Z1969⟩,⟨(R u53 Z2809 53),(R Z6774 u77 77),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z436 u77 77),(R Z3988 u78 78),Z7501,(R Z436 u77 77)⟩,⟨(R u121 Z1279 121),(R Z4889 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2140,(R (R (R Z5454 u27 27) u91 91) u106 106),Z2140,Z2140⟩,⟨(R (R u121 Z2945 121) u125 125),Z6888,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z670,(R Z4242 u124 124),(R Z7681 u64 64),Z670⟩,⟨(R u32 Z1555 32),(R Z5007 u15 15),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 Z2492 112),(R (R Z5669 u106 106) u124 124),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨(R (R Z3260 u111 111) u125 125),(R (R Z7065 u77 77) u111 111),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3566,(R Z7252 u30 30),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4577 u106 106) u124 124),(R Z7834 u111 111),(R u68 Z1013 68)⟩,⟨(R u68 Z1848 68),Z5207,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2715,Z6379,Z2715,Z2715⟩⟩,⟨⟨Z277,Z3787,Z7421,Z277⟩,⟨Z1157,(R Z4793 u78 78),Z1157,Z1157⟩,⟨Z1998,(R (R Z5325 u27 27) u91 91),Z1998,Z1998⟩,⟨(R u117 Z2847 117),Z6798,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4038 u78 78) u124 124),(R Z7563 u64 64),(R Z515 u15 15)⟩,⟨Z1328,(R (R (R Z4906 u15 15) u27 27) u91 91),Z1328,Z1328⟩,⟨Z2212,(R (R Z5476 u27 27) u91 91),Z2212,Z2212⟩,⟨Z2999,Z6935,Z2999,Z2999⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R (R Z4321 u27 27) u91 91),(R Z7717 u64 64),(R (R Z780 u15 15) u48 48)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5028 u15 15),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5705 u124 124),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3351,Z7091,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3619,(R Z7296 u77 77),(R u4 Z150 4)⟩,⟨(R u117 Z1064 117),Z4690,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1907 117),(R Z5232 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2741 117),Z6719,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z334,Z3837,(R Z7443 u64 64),Z334⟩,⟨Z1180,(R Z4817 u78 78),Z1180,Z1180⟩,⟨Z2030,Z5372,Z2030,Z2030⟩,⟨Z2901,(R Z6838 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4112 u15 15) u124 124),(R Z7632 u64 64),(R u4 Z555 4)⟩,⟨(R u32 Z1413 32),(R Z4936 u15 15),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2246,(R (R Z5505 u27 27) u91 91),Z2246,Z2246⟩,⟨(R Z3075 u64 64),(R Z6991 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z885,(R (R Z4354 u27 27) u91 91),(R (R Z7747 u30 30) u64 64),Z885⟩,⟨Z1717,Z5067,Z1717,Z1717⟩,⟨Z2602,Z5748,Z2602,Z2602⟩,⟨Z3390,Z7123,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3469,(R Z7166 u64 64),(R u1 Z8 1)⟩,⟨(R Z941 u27 27),Z4414,Z7787,(R Z941 u27 27)⟩,⟨Z1782,(R Z5112 u124 124),Z1782,Z1782⟩,⟨Z2660,Z5806,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z172 68),Z3691,(R Z7347 u77 77),(R u68 Z172 68)⟩,⟨Z1114,(R (R Z4742 u15 15) u78 78),Z1114,Z1114⟩,⟨Z1949,(R Z5275 u106 106),Z1949,Z1949⟩,⟨(R u117 Z2782 117),(R Z6747 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3879,Z7477,(R u68 Z379 68)⟩,⟨(R Z1229 u96 96),(R (R Z4862 u78 78) u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2072,(R (R (R Z5428 u27 27) u91 91) u124 124),Z2072,Z2072⟩,⟨(R u57 Z2928 57),(R Z6871 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),(R (R Z4194 u27 27) u91 91),(R Z7659 u64 64),(R (R Z621 u15 15) u45 45)⟩,⟨(R (R Z1498 u77 77) u125 125),(R Z4970 u15 15),(R (R Z1498 u77 77) u125 125),(R (R Z1498 u77 77) u125 125)⟩,⟨Z2368,Z5558,Z2368,Z2368⟩,⟨(R Z3209 u125 125),Z7042,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3517,Z7220,(R u65 Z26 65)⟩,⟨(R u4 Z984 4),Z4520,(R (R Z7816 u64 64) u111 111),(R u4 Z984 4)⟩,⟨Z1817,(R Z5187 u124 124),Z1817,Z1817⟩,⟨Z2683,Z5958,Z2683,Z2683⟩⟩,⟨⟨(R Z225 u77 77),Z3753,(R Z7384 u77 77),(R Z225 u77 77)⟩,⟨Z1130,(R Z4772 u78 78),Z1130,Z1130⟩,⟨Z1973,Z5308,Z1973,Z1973⟩,⟨(R u53 Z2819 53),(R (R Z6778 u64 64) u77 77),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z459,(R (R (R Z3992 u27 27) u78 78) u91 91),Z7508,Z459⟩,⟨Z1302,(R Z4893 u78 78),Z1302,Z1302⟩,⟨Z2152,(R (R Z5460 u27 27) u91 91),Z2152,Z2152⟩,⟨(R u57 Z2949 57),Z6895,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z736,(R (R Z4254 u27 27) u91 91),(R Z7687 u64 64),Z736⟩,⟨Z1593,(R (R Z5012 u15 15) u106 106),Z1593,Z1593⟩,⟨(R u112 Z2496 112),(R Z5677 u124 124),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨(R u112 Z3298 112),Z7071,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3585,Z7261,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,(R Z4586 u106 106),(R Z7839 u64 64),Z1023⟩,⟨(R u68 Z1857 68),(R (R (R Z5212 u27 27) u91 91) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2721 53),(R Z6490 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3801,Z7428,(R Z302 u15 15)⟩,⟨Z1162,(R (R (R Z4802 u27 27) u78 78) u91 91),Z1162,Z1162⟩,⟨Z2004,Z5335,Z2004,Z2004⟩,⟨Z2878,Z6818,Z2878,Z2878⟩⟩,⟨⟨Z523,(R Z4046 u78 78),(R Z7577 u64 64),Z523⟩,⟨Z1333,(R Z4916 u15 15),Z1333,Z1333⟩,⟨Z2223,(R (R Z5480 u27 27) u91 91),Z2223,Z2223⟩,⟨(R u57 Z3010 57),Z6953,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z811,(R (R Z4328 u27 27) u91 91),Z7723,Z811⟩,⟨Z1659,(R Z5046 u15 15),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5714 u106 106) u124 124),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3357,Z7103,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3635,(R Z7302 u77 77),(R u4 Z155 4)⟩,⟨Z1070,(R Z4709 u124 124),Z1070,Z1070⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5252,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2747 117),Z6725,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3854,(R (R Z7450 u30 30) u111 111),(R u4 Z341 4)⟩,⟨Z1186,(R Z4825 u78 78),Z1186,Z1186⟩,⟨Z2046,(R Z5381 u106 106),Z2046,Z2046⟩,⟨Z2905,(R Z6844 u30 30),Z2905,Z2905⟩⟩,⟨⟨(R u4 Z563 4),(R Z4120 u15 15),Z7637,(R u4 Z563 4)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z4947 u15 15),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2266,Z5521,Z2266,Z2266⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7009,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z895,(R (R (R Z4359 u27 27) u91 91) u124 124),(R Z7754 u30 30),Z895⟩,⟨Z1726,(R (R Z5073 u27 27) u91 91),Z1726,Z1726⟩,⟨Z2608,(R Z5755 u106 106),Z2608,Z2608⟩,⟨Z3415,(R Z7127 u64 64),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3473,(R (R Z7171 u64 64) u111 111),(R u1 Z13 1)⟩,⟨Z956,Z4494,(R (R Z7795 u64 64) u111 111),Z956⟩,⟨Z1790,Z5137,Z1790,Z1790⟩,⟨Z2666,Z5813,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z176 1),Z3710,(R Z7351 u77 77),(R u1 Z176 1)⟩,⟨Z1118,(R (R (R Z4748 u15 15) u78 78) u124 124),Z1118,Z1118⟩,⟨Z1957,Z5281,Z1957,Z1957⟩,⟨(R u117 Z2786 117),(R Z6764 u77 77),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3883,(R Z7483 u111 111),(R u1 Z398 1)⟩,⟨(R Z1234 u96 96),(R (R Z4866 u78 78) u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u57 Z2086 57),(R (R (R Z5444 u27 27) u91 91) u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2933 121),(R Z6877 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z654,Z4220,Z7667,Z654⟩,⟨Z1535,(R (R Z4992 u15 15) u106 106),Z1535,Z1535⟩,⟨(R u112 (R u109 Z2377 109) 112),(R Z5653 u106 106),(R u112 (R u109 Z2377 109) 112),(R u112 (R u109 Z2377 109) 112)⟩,⟨(R Z3234 u64 64),(R Z7053 u77 77),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3530,(R Z7228 u30 30),(R u65 Z30 65)⟩,⟨(R u4 Z990 4),Z4550,(R Z7820 u111 111),(R u4 Z990 4)⟩,⟨(R u4 Z1827 4),(R (R Z5193 u27 27) u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2693,(R Z6098 u64 64),Z2693,Z2693⟩⟩,⟨⟨Z248,Z3763,(R (R Z7392 u77 77) u111 111),Z248⟩,⟨Z1137,(R Z4779 u78 78),Z1137,Z1137⟩,⟨Z1977,(R (R Z5313 u27 27) u91 91),Z1977,Z1977⟩,⟨(R u117 Z2833 117),Z6784,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z469,(R Z4003 u78 78),Z7514,Z469⟩,⟨(R Z1314 u30 30),(R Z4897 u78 78),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2161,(R (R (R Z5464 u27 27) u91 91) u106 106),Z2161,Z2161⟩,⟨(R u57 Z2953 57),Z6910,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z752 u77 77),(R Z4275 u106 106),(R (R Z7696 u30 30) u64 64),(R Z752 u77 77)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R (R Z5018 u15 15) u106 106) u124 124),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u112 Z2500 112),(R Z5695 u124 124),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3319,Z7077,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3593,(R Z7277 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1041 53),(R Z4609 u124 124),Z7844,(R u53 Z1041 53)⟩,⟨(R u68 Z1863 68),(R (R Z5218 u27 27) u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2726 53),(R Z6670 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z322,Z3826,Z7432,Z322⟩,⟨Z1169,(R (R (R Z4808 u27 27) u78 78) u91 91),Z1169,Z1169⟩,⟨Z2013,Z5359,Z2013,Z2013⟩,⟨(R Z2885 u64 64),Z6825,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z541,(R (R (R Z4064 u15 15) u27 27) u91 91),(R (R Z7596 u30 30) u64 64),Z541⟩,⟨Z1337,(R (R (R Z4922 u15 15) u27 27) u91 91),Z1337,Z1337⟩,⟨Z2235,(R (R Z5497 u27 27) u91 91),Z2235,Z2235⟩,⟨(R u121 Z3037 121),(R Z6970 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4334 u27 27) u91 91),(R Z7732 u64 64),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),(R Z5053 u15 15),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2581,(R Z5722 u124 124),Z2581,Z2581⟩,⟨Z3375,Z7109,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3644,(R (R Z7306 u64 64) u77 77),(R u68 Z160 68)⟩,⟨(R Z1097 u30 30),Z4720,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1931,Z5257,Z1931,Z1931⟩,⟨(R u53 Z2754 53),Z6733,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3861,Z7456,(R u4 Z351 4)⟩,⟨(R u32 Z1196 32),(R Z4843 u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2054 u48 48),Z5389,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2909,Z6852,Z2909,Z2909⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4130 u27 27) u91 91),(R Z7642 u64 64),(R u68 Z577 68)⟩,⟨Z1447,(R (R (R Z4954 u15 15) u27 27) u91 91),Z1447,Z1447⟩,⟨(R u112 Z2275 112),Z5531,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7017,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z903,(R (R Z4364 u27 27) u91 91),(R Z7759 u30 30),Z903⟩,⟨Z1736,(R (R Z5090 u27 27) u91 91),Z1736,Z1736⟩,⟨Z2613,(R Z5760 u106 106),Z2613,Z2613⟩,⟨Z3422,(R (R Z7134 u30 30) u111 111),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3491,(R Z7181 u77 77),(R u1 Z17 1)⟩,⟨(R Z968 u91 91),(R Z4502 u124 124),Z7801,(R Z968 u91 91)⟩,⟨Z1802,Z5146,Z1802,Z1802⟩,⟨Z2672,Z5855,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z187 1),Z3716,(R (R Z7358 u30 30) u77 77),(R u1 Z187 1)⟩,⟨Z1122,(R Z4754 u78 78),Z1122,Z1122⟩,⟨Z1963,Z5298,Z1963,Z1963⟩,⟨Z2805,(R Z6770 u77 77),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z421 65),(R Z3963 u124 124),(R (R Z7487 u64 64) u111 111),(R u65 Z421 65)⟩,⟨(R u57 Z1254 57),(R Z4872 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2125 121),(R (R Z5450 u27 27) u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2938 121),(R (R Z6882 u64 64) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z661,Z4232,(R Z7675 u111 111),Z661⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5000 u15 15),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R (R Z2423 u15 15) u45 45) u48 48),Z5662,(R (R (R Z2423 u15 15) u45 45) u48 48),(R (R (R Z2423 u15 15) u45 45) u48 48)⟩,⟨Z3246,(R Z7059 u77 77),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,Z7244,(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),(R Z4555 u106 106),(R Z7826 u64 64),(R u68 Z1006 68)⟩,⟨(R u4 Z1834 4),(R Z5198 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2704,(R Z6249 u77 77),Z2704,Z2704⟩⟩,⟨⟨Z264,Z3780,(R (R Z7397 u64 64) u77 77),Z264⟩,⟨Z1151,(R Z4783 u78 78),Z1151,Z1151⟩,⟨Z1982,(R (R Z5318 u27 27) u91 91),Z1982,Z1982⟩,⟨(R u117 Z2843 117),(R Z6790 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4026 u78 78),(R (R Z7530 u30 30) u64 64),(R (R Z492 u78 78) u106 106)⟩,⟨Z1320,(R (R Z4901 u78 78) u124 124),Z1320,Z1320⟩,⟨Z2196,(R (R (R (R Z5470 u27 27) u91 91) u106 106) u124 124),Z2196,Z2196⟩,⟨(R u121 Z2977 121),(R Z6921 u77 77),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z756 u111 111),(R Z4302 u124 124),Z7703,(R Z756 u111 111)⟩,⟨(R u32 Z1611 32),(R Z5024 u15 15),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u112 (R Z2504 u111 111) 112),Z5700,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3333,(R Z7081 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3614,(R Z7286 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4681 u124 124),(R (R Z7850 u64 64) u111 111),(R u117 Z1056 117)⟩,⟨(R u53 Z1874 53),Z5223,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2735 53),(R Z6710 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z329,Z3830,Z7438,Z329⟩,⟨Z1176,(R (R (R Z4812 u27 27) u78 78) u91 91),Z1176,Z1176⟩,⟨(R Z2025 u111 111),Z5364,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2895,Z6831,Z2895,Z2895⟩⟩,⟨⟨Z546,(R Z4088 u15 15),(R Z7620 u111 111),Z546⟩,⟨Z1394,(R Z4928 u15 15),Z1394,Z1394⟩,⟨(R Z2240 u111 111),(R (R Z5501 u27 27) u91 91),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3068,(R Z6981 u64 64),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4349 u27 27) u91 91),(R (R Z7738 u30 30) u111 111),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),Z5061,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2598,Z5741,Z2598,Z2598⟩,⟨Z3382,(R Z7117 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3671,(R Z7328 u77 77),(R u68 Z164 68)⟩,⟨(R Z1102 u30 30),(R Z4728 u124 124),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1938,Z5263,Z1938,Z1938⟩,⟨(R u53 Z2758 53),(R Z6738 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3866,(R Z7465 u111 111),(R u68 Z365 68)⟩,⟨Z1205,(R Z4848 u78 78),Z1205,Z1205⟩,⟨Z2059,(R Z5416 u124 124),Z2059,Z2059⟩,⟨(R u57 Z2916 57),Z6858,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4170,(R Z7647 u30 30),(R u68 Z586 68)⟩,⟨(R Z1469 u30 30),(R (R (R Z4960 u15 15) u27 27) u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125),Z5538,(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125)⟩,⟨Z3197,(R Z7026 u64 64),Z3197,Z3197⟩⟩,⟨⟨Z913,Z4380,(R Z7764 u30 30),Z913⟩,⟨(R Z1760 u106 106),(R (R Z5096 u27 27) u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2639,(R Z5777 u106 106),Z2639,Z2639⟩,⟨Z3428,Z7141,Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3446,Z7159,(R u1 Z5 1)⟩,⟨Z930,(R Z4409 u124 124),(R Z7773 u111 111),Z930⟩,⟨Z1765,(R (R Z5101 u27 27) u91 91),Z1765,Z1765⟩,⟨Z2649,(R (R Z5786 u106 106) u124 124),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z169 68),Z3686,(R (R Z7342 u64 64) u77 77),(R u68 Z169 68)⟩,⟨Z1108,(R (R Z4739 u15 15) u78 78),Z1108,Z1108⟩,⟨Z1946,(R Z5268 u106 106),Z1946,Z1946⟩,⟨(R u53 Z2763 53),Z6744,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3876,Z7472,(R u68 Z373 68)⟩,⟨Z1218,(R (R Z4856 u78 78) u124 124),Z1218,Z1218⟩,⟨(R u112 Z2067 112),(R (R Z5425 u27 27) u91 91),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2922 57),Z6863,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z605,Z4182,Z7655,Z605⟩,⟨(R Z1495 u125 125),(R (R (R Z4965 u15 15) u27 27) u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2365,(R (R Z5548 u106 106) u124 124),Z2365,Z2365⟩,⟨(R Z3206 u125 125),(R (R Z7035 u64 64) u111 111),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3503,Z7198,(R u65 Z23 65)⟩,⟨(R u4 Z978 4),Z4510,(R Z7811 u64 64),(R u4 Z978 4)⟩,⟨Z1814,Z5161,Z1814,Z1814⟩,⟨Z2679,Z5865,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z208 65),Z3729,(R (R Z7369 u64 64) u77 77),(R u65 Z208 65)⟩,⟨Z1127,(R (R Z4765 u78 78) u124 124),Z1127,Z1127⟩,⟨Z1970,Z5303,Z1970,Z1970⟩,⟨(R u53 Z2810 53),(R Z6775 u77 77),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z440,(R (R (R Z3989 u27 27) u78 78) u91 91),(R Z7502 u30 30),Z440⟩,⟨(R u121 Z1280 121),(R Z4890 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2147,(R (R Z5455 u27 27) u91 91),Z2147,Z2147⟩,⟨Z2946,Z6889,Z2946,Z2946⟩⟩,⟨⟨(R Z675 u30 30),Z4246,(R Z7684 u64 64),(R Z675 u30 30)⟩,⟨(R u32 Z1557 32),(R Z5008 u15 15),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 Z2493 112),(R Z5670 u106 106),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z7066 u77 77),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3568,(R Z7253 u30 30),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z4578 u106 106) u124 124),(R Z7836 u64 64),(R u68 Z1015 68)⟩,⟨(R u68 Z1851 68),(R (R Z5208 u27 27) u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2716 u124 124),Z6425,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R Z279 u78 78),Z3789,(R Z7422 u64 64),(R Z279 u78 78)⟩,⟨Z1158,(R Z4798 u78 78),Z1158,Z1158⟩,⟨Z2000,(R (R Z5326 u27 27) u91 91),Z2000,Z2000⟩,⟨(R u117 Z2848 117),Z6800,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4039 u78 78) u124 124),Z7567,(R (R Z518 u15 15) u27 27)⟩,⟨Z1329,(R Z4910 u15 15),Z1329,Z1329⟩,⟨Z2213,(R (R Z5477 u27 27) u91 91),Z2213,Z2213⟩,⟨(R u57 Z3000 57),Z6940,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u112 Z791 112),(R (R Z4322 u27 27) u91 91),Z7718,(R u112 Z791 112)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5042 u15 15),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5706 u124 124),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3352,(R Z7094 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3620,(R (R Z7297 u30 30) u77 77),(R u4 Z152 4)⟩,⟨(R u117 Z1065 117),Z4692,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1909 117),Z5247,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2742 117),Z6720,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3839,(R Z7447 u30 30),(R u4 Z335 4)⟩,⟨Z1181,(R Z4822 u78 78),Z1181,Z1181⟩,⟨Z2033,(R Z5373 u106 106),Z2033,Z2033⟩,⟨Z2902,(R Z6839 u30 30),Z2902,Z2902⟩⟩,⟨⟨(R u4 Z557 4),(R Z4114 u15 15),(R Z7633 u30 30),(R u4 Z557 4)⟩,⟨(R Z1418 u27 27),(R (R (R Z4937 u15 15) u27 27) u91 91),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2256,(R (R (R Z5506 u27 27) u91 91) u124 124),Z2256,Z2256⟩,⟨(R Z3078 u64 64),(R (R Z7000 u30 30) u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z887,(R (R Z4356 u27 27) u91 91),(R Z7749 u30 30),Z887⟩,⟨Z1720,(R Z5070 u124 124),Z1720,Z1720⟩,⟨Z2605,Z5749,Z2605,Z2605⟩,⟨Z3405,Z7124,Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3470,(R Z7167 u111 111),(R u1 Z9 1)⟩,⟨(R Z942 u27 27),Z4418,Z7789,(R Z942 u27 27)⟩,⟨Z1787,(R Z5128 u106 106),Z1787,Z1787⟩,⟨Z2661,(R Z5808 u124 124),Z2661,Z2661⟩⟩,⟨⟨(R u68 Z173 68),Z3692,(R Z7348 u77 77),(R u68 Z173 68)⟩,⟨Z1115,(R (R Z4745 u15 15) u78 78),Z1115,Z1115⟩,⟨Z1950,(R Z5276 u106 106),Z1950,Z1950⟩,⟨(R u117 Z2783 117),(R Z6754 u30 30),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z387,Z3880,(R Z7478 u64 64),Z387⟩,⟨(R Z1230 u96 96),(R (R Z4863 u78 78) u106 106),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u112 Z2073 112),(R (R Z5429 u27 27) u91 91),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2929 57),(R Z6873 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z622 u15 15) u45 45),(R (R Z4195 u27 27) u91 91),Z7661,(R (R Z622 u15 15) u45 45)⟩,⟨(R (R Z1499 u77 77) u125 125),(R Z4973 u15 15),(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,⟨(R (R Z2370 u45 45) u48 48),Z5572,(R (R Z2370 u45 45) u48 48),(R (R Z2370 u45 45) u48 48)⟩,⟨Z3211,(R Z7043 u30 30),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3521,Z7223,(R u65 Z27 65)⟩,⟨(R u4 Z986 4),Z4538,(R Z7817 u64 64),(R u4 Z986 4)⟩,⟨Z1818,Z5188,Z1818,Z1818⟩,⟨Z2684,(R Z5966 u77 77),Z2684,Z2684⟩⟩,⟨⟨Z228,Z3754,(R (R Z7387 u64 64) u77 77),Z228⟩,⟨Z1132,(R (R Z4774 u78 78) u106 106),Z1132,Z1132⟩,⟨Z1974,Z5309,Z1974,Z1974⟩,⟨(R u53 Z2820 53),Z6781,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z461,(R Z3994 u78 78),Z7510,Z461⟩,⟨(R Z1310 u30 30),(R Z4894 u78 78),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2154,(R (R (R Z5461 u27 27) u91 91) u124 124),Z2154,Z2154⟩,⟨(R u57 Z2950 57),Z6897,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z737,Z4258,(R Z7691 u30 30),Z737⟩,⟨Z1594,(R (R Z5015 u15 15) u106 106),Z1594,Z1594⟩,⟨(R u112 Z2497 112),Z5678,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨(R u112 Z3304 112),(R Z7072 u30 30),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3586,(R Z7271 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),Z4599,(R (R Z7841 u64 64) u111 111),(R u53 Z1027 53)⟩,⟨(R u68 Z1859 68),(R (R Z5213 u27 27) u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2722 53),(R Z6494 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3803,Z7429,(R Z303 u15 15)⟩,⟨Z1163,(R (R (R (R Z4803 u27 27) u78 78) u91 91) u106 106),Z1163,Z1163⟩,⟨Z2007,Z5339,Z2007,Z2007⟩,⟨(R Z2880 u64 64),(R Z6819 u30 30),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z526,(R Z4047 u78 78),Z7584,Z526⟩,⟨Z1334,(R (R Z4918 u15 15) u124 124),Z1334,Z1334⟩,⟨Z2224,(R (R Z5494 u27 27) u91 91),Z2224,Z2224⟩,⟨(R u57 Z3011 57),(R Z6958 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4330 u27 27) u91 91) u106 106),(R Z7726 u64 64),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R (R Z5048 u15 15) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R Z5715 u106 106),Z2560,Z2560⟩,⟨Z3359,(R Z7106 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3637,(R Z7303 u77 77),(R u4 Z156 4)⟩,⟨Z1076,(R Z4711 u124 124),Z1076,Z1076⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5254,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2751 117),Z6727,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3858,(R Z7451 u30 30),(R u4 Z345 4)⟩,⟨(R u32 Z1190 32),(R Z4838 u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2051 u48 48),Z5384,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z2906,(R (R Z6845 u30 30) u111 111),Z2906,Z2906⟩⟩,⟨⟨(R u4 Z564 4),Z4122,Z7638,(R u4 Z564 4)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z4950 u15 15),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2267 u48 48),(R Z5522 u106 106),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3158,Z7010,Z3158,Z3158⟩⟩,⟨⟨Z897,(R (R Z4361 u27 27) u91 91),(R Z7755 u30 30),Z897⟩,⟨Z1729,Z5084,Z1729,Z1729⟩,⟨Z2609,(R Z5756 u106 106),Z2609,Z2609⟩,⟨Z3417,(R Z7131 u30 30),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3475,(R Z7172 u64 64),(R u1 Z14 1)⟩,⟨(R Z964 u91 91),Z4496,Z7797,(R Z964 u91 91)⟩,⟨Z1796,(R Z5138 u106 106),Z1796,Z1796⟩,⟨Z2667,(R Z5814 u124 124),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z180 1),Z3712,(R (R Z7352 u64 64) u77 77),(R u1 Z180 1)⟩,⟨Z1119,(R (R Z4749 u15 15) u78 78),Z1119,Z1119⟩,⟨Z1959,(R Z5282 u124 124),Z1959,Z1959⟩,⟨(R u117 Z2787 117),(R Z6767 u77 77),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3884,Z7484,(R u1 Z404 1)⟩,⟨Z1235,(R (R Z4867 u78 78) u106 106),Z1235,Z1235⟩,⟨(R u57 Z2093 57),(R (R Z5445 u27 27) u91 91),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2934 121),(R Z6878 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z656,Z4229,Z7671,Z656⟩,⟨Z1544,(R Z4993 u15 15),Z1544,Z1544⟩,⟨(R u109 Z2382 109),Z5659,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R Z3235 u64 64),(R Z7056 u77 77),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,Z7232,(R u65 Z31 65)⟩,⟨(R u68 Z999 68),Z4551,Z7821,(R u68 Z999 68)⟩,⟨(R u4 Z1828 4),Z5194,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2696,(R Z6106 u77 77),Z2696,Z2696⟩⟩,⟨⟨Z249,Z3775,(R Z7393 u77 77),Z249⟩,⟨Z1143,(R Z4780 u78 78),Z1143,Z1143⟩,⟨Z1978,(R (R Z5315 u27 27) u91 91),Z1978,Z1978⟩,⟨(R u117 Z2834 117),Z6787,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4009 u78 78) u106 106),Z7518,(R (R Z488 u78 78) u106 106)⟩,⟨Z1316,(R (R Z4898 u78 78) u124 124),Z1316,Z1316⟩,⟨Z2189,(R (R (R Z5467 u27 27) u91 91) u106 106),Z2189,Z2189⟩,⟨(R u57 Z2954 57),(R Z6916 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z753 u77 77) u111 111),Z4290,Z7699,(R (R Z753 u77 77) u111 111)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5019 u15 15) u106 106),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u112 (R Z2501 u111 111) 112),Z5696,(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,⟨Z3321,Z7078,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3594,Z7279,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4611 u124 124),(R Z7845 u64 64),(R u53 Z1043 53)⟩,⟨(R u68 Z1864 68),(R (R (R Z5219 u27 27) u91 91) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2728 53),(R Z6677 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z323,Z3827,(R Z7433 u64 64),Z323⟩,⟨Z1172,(R (R (R Z4809 u27 27) u78 78) u91 91),Z1172,Z1172⟩,⟨Z2016,(R Z5360 u124 124),Z2016,Z2016⟩,⟨Z2890,(R Z6828 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R Z543 u91 91),(R Z4076 u15 15),(R Z7615 u111 111),(R Z543 u91 91)⟩,⟨Z1338,(R Z4925 u15 15),Z1338,Z1338⟩,⟨(R Z2236 u111 111),(R (R Z5498 u27 27) u91 91),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z3039 121),(R Z6972 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4345 u27 27) u91 91),(R Z7733 u30 30),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R (R Z5054 u15 15) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2582,Z5723,Z2582,Z2582⟩,⟨Z3376,Z7112,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3645,(R Z7316 u77 77),(R u68 Z161 68)⟩,⟨(R Z1098 u30 30),(R Z4721 u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1933,(R Z5258 u106 106),Z1933,Z1933⟩,⟨(R u53 Z2755 53),Z6734,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3862,Z7457,(R u4 Z352 4)⟩,⟨(R u32 Z1197 32),(R Z4845 u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2055 u48 48),Z5404,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2910,(R Z6853 u111 111),Z2910,Z2910⟩⟩,⟨⟨(R u68 Z580 68),Z4134,(R Z7644 u30 30),(R u68 Z580 68)⟩,⟨Z1458,(R (R (R Z4955 u15 15) u27 27) u91 91),Z1458,Z1458⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5532 u106 106),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7018,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z905,(R (R Z4365 u27 27) u91 91),(R (R Z7760 u30 30) u111 111),Z905⟩,⟨Z1738,(R (R Z5091 u27 27) u91 91),Z1738,Z1738⟩,⟨Z2623,(R Z5774 u106 106),Z2623,Z2623⟩,⟨Z3424,(R Z7135 u30 30),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3493,(R Z7184 u77 77),(R u1 Z18 1)⟩,⟨(R Z969 u91 91),Z4505,(R Z7805 u111 111),(R Z969 u91 91)⟩,⟨Z1803,Z5147,Z1803,Z1803⟩,⟨Z2673,Z5858,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z188 1),Z3719,(R (R (R Z7359 u30 30) u77 77) u111 111),(R u1 Z188 1)⟩,⟨Z1123,(R Z4756 u78 78),Z1123,Z1123⟩,⟨Z1965,Z5299,Z1965,Z1965⟩,⟨Z2806,(R Z6771 u77 77),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3975 u15 15) u78 78),(R Z7488 u64 64),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),(R (R Z4873 u78 78) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R (R Z5451 u27 27) u91 91) u124 124),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2942 121),(R Z6883 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z663,Z4234,Z7676,Z663⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5002 u15 15) u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R (R Z2425 u15 15) u45 45) u48 48),(R Z5663 u106 106),(R (R (R Z2425 u15 15) u45 45) u48 48),(R (R (R Z2425 u15 15) u45 45) u48 48)⟩,⟨Z3255,(R Z7062 u77 77),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3540,Z7246,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4567 u106 106),(R Z7827 u111 111),(R u68 Z1008 68)⟩,⟨(R u4 Z1836 4),Z5199,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2705,(R Z6251 u77 77),Z2705,Z2705⟩⟩,⟨⟨Z270,Z3782,Z7405,Z270⟩,⟨Z1153,(R (R (R Z4784 u27 27) u78 78) u91 91),Z1153,Z1153⟩,⟨Z1984,(R (R Z5322 u27 27) u91 91),Z1984,Z1984⟩,⟨(R u117 Z2844 117),Z6791,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z493,(R Z4031 u78 78),Z7533,Z493⟩,⟨Z1325,(R (R Z4902 u78 78) u124 124),Z1325,Z1325⟩,⟨Z2198,(R (R (R Z5471 u27 27) u91 91) u106 106),Z2198,Z2198⟩,⟨(R u121 Z2979 121),(R Z6923 u77 77),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z757 u77 77) u111 111),(R Z4303 u124 124),(R Z7704 u64 64),(R (R Z757 u77 77) u111 111)⟩,⟨(R u32 Z1612 32),(R Z5025 u15 15),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u112 (R Z2505 u111 111) 112),Z5701,(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3337,Z7083,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3615,(R Z7289 u64 64),(R u4 Z145 4)⟩,⟨(R u117 Z1058 117),(R Z4682 u124 124),(R Z7851 u64 64),(R u117 Z1058 117)⟩,⟨(R u117 Z1900 117),(R Z5225 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2736 53),Z6713,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z330,Z3832,Z7439,Z330⟩,⟨Z1177,(R Z4814 u78 78),Z1177,Z1177⟩,⟨(R Z2027 u111 111),Z5369,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2896,Z6833,Z2896,Z2896⟩⟩,⟨⟨(R u4 Z548 4),(R Z4104 u15 15),(R Z7622 u64 64),(R u4 Z548 4)⟩,⟨(R u32 Z1407 32),(R Z4932 u15 15),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2241 u111 111),(R (R Z5502 u27 27) u91 91),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3072,Z6986,Z3072,Z3072⟩⟩,⟨⟨Z859,(R (R Z4350 u27 27) u91 91),(R (R Z7740 u30 30) u64 64),Z859⟩,⟨(R u65 Z1703 65),Z5062,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2599,Z5742,Z2599,Z2599⟩,⟨Z3384,(R Z7118 u30 30),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3674,(R Z7332 u77 77),(R u68 Z165 68)⟩,⟨Z1103,Z4730,Z1103,Z1103⟩,⟨Z1939,Z5264,Z1939,Z1939⟩,⟨(R u53 Z2759 53),Z6739,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3868,Z7466,(R u68 Z366 68)⟩,⟨Z1209,(R (R Z4849 u78 78) u106 106),Z1209,Z1209⟩,⟨(R u112 Z2061 112),(R (R Z5419 u27 27) u91 91),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2917 57),Z6859,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4174,(R Z7648 u30 30),(R u68 Z587 68)⟩,⟨(R Z1470 u30 30),(R (R (R Z4961 u15 15) u27 27) u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125),(R Z5539 u124 124),(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125)⟩,⟨Z3199,(R Z7028 u111 111),Z3199,Z3199⟩⟩,⟨⟨Z914,(R Z4382 u106 106),(R (R Z7765 u30 30) u64 64),Z914⟩,⟨Z1761,(R (R Z5097 u27 27) u91 91),Z1761,Z1761⟩,⟨Z2645,(R (R Z5780 u106 106) u124 124),Z2645,Z2645⟩,⟨Z3430,(R Z7144 u64 64),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3456,(R Z7162 u64 64),(R u1 Z6 1)⟩,⟨(R Z938 u27 27),(R Z4410 u124 124),Z7783,(R Z938 u27 27)⟩,⟨Z1771,Z5103,Z1771,Z1771⟩,⟨Z2658,(R (R Z5787 u106 106) u124 124),Z2658,Z2658⟩⟩,⟨⟨(R u68 Z170 68),Z3689,(R (R Z7343 u30 30) u77 77),(R u68 Z170 68)⟩,⟨Z1110,(R (R Z4740 u15 15) u78 78),Z1110,Z1110⟩,⟨Z1947,(R Z5273 u106 106),Z1947,Z1947⟩,⟨(R u117 Z2780 117),(R Z6745 u111 111),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3877,Z7475,(R u68 Z377 68)⟩,⟨Z1221,(R Z4857 u78 78),Z1221,Z1221⟩,⟨(R u112 Z2070 112),(R (R Z5426 u27 27) u91 91),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2926 57),Z6865,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z607,Z4186,Z7656,Z607⟩,⟨(R (R Z1496 u77 77) u125 125),(R Z4967 u15 15),(R (R Z1496 u77 77) u125 125),(R (R Z1496 u77 77) u125 125)⟩,⟨Z2366,(R Z5550 u106 106),Z2366,Z2366⟩,⟨(R Z3207 u125 125),(R Z7036 u64 64),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3505,(R Z7201 u64 64),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),Z4511,Z7813,(R u4 Z980 4)⟩,⟨Z1815,Z5164,Z1815,Z1815⟩,⟨Z2680,(R Z5866 u124 124),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z213 65),Z3732,(R Z7373 u77 77),(R u65 Z213 65)⟩,⟨Z1128,(R Z4767 u78 78),Z1128,Z1128⟩,⟨Z1971,(R Z5304 u124 124),Z1971,Z1971⟩,⟨(R u53 Z2817 53),(R (R Z6776 u77 77) u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z447,(R (R (R Z3990 u27 27) u78 78) u91 91),Z7503,Z447⟩,⟨Z1288,(R (R Z4891 u78 78) u124 124),Z1288,Z1288⟩,⟨Z2149,(R (R Z5458 u27 27) u91 91),Z2149,Z2149⟩,⟨(R u57 Z2947 57),Z6890,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z676 u30 30),Z4247,(R Z7685 u111 111),(R Z676 u30 30)⟩,⟨(R u32 Z1562 32),(R (R Z5009 u15 15) u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u112 Z2494 112),(R Z5671 u106 106),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R Z7067 u64 64) u77 77),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3570,(R (R Z7254 u30 30) u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z4579 u106 106) u124 124),(R Z7837 u111 111),(R u68 Z1016 68)⟩,⟨(R u68 Z1853 68),(R (R Z5210 u27 27) u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2717 u124 124),(R Z6454 u30 30),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R Z280 u78 78),Z3797,Z7423,(R Z280 u78 78)⟩,⟨Z1160,(R (R (R Z4799 u27 27) u78 78) u91 91),Z1160,Z1160⟩,⟨Z2001,Z5329,Z2001,Z2001⟩,⟨Z2859,Z6802,Z2859,Z2859⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4042 u78 78),(R Z7568 u30 30),(R (R Z519 u15 15) u27 27)⟩,⟨Z1330,(R (R Z4911 u15 15) u106 106),Z1330,Z1330⟩,⟨Z2217,(R (R (R Z5478 u27 27) u91 91) u124 124),Z2217,Z2217⟩,⟨(R u57 Z3001 57),Z6944,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u112 Z793 112),(R (R Z4323 u27 27) u91 91),Z7719,(R u112 Z793 112)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z5044 u15 15) u124 124),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5707,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3353,Z7095,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3632,(R Z7298 u77 77),(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),(R Z4698 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5248 u106 106),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2744 117),Z6722,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3840,(R Z7448 u30 30),(R u4 Z339 4)⟩,⟨Z1182,(R (R Z4823 u78 78) u124 124),Z1182,Z1182⟩,⟨Z2034,(R Z5378 u106 106),Z2034,Z2034⟩,⟨Z2903,(R Z6842 u30 30),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z560 4),(R Z4116 u15 15),Z7634,(R u4 Z560 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z4938 u15 15),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2258,(R (R (R Z5507 u27 27) u91 91) u124 124),Z2258,Z2258⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7001,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z888,(R (R (R Z4357 u27 27) u91 91) u124 124),(R (R Z7751 u30 30) u111 111),Z888⟩,⟨Z1723,Z5071,Z1723,Z1723⟩,⟨Z2606,(R Z5750 u124 124),Z2606,Z2606⟩,⟨Z3412,(R Z7125 u111 111),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3471,Z7168,(R u1 Z11 1)⟩,⟨Z947,(R Z4474 u106 106),(R Z7790 u64 64),Z947⟩,⟨Z1788,Z5134,Z1788,Z1788⟩,⟨Z2662,Z5810,Z2662,Z2662⟩⟩,⟨⟨(R u68 Z174 68),Z3696,(R Z7349 u77 77),(R u68 Z174 68)⟩,⟨Z1116,(R (R Z4746 u15 15) u78 78),Z1116,Z1116⟩,⟨Z1951,Z5279,Z1951,Z1951⟩,⟨(R u117 Z2784 117),Z6760,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3881,Z7479,(R u1 Z389 1)⟩,⟨(R Z1232 u96 96),(R (R Z4864 u78 78) u106 106),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u112 Z2076 112),(R (R Z5430 u27 27) u91 91),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2930 121),Z6874,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z623 u15 15) u45 45),Z4206,Z7663,(R (R Z623 u15 15) u45 45)⟩,⟨Z1531,(R (R Z4976 u15 15) u124 124),Z1531,Z1531⟩,⟨(R (R Z2371 u45 45) u48 48),Z5576,(R (R Z2371 u45 45) u48 48),(R (R Z2371 u45 45) u48 48)⟩,⟨(R Z3232 u64 64),Z7046,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3527,(R Z7226 u64 64),(R u65 Z28 65)⟩,⟨(R u4 Z987 4),(R Z4541 u124 124),Z7818,(R u4 Z987 4)⟩,⟨(R u4 Z1822 4),Z5189,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2690,Z5970,Z2690,Z2690⟩⟩,⟨⟨Z242,Z3756,(R Z7388 u77 77),Z242⟩,⟨Z1134,(R Z4775 u78 78),Z1134,Z1134⟩,⟨Z1975,(R Z5310 u124 124),Z1975,Z1975⟩,⟨(R u53 Z2821 53),Z6782,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z462,(R Z4001 u78 78),(R Z7511 u64 64),Z462⟩,⟨(R Z1311 u30 30),(R (R Z4895 u78 78) u124 124),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2157,(R (R Z5462 u27 27) u91 91),Z2157,Z2157⟩,⟨(R u57 Z2951 57),(R Z6900 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z739,Z4266,(R Z7693 u30 30),Z739⟩,⟨Z1595,(R (R Z5016 u15 15) u106 106),Z1595,Z1595⟩,⟨(R u112 Z2498 112),Z5679,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7073,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3589,Z7272,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),Z4604,(R Z7842 u64 64),(R u53 Z1032 53)⟩,⟨(R u68 Z1860 68),(R (R Z5216 u27 27) u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2724 53),(R (R Z6565 u30 30) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z304,Z3806,Z7430,Z304⟩,⟨Z1164,(R (R (R Z4804 u27 27) u78 78) u91 91),Z1164,Z1164⟩,⟨Z2009,(R Z5353 u106 106),Z2009,Z2009⟩,⟨(R Z2881 u64 64),Z6821,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z532,(R Z4048 u78 78),Z7586,Z532⟩,⟨Z1335,(R Z4919 u15 15),Z1335,Z1335⟩,⟨Z2225,(R (R Z5495 u27 27) u91 91),Z2225,Z2225⟩,⟨(R u57 Z3013 57),Z6964,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4331 u27 27) u91 91) u106 106),(R Z7729 u64 64),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),(R Z5050 u15 15),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2576,(R Z5716 u106 106),Z2576,Z2576⟩,⟨Z3372,Z7107,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3641,(R (R Z7304 u77 77) u111 111),(R u4 Z157 4)⟩,⟨Z1082,Z4714,Z1082,Z1082⟩,⟨Z1924,(R Z5255 u124 124),Z1924,Z1924⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6728 u111 111),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u4 Z346 4),Z3859,(R (R Z7452 u30 30) u64 64),(R u4 Z346 4)⟩,⟨(R u32 Z1191 32),(R (R Z4839 u78 78) u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2052 u48 48),Z5386,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2907,(R (R Z6847 u30 30) u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z566 4),Z4124,Z7639,(R u4 Z566 4)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z4951 u15 15),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R Z2268 u48 48),Z5523,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R Z3179 u64 64),(R Z7013 u111 111),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z899,(R (R Z4362 u27 27) u91 91),(R (R Z7756 u30 30) u111 111),Z899⟩,⟨Z1734,Z5087,Z1734,Z1734⟩,⟨Z2610,(R Z5757 u106 106),Z2610,Z2610⟩,⟨Z3418,(R Z7132 u30 30),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3488,(R Z7176 u77 77),(R u1 Z15 1)⟩,⟨Z966,Z4498,Z7799,Z966⟩,⟨Z1797,Z5144,Z1797,Z1797⟩,⟨Z2668,(R Z5815 u124 124),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z181 1),Z3713,(R (R Z7356 u30 30) u77 77),(R u1 Z181 1)⟩,⟨Z1120,(R (R Z4750 u15 15) u78 78),Z1120,Z1120⟩,⟨Z1961,Z5283,Z1961,Z1961⟩,⟨(R u117 Z2788 117),(R Z6768 u77 77),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z410,Z3885,(R Z7485 u64 64),Z410⟩,⟨(R u57 Z1242 57),(R Z4870 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z5448 u27 27) u91 91),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2936 121),Z6879,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z657,Z4230,(R Z7672 u64 64),Z657⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z4998 u15 15),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 Z2388 112),(R Z5660 u124 124),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3237,(R Z7057 u77 77),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3533,(R Z7237 u64 64),(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),(R Z4553 u106 106),(R Z7822 u64 64),(R u68 Z1002 68)⟩,⟨(R u4 Z1831 4),Z5196,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2698,Z6110,Z2698,Z2698⟩⟩,⟨⟨Z250,Z3776,(R (R Z7394 u64 64) u77 77),Z250⟩,⟨Z1146,(R (R Z4781 u78 78) u124 124),Z1146,Z1146⟩,⟨Z1979,(R (R Z5316 u27 27) u91 91),Z1979,Z1979⟩,⟨(R u117 Z2835 117),Z6788,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4010 u78 78) u106 106),Z7520,(R Z490 u106 106)⟩,⟨Z1317,(R Z4899 u78 78),Z1317,Z1317⟩,⟨Z2194,(R (R (R Z5468 u27 27) u91 91) u106 106),Z2194,Z2194⟩,⟨(R u57 Z2955 57),(R Z6917 u77 77),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z754 u77 77) u111 111),Z4298,Z7700,(R (R Z754 u77 77) u111 111)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5020 u15 15) u106 106),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u112 (R Z2502 u111 111) 112),Z5697,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3323,(R Z7079 u111 111),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3596,(R Z7282 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1044,(R Z4612 u124 124),(R (R Z7847 u64 64) u111 111),Z1044⟩,⟨Z1865,(R (R Z5220 u27 27) u91 91),Z1865,Z1865⟩,⟨(R u53 Z2729 53),(R Z6685 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z327,Z3828,(R Z7434 u30 30),Z327⟩,⟨Z1174,(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124),Z1174,Z1174⟩,⟨Z2022,Z5362,Z2022,Z2022⟩,⟨Z2893,(R Z6829 u30 30),Z2893,Z2893⟩⟩,⟨⟨(R Z544 u91 91),(R Z4080 u15 15),Z7616,(R Z544 u91 91)⟩,⟨Z1339,(R Z4926 u15 15),Z1339,Z1339⟩,⟨(R Z2237 u111 111),(R (R Z5499 u27 27) u91 91),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z3050 u91 91) u124 124),Z6976,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4346 u27 27) u91 91),(R Z7735 u30 30),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R (R Z5055 u15 15) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2583,Z5724,Z2583,Z2583⟩,⟨Z3378,Z7114,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3647,(R Z7320 u77 77),(R u68 Z162 68)⟩,⟨(R Z1100 u30 30),(R Z4722 u124 124),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1935,Z5259,Z1935,Z1935⟩,⟨(R u53 Z2756 53),Z6736,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3863,(R Z7460 u64 64),(R u4 Z353 4)⟩,⟨(R u32 Z1200 32),(R (R Z4846 u78 78) u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2056 u48 48),Z5407,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2911,(R Z6855 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u68 Z581 68),Z4142,(R Z7645 u30 30),(R u68 Z581 68)⟩,⟨Z1461,(R (R (R (R Z4956 u15 15) u27 27) u91 91) u106 106),Z1461,Z1461⟩,⟨(R u109 Z2326 109),Z5533,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3183 u30 30),(R Z7021 u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z908,(R (R Z4366 u27 27) u91 91),(R (R Z7762 u30 30) u64 64),Z908⟩,⟨Z1744,(R (R (R Z5092 u27 27) u91 91) u106 106),Z1744,Z1744⟩,⟨Z2634,(R Z5775 u106 106),Z2634,Z2634⟩,⟨Z3425,(R (R Z7136 u30 30) u64 64),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,Z7191,(R u65 Z20 65)⟩,⟨Z970,Z4506,Z7806,Z970⟩,⟨Z1805,(R Z5153 u106 106),Z1805,Z1805⟩,⟨Z2675,Z5859,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z193 1),Z3725,(R (R Z7360 u30 30) u77 77),(R u1 Z193 1)⟩,⟨Z1124,(R (R Z4758 u78 78) u106 106),Z1124,Z1124⟩,⟨Z1966,(R Z5300 u124 124),Z1966,Z1966⟩,⟨(R u53 Z2807 53),(R Z6772 u77 77),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3986 u78 78),Z7495,(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R Z4874 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5452 u27 27) u91 91),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2943 121),(R Z6885 u77 77),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z665,Z4238,(R Z7677 u64 64),Z665⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5003 u15 15),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z5666 u106 106),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z7063 u77 77),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3550,(R Z7247 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4574 u106 106),(R (R Z7831 u64 64) u111 111),(R u68 Z1010 68)⟩,⟨(R u4 Z1837 4),Z5202,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2713 u124 124),(R Z6310 u30 30),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R Z275 u78 78),Z3783,Z7407,(R Z275 u78 78)⟩,⟨Z1154,(R Z4788 u78 78),Z1154,Z1154⟩,⟨Z1986,(R (R Z5323 u27 27) u91 91),Z1986,Z1986⟩,⟨(R u117 Z2845 117),(R Z6792 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z497,(R Z4034 u78 78),Z7540,Z497⟩,⟨Z1326,(R Z4903 u78 78),Z1326,Z1326⟩,⟨Z2207,(R (R (R Z5472 u27 27) u91 91) u106 106),Z2207,Z2207⟩,⟨(R u121 Z2981 121),(R Z6928 u77 77),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z758,Z4306,(R Z7709 u111 111),Z758⟩,⟨(R u32 Z1614 32),(R (R Z5026 u15 15) u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u112 Z2506 112),Z5703,(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3339,Z7084,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3616,(R Z7292 u64 64),(R u4 Z147 4)⟩,⟨(R u117 Z1059 117),(R Z4683 u124 124),(R (R Z7852 u64 64) u111 111),(R u117 Z1059 117)⟩,⟨(R u117 Z1903 117),Z5226,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2737 117),(R Z6715 u77 77),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z332,Z3833,Z7440,Z332⟩,⟨Z1178,(R Z4815 u78 78),Z1178,Z1178⟩,⟨(R Z2028 u111 111),(R Z5370 u124 124),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2899,Z6835,Z2899,Z2899⟩⟩,⟨⟨(R u4 Z551 4),(R Z4106 u15 15),Z7623,(R u4 Z551 4)⟩,⟨Z1409,(R (R Z4934 u15 15) u124 124),Z1409,Z1409⟩,⟨Z2242,(R (R (R Z5503 u27 27) u91 91) u124 124),Z2242,Z2242⟩,⟨(R Z3073 u64 64),Z6987,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z864,(R (R Z4351 u27 27) u91 91),(R Z7744 u30 30),Z864⟩,⟨Z1706,(R Z5063 u106 106),Z1706,Z1706⟩,⟨Z2600,Z5745,Z2600,Z2600⟩,⟨Z3385,Z7119,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3675,(R (R Z7333 u30 30) u77 77),(R u68 Z166 68)⟩,⟨Z1104,(R (R Z4734 u15 15) u78 78),Z1104,Z1104⟩,⟨Z1940,(R Z5265 u124 124),Z1940,Z1940⟩,⟨(R u53 Z2760 53),Z6740,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3873,(R Z7467 u64 64),(R u68 Z367 68)⟩,⟨Z1211,(R Z4850 u78 78),Z1211,Z1211⟩,⟨(R u112 Z2064 112),(R (R Z5420 u27 27) u91 91),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2918 57),(R Z6860 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4176,(R (R Z7649 u30 30) u111 111),(R u68 Z589 68)⟩,⟨(R Z1471 u30 30),(R (R (R Z4962 u15 15) u27 27) u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R u109 (R Z2346 u77 77) 109) u125 125),Z5541,(R (R u109 (R Z2346 u77 77) 109) u125 125),(R (R u109 (R Z2346 u77 77) 109) u125 125)⟩,⟨Z3200,(R Z7030 u64 64),Z3200,Z3200⟩⟩,⟨⟨Z915,(R Z4384 u106 106),(R (R Z7766 u30 30) u111 111),Z915⟩,⟨(R Z1762 u106 106),(R (R Z5098 u27 27) u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2646,(R Z5782 u106 106),Z2646,Z2646⟩,⟨Z3441,Z7148,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3458,Z7163,(R u1 Z7 1)⟩,⟨Z940,(R Z4411 u124 124),(R Z7786 u64 64),Z940⟩,⟨Z1776,(R Z5105 u106 106),Z1776,Z1776⟩,⟨Z2659,(R Z5788 u106 106),Z2659,Z2659⟩⟩,⟨⟨(R u68 Z171 68),Z3690,(R Z7344 u77 77),(R u68 Z171 68)⟩,⟨Z1113,(R (R (R Z4741 u15 15) u78 78) u106 106),Z1113,Z1113⟩,⟨Z1948,(R (R Z5274 u106 106) u124 124),Z1948,Z1948⟩,⟨(R u117 Z2781 117),Z6746,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3878,(R Z7476 u111 111),(R u68 Z378 68)⟩,⟨Z1224,(R (R Z4859 u78 78) u106 106),Z1224,Z1224⟩,⟨(R u112 Z2071 112),(R (R Z5427 u27 27) u91 91),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2927 57),Z6870,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4193 u27 27) u91 91),Z7658,(R Z620 u15 15)⟩,⟨(R (R Z1497 u77 77) u125 125),(R (R Z4969 u15 15) u106 106),(R (R Z1497 u77 77) u125 125),(R (R Z1497 u77 77) u125 125)⟩,⟨Z2367,(R Z5556 u124 124),Z2367,Z2367⟩,⟨(R Z3208 u125 125),Z7038,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3506,Z7211,(R u65 Z25 65)⟩,⟨(R u4 Z982 4),(R Z4514 u106 106),(R Z7814 u64 64),(R u4 Z982 4)⟩,⟨Z1816,Z5182,Z1816,Z1816⟩,⟨Z2681,(R Z5870 u124 124),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z214 65),Z3749,(R Z7379 u77 77),(R u65 Z214 65)⟩,⟨Z1129,(R (R (R Z4769 u27 27) u78 78) u91 91),Z1129,Z1129⟩,⟨Z1972,Z5305,Z1972,Z1972⟩,⟨(R u53 Z2818 53),(R Z6777 u77 77),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z453,(R (R (R Z3991 u27 27) u78 78) u91 91),Z7506,Z453⟩,⟨Z1291,(R Z4892 u78 78),Z1291,Z1291⟩,⟨Z2151,(R (R Z5459 u27 27) u91 91),Z2151,Z2151⟩,⟨(R u57 Z2948 57),Z6892,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z678 u30 30),Z4250,(R (R Z7686 u64 64) u111 111),(R Z678 u30 30)⟩,⟨Z1568,(R Z5010 u15 15),Z1568,Z1568⟩,⟨(R u112 Z2495 112),Z5676,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨(R u112 Z3293 112),Z7070,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3581,(R (R Z7256 u30 30) u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1018,(R Z4582 u106 106),Z7838,Z1018⟩,⟨(R u68 Z1854 68),(R (R Z5211 u27 27) u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2718 u124 124),Z6469,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨Z281,Z3799,(R Z7424 u30 30),Z281⟩,⟨Z1161,(R (R (R Z4801 u27 27) u78 78) u91 91),Z1161,Z1161⟩,⟨Z2003,(R Z5330 u106 106),Z2003,Z2003⟩,⟨Z2875,Z6814,Z2875,Z2875⟩⟩,⟨⟨Z520,(R Z4044 u78 78),Z7576,Z520⟩,⟨Z1331,(R Z4912 u15 15),Z1331,Z1331⟩,⟨Z2219,(R (R Z5479 u27 27) u91 91),Z2219,Z2219⟩,⟨(R u57 Z3002 57),(R Z6945 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4326 u27 27) u91 91),(R Z7722 u64 64),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5045 u15 15),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5713 u106 106),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3355,Z7098,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3633,(R Z7301 u77 77),(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),Z4702,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1913 117),Z5249,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2745 117),Z6724,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3841,(R Z7449 u30 30),(R u4 Z340 4)⟩,⟨(R u32 Z1184 32),(R Z4824 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2040,(R (R Z5379 u106 106) u124 124),Z2040,Z2040⟩,⟨Z2904,(R Z6843 u30 30),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z561 4),(R Z4118 u15 15),Z7635,(R u4 Z561 4)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z4942 u15 15) u106 106),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R Z2264 u48 48),(R (R Z5508 u27 27) u91 91),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7008 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z892,(R (R (R Z4358 u27 27) u91 91) u124 124),(R (R Z7753 u30 30) u64 64),Z892⟩,⟨Z1724,Z5072,Z1724,Z1724⟩,⟨Z2607,(R Z5751 u124 124),Z2607,Z2607⟩,⟨Z3413,Z7126,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3472,(R Z7169 u64 64),(R u1 Z12 1)⟩,⟨Z950,Z4490,(R Z7793 u64 64),Z950⟩,⟨Z1789,(R Z5135 u124 124),Z1789,Z1789⟩,⟨Z2665,(R Z5811 u124 124),Z2665,Z2665⟩⟩,⟨⟨Z175,Z3707,(R (R Z7350 u77 77) u111 111),Z175⟩,⟨Z1117,(R (R Z4747 u15 15) u78 78),Z1117,Z1117⟩,⟨Z1954,Z5280,Z1954,Z1954⟩,⟨(R u117 Z2785 117),(R Z6763 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3882,(R Z7482 u64 64),(R u1 Z392 1)⟩,⟨(R Z1233 u96 96),(R (R (R Z4865 u78 78) u106 106) u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2079,(R (R Z5443 u27 27) u91 91),Z2079,Z2079⟩,⟨(R u121 Z2932 121),(R Z6875 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z653,Z4210,(R Z7666 u64 64),Z653⟩,⟨Z1533,(R Z4991 u15 15),Z1533,Z1533⟩,⟨(R u112 (R u109 Z2376 109) 112),(R Z5585 u124 124),(R u112 (R u109 Z2376 109) 112),(R u112 (R u109 Z2376 109) 112)⟩,⟨(R Z3233 u64 64),Z7049,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3528,Z7227,(R u65 Z29 65)⟩,⟨(R u4 Z989 4),Z4549,Z7819,(R u4 Z989 4)⟩,⟨(R u4 Z1825 4),(R Z5191 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2692,Z6077,Z2692,Z2692⟩⟩,⟨⟨Z243,Z3757,(R (R Z7391 u64 64) u77 77),Z243⟩,⟨Z1135,(R Z4778 u78 78),Z1135,Z1135⟩,⟨Z1976,(R Z5311 u124 124),Z1976,Z1976⟩,⟨(R u53 Z2822 53),(R Z6783 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z464,(R Z4002 u78 78),(R Z7512 u30 30),Z464⟩,⟨(R Z1313 u30 30),(R Z4896 u78 78),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2159,(R (R Z5463 u27 27) u91 91),Z2159,Z2159⟩,⟨(R u57 Z2952 57),Z6906,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z748,(R Z4274 u106 106),(R Z7695 u30 30),Z748⟩,⟨Z1599,(R (R Z5017 u15 15) u106 106),Z1599,Z1599⟩,⟨(R u112 Z2499 112),Z5693,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3317,Z7076,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3591,Z7276,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),Z4608,(R Z7843 u111 111),(R u53 Z1038 53)⟩,⟨(R u68 Z1862 68),(R (R Z5217 u27 27) u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2725 53),(R Z6589 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z316,Z3823,(R Z7431 u111 111),Z316⟩,⟨Z1165,(R (R (R Z4807 u27 27) u78 78) u91 91),Z1165,Z1165⟩,⟨Z2010,Z5354,Z2010,Z2010⟩,⟨(R Z2883 u64 64),Z6823,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4057 u15 15),(R Z7587 u64 64),(R Z540 u91 91)⟩,⟨Z1336,(R Z4921 u15 15),Z1336,Z1336⟩,⟨Z2230,(R (R (R Z5496 u27 27) u91 91) u124 124),Z2230,Z2230⟩,⟨(R u121 Z3036 121),Z6965,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4333 u27 27) u91 91),(R (R Z7731 u64 64) u111 111),(R u1 Z825 1)⟩,⟨(R u1 Z1672 1),(R Z5052 u15 15),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2579,Z5720,Z2579,Z2579⟩,⟨Z3373,(R Z7108 u30 30),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3642,(R Z7305 u77 77),(R u4 Z158 4)⟩,⟨Z1088,Z4718,Z1088,Z1088⟩,⟨Z1928,Z5256,Z1928,Z1928⟩,⟨Z2753,(R Z6732 u77 77),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z347 4),Z3860,Z7455,(R u4 Z347 4)⟩,⟨(R u32 Z1193 32),(R Z4840 u78 78),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2053,(R Z5387 u124 124),Z2053,Z2053⟩,⟨Z2908,Z6850,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z574 68),Z4126,Z7641,(R u68 Z574 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z4952 u15 15) u27 27) u91 91),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u112 Z2273 112),(R Z5529 u124 124),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7015 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z901,(R (R Z4363 u27 27) u91 91),(R (R Z7758 u30 30) u64 64),Z901⟩,⟨Z1735,(R (R Z5088 u27 27) u91 91),Z1735,Z1735⟩,⟨Z2611,(R (R Z5758 u106 106) u124 124),Z2611,Z2611⟩,⟨Z3420,(R Z7133 u30 30),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3489,(R Z7177 u77 77),(R u1 Z16 1)⟩,⟨(R Z967 u91 91),(R Z4501 u124 124),(R Z7800 u111 111),(R Z967 u91 91)⟩,⟨Z1799,(R Z5145 u124 124),Z1799,Z1799⟩,⟨Z2671,Z5853,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z186 1),Z3715,(R (R Z7357 u30 30) u77 77),(R u1 Z186 1)⟩,⟨Z1121,(R (R (R Z4753 u27 27) u78 78) u91 91),Z1121,Z1121⟩,⟨Z1962,Z5284,Z1962,Z1962⟩,⟨(R u117 Z2789 117),(R (R Z6769 u30 30) u77 77),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3886,(R Z7486 u111 111),(R u65 Z415 65)⟩,⟨(R u57 Z1253 57),(R Z4871 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2123 121),(R (R Z5449 u27 27) u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2937 121),(R Z6880 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z659,Z4231,Z7674,Z659⟩,⟨(R Z1548 u96 96),(R (R Z4999 u15 15) u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2418,Z5661,Z2418,Z2418⟩,⟨Z3244,(R (R Z7058 u30 30) u77 77),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3534,Z7242,(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),(R Z4554 u106 106),(R Z7824 u111 111),(R u68 Z1004 68)⟩,⟨(R u4 Z1833 4),Z5197,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2699,(R Z6234 u77 77),Z2699,Z2699⟩⟩,⟨⟨Z251,Z3778,(R (R (R Z7396 u64 64) u77 77) u111 111),Z251⟩,⟨Z1150,(R Z4782 u78 78),Z1150,Z1150⟩,⟨Z1981,(R (R (R Z5317 u27 27) u91 91) u106 106),Z1981,Z1981⟩,⟨(R u117 Z2836 117),Z6789,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4011 u78 78) u106 106),(R Z7521 u64 64),(R (R Z491 u78 78) u106 106)⟩,⟨Z1319,(R Z4900 u78 78),Z1319,Z1319⟩,⟨Z2195,(R (R (R Z5469 u27 27) u91 91) u106 106),Z2195,Z2195⟩,⟨(R u57 Z2956 57),(R Z6919 u77 77),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z755 u77 77) u111 111),(R Z4301 u124 124),Z7701,(R (R Z755 u77 77) u111 111)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5023 u15 15),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z5699 u124 124),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3331,Z7080,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3613,Z7283,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1053 117),Z4678,(R Z7848 u64 64),(R u117 Z1053 117)⟩,⟨Z1871,(R (R Z5221 u27 27) u91 91),Z1871,Z1871⟩,⟨(R u53 Z2732 53),(R Z6697 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z328,Z3829,Z7435,Z328⟩,⟨Z1175,(R (R (R Z4811 u27 27) u78 78) u91 91),Z1175,Z1175⟩,⟨(R Z2024 u111 111),(R Z5363 u106 106),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2894,Z6830,Z2894,Z2894⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4084 u15 15) u106 106),Z7619,(R Z545 u91 91)⟩,⟨Z1340,(R (R Z4927 u15 15) u106 106),Z1340,Z1340⟩,⟨(R Z2238 u111 111),(R (R (R Z5500 u27 27) u91 91) u124 124),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3060,Z6980,Z3060,Z3060⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4347 u27 27) u91 91),(R Z7737 u30 30),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),(R (R Z5058 u27 27) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2585,Z5738,Z2585,Z2585⟩,⟨Z3380,(R Z7115 u111 111),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3651,(R Z7323 u77 77),(R u68 Z163 68)⟩,⟨(R Z1101 u30 30),(R Z4725 u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1937,Z5262,Z1937,Z1937⟩,⟨(R u53 Z2757 53),Z6737,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3864,Z7462,(R u68 Z361 68)⟩,⟨(R u32 Z1202 32),(R Z4847 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u112 Z2058 112),Z5414,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2914 57),Z6857,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4166,(R Z7646 u30 30),(R u68 Z583 68)⟩,⟨Z1464,(R (R (R Z4957 u15 15) u27 27) u91 91),Z1464,Z1464⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z5536,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7023,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z911,(R (R Z4367 u27 27) u91 91),(R (R Z7763 u30 30) u111 111),Z911⟩,⟨Z1750,(R (R Z5093 u27 27) u91 91),Z1750,Z1750⟩,⟨Z2635,(R (R Z5776 u106 106) u124 124),Z2635,Z2635⟩,⟨Z3427,Z7139,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,Z7195,(R u65 Z21 65)⟩,⟨(R u4 Z973 4),Z4507,(R Z7807 u64 64),(R u4 Z973 4)⟩,⟨Z1808,(R Z5155 u106 106),Z1808,Z1808⟩,⟨Z2677,(R Z5860 u124 124),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z202 65),Z3726,(R (R (R Z7361 u30 30) u64 64) u77 77),(R u65 Z202 65)⟩,⟨Z1125,(R Z4762 u78 78),Z1125,Z1125⟩,⟨Z1968,Z5301,Z1968,Z1968⟩,⟨(R u53 Z2808 53),(R Z6773 u77 77),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3987 u78 78),Z7497,(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R Z4875 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2138,(R (R Z5453 u27 27) u91 91),Z2138,Z2138⟩,⟨(R u121 Z2944 121),Z6886,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z667,Z4240,Z7678,Z667⟩,⟨Z1553,(R Z5006 u15 15),Z1553,Z1553⟩,⟨(R u112 Z2491 112),(R Z5668 u106 106),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨(R Z3259 u125 125),(R Z7064 u77 77),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3563,(R Z7250 u30 30),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4576 u106 106),(R Z7832 u64 64),(R u68 Z1012 68)⟩,⟨(R u4 Z1838 4),(R Z5205 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2714 u124 124),Z6377,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R Z276 u78 78),Z3784,Z7419,(R Z276 u78 78)⟩,⟨Z1156,(R (R Z4789 u78 78) u106 106),Z1156,Z1156⟩,⟨Z1995,(R (R (R Z5324 u27 27) u91 91) u124 124),Z1995,Z1995⟩,⟨(R u117 Z2846 117),Z6795,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4037 u78 78) u124 124),Z7557,(R (R Z514 u15 15) u27 27)⟩,⟨Z1327,(R Z4904 u15 15),Z1327,Z1327⟩,⟨Z2210,(R (R Z5475 u27 27) u91 91),Z2210,Z2210⟩,⟨(R (R Z2998 u106 106) u124 124),Z6934,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u32 Z770 32),(R (R Z4314 u27 27) u91 91),(R Z7711 u64 64),(R u32 Z770 32)⟩,⟨(R u32 Z1623 32),(R Z5027 u15 15),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5704,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3341,Z7087,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3617,(R Z7295 u77 77),(R u4 Z148 4)⟩,⟨(R u117 Z1062 117),Z4686,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5229,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2740 117),Z6716,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z333,Z3835,Z7442,Z333⟩,⟨Z1179,(R (R Z4816 u78 78) u106 106),Z1179,Z1179⟩,⟨(R Z2029 u111 111),Z5371,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2900,(R Z6836 u111 111),Z2900,Z2900⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4109 u15 15) u124 124),(R Z7629 u64 64),(R u4 Z554 4)⟩,⟨(R u32 Z1412 32),(R Z4935 u15 15),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2245,(R (R Z5504 u27 27) u91 91),Z2245,Z2245⟩,⟨(R Z3074 u64 64),Z6988,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z882,(R (R Z4352 u27 27) u91 91),(R (R Z7745 u30 30) u111 111),Z882⟩,⟨Z1712,Z5064,Z1712,Z1712⟩,⟨Z2601,Z5746,Z2601,Z2601⟩,⟨Z3386,Z7122,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3677,(R Z7337 u77 77),(R u68 Z167 68)⟩,⟨Z1105,(R (R (R (R Z4736 u15 15) u27 27) u78 78) u91 91),Z1105,Z1105⟩,⟨Z1942,Z5266,Z1942,Z1942⟩,⟨(R u53 Z2761 53),Z6742,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3874,Z7468,(R u68 Z371 68)⟩,⟨Z1212,(R Z4853 u78 78),Z1212,Z1212⟩,⟨(R u112 Z2065 112),(R (R (R Z5421 u27 27) u91 91) u106 106),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2920 57),Z6861,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4177 u124 124),(R Z7650 u30 30),(R u68 Z590 68)⟩,⟨Z1474,(R (R (R (R Z4963 u15 15) u27 27) u91 91) u124 124),Z1474,Z1474⟩,⟨(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125),(R Z5545 u106 106),(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125)⟩,⟨Z3204,(R Z7031 u111 111),Z3204,Z3204⟩⟩,⟨⟨Z916,Z4398,(R (R (R Z7767 u30 30) u64 64) u111 111),Z916⟩,⟨(R Z1763 u106 106),(R (R (R Z5099 u27 27) u91 91) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2647,(R Z5784 u106 106),Z2647,Z2647⟩,⟨Z3443,(R Z7149 u111 111),Z3443,Z3443⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37295 ok37295)
