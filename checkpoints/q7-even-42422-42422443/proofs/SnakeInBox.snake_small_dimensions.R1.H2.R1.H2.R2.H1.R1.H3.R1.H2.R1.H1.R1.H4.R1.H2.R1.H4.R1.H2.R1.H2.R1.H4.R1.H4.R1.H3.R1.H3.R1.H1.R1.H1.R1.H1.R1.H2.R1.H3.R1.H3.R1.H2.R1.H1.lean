import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s30519 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178841) (lf 7010609525898806263864) (lf 90117)) (node (lf 99517413499043) (lf 102265185058846) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840344261) (lf 125351171489876) (lf 125907840344261) (lf 125907840344261)) (node (lf 909411) (lf 747675609777618958) (lf 909411) (lf 909411))) (node (node (lf 1253521) (lf 8925921287) (lf 127558113624158) (lf 1253521)) (node (lf 26941055082509) (lf 117659421818926) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124496039062568972) (lf 124804636852246) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974931) (lf 7674674278363839266836) (lf 974931) (lf 974931))) (node (node (lf 14027071633) (lf 13691314252) (lf 14027071633) (lf 14027071633)) (node (lf 97318457409704) (lf 13690830902) (lf 97318457409704) (lf 97318457409704)) (node (lf 981902380672499858) (lf 1022431477776384068) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 14020088513050675347516) (lf 990895282181341206) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12550660235) (lf 98962892029980) (lf 12550660235) (lf 12550660235)) (node (lf 11585104751533025091626) (lf 119860592590926) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 69825364418591) (lf 6936804511016068513804) (lf 69825364418591) (lf 69825364418591)) (node (lf 3178789) (lf 8560172043696106668064) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1138823) (lf 3391845) (lf 990906279579484216) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 7896134291938117009438) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118211393151171) (lf 1022405085738827788) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859787) (lf 7674701296663068655630) (lf 1859787) (lf 1859787))) (node (node (lf 1400971) (lf 86870479126558) (lf 1400971) (lf 1400971)) (node (lf 130304007577741) (lf 9298086850338686091310) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 1022435873407041568) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 8560145015501272629268) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 1089648) (lf 1220629) (lf 1220629)) (node (lf 837768498751226002) (lf 113257214492726) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48934106488855) (lf 120960775381080) (lf 48934106488855) (lf 48934106488855)) (node (lf 115457101795695841518534718) (lf 120956346155030) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1279055281669775372) (lf 14362001436) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 33538661785629) (lf 14362214486) (lf 33538661785629) (lf 33538661785629)) (node (lf 827491) (lf 855760901323079692) (lf 827491) (lf 827491)) (node (lf 3244337) (lf 990893084097576996) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1155205) (lf 3408241) (lf 990899682912272446) (lf 1155205)) (node (lf 3825606697) (lf 11543167020) (lf 3825606697) (lf 3825606697)) (node (lf 7047159881) (lf 1022408384407977998) (lf 7047159881) (lf 7047159881)) (node (lf 15906676941) (lf 6789077440436839301140) (lf 15906676941) (lf 15906676941))) (node (node (lf 43433863667727) (lf 11677319175) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637904994319) (lf 837768490630168628) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071971074416656582) (lf 1022424878693253158) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16443547829) (lf 6493974572352735019030) (lf 16443547829) (lf 16443547829))) (node (node (lf 118207768879251) (lf 8926314580) (lf 118207768879251) (lf 118207768879251)) (node (lf 103915996881045) (lf 125356808634426) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108004270018969750) (lf 6051198665889813790732) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3260681) (lf 6936768493214165762080) (lf 3260681) (lf 3260681))) (node (node (lf 88521357582479) (lf 113256543404060) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216705591) (lf 17046683760) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108474179749) (lf 7010429358823966933006) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440955) (lf 990895283255083046) (lf 3440955) (lf 3440955)))) (node (node (node (lf 598023) (lf 3187075) (lf 7969930297422576746566) (lf 598023)) (node (lf 3959808043) (lf 9298122878036193493036) (lf 3959808043) (lf 3959808043)) (node (lf 13893214411) (lf 1022420479438716948) (lf 13893214411) (lf 13893214411)) (node (lf 7449731119) (lf 720657310548230164) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473615) (lf 8926167094) (lf 3288473615) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 139650057355316) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432137) (lf 1022431476971077688) (lf 14027432137) (lf 14027432137)) (node (lf 7852466233) (lf 7674593214670058078230) (lf 7852466233) (lf 7852466233))) (node (node (lf 3825475609) (lf 10603446300) (lf 3825475609) (lf 3825475609)) (node (lf 1515577) (lf 8412697184591615311930) (lf 1515577) (lf 1515577)) (node (lf 14832853195) (lf 6493974566855176880140) (lf 14832853195) (lf 14832853195)) (node (lf 3293461) (lf 7231970441589584003104) (lf 3293461) (lf 3293461))) (node (node (lf 1335331) (lf 7527055295275178770462) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 1144027563506171982) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498665) (lf 6125039686479826386958) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440973) (lf 990895283926171696) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 155655) (lf 3359067) (lf 990895284463042616) (lf 155655)) (node (lf 125905692598437) (lf 112160789856286) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026932878448541828) (lf 9371927891819419615318) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 811083) (lf 990888684574605326) (lf 811083) (lf 811083))) (node (node (lf 1646745) (lf 102263507337244) (lf 1646745) (lf 1646745)) (node (lf 90673421238059478307651596) (lf 11677859886) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793849485) (lf 1022408385615937568) (lf 121509793849485) (lf 121509793849485)) (node (lf 679987) (lf 8560117993903508357140) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 688135) (lf 1543675923) (lf 1543675923)) (node (lf 97318323159184) (lf 14630469686) (lf 97318323159184) (lf 97318323159184)) (node (lf 64327403610181) (lf 1044959921273897028) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980549853) (lf 990896381692985366) (lf 16980549853) (lf 16980549853))) (node (node (lf 14698373259) (lf 112155286749212) (lf 14698373259) (lf 14698373259)) (node (lf 12685107379) (lf 138552290541646) (lf 12685107379) (lf 12685107379)) (node (lf 12913288357382577569822) (lf 828739303558807564) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3309861) (lf 990906277968871456) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204363) (lf 3359079) (lf 120958627856440) (lf 1204363)) (node (lf 783718705347707014) (lf 86868935475230) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 963883583378350214) (lf 828739303894351884) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1941613) (lf 882783598598979598) (lf 1941613) (lf 1941613))) (node (node (lf 80999653353768227677749252) (lf 837764097616855084) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304812884109) (lf 95665028497454) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232238784583) (lf 1044959918857977888) (lf 52232238784583) (lf 52232238784583)) (node (lf 1024117) (lf 882786897133862932) (lf 1024117) (lf 1024117))) (node (node (lf 83418980840614172431630340) (lf 16912523388) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538930286613) (lf 117654589980726) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511405016791359471638) (lf 15235514462) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1148555360443678910) (lf 6936714450018637217824) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 34636831121431) (lf 917532) (lf 34636831121431) (lf 34636831121431)) (node (lf 11658900734476825231388) (lf 14630568026) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1859779) (lf 8560172032700990390284) (lf 1859779) (lf 1859779)) (node (lf 3391797) (lf 1044956070835716132) (lf 3391797) (lf 3391797)))) (node (node (node (lf 122887) (lf 3359091) (lf 120959030509630) (lf 122887)) (node (lf 11879653543) (lf 11543412780) (lf 11879653543) (lf 11879653543)) (node (lf 15638012103) (lf 1022435872199081998) (lf 15638012103) (lf 15638012103)) (node (lf 15906480301) (lf 990874391325884436) (lf 15906480301) (lf 15906480301))) (node (node (lf 81605370723245044590043142) (lf 98964972421172) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 97318524510351) (lf 7600896326860307644468) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071971074416623758) (lf 1044959919260631078) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 974951) (lf 7231844335302459260950) (lf 974951) (lf 974951))) (node (node (lf 7895918115861830975622) (lf 138547391594580) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002839869819446395028) (lf 139650460008506) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973385289) (lf 7010429357724455305228) (lf 5973385289) (lf 5973385289)) (node (lf 3244301) (lf 990888685782564896) (lf 3244301) (lf 3244301))) (node (node (lf 12819095703) (lf 7516880924) (lf 12819095703) (lf 12819095703)) (node (lf 34638307647519) (lf 927853680270098508) (lf 34638307647519) (lf 34638307647519)) (node (lf 9003074085041039229124) (lf 666610816484802574) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244349) (lf 855775194974240806) (lf 3244349) (lf 3244349)))) (node (node (node (lf 335897) (lf 3416479) (lf 990910678565584966) (lf 335897)) (node (lf 11745468587) (lf 98967723868206) (lf 11745468587) (lf 11745468587)) (node (lf 13893198019) (lf 1022435872601735188) (lf 13893198019) (lf 13893198019)) (node (lf 139654017433774) (lf 8560027921910960783380) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 5435957261) (lf 8926396470) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 963869282075836468) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 1044959920468590648) (lf 5839167571) (lf 5839167571)) (node (lf 1693418338862694456) (lf 7010555464011580047382) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10805780631) (lf 86868263944220) (lf 10805780631) (lf 10805780631)) (node (lf 3825639449) (lf 1135009369001164858) (lf 3825639449) (lf 3825639449)) (node (lf 16980353243) (lf 990879888347234316) (lf 16980353243) (lf 16980353243)) (node (lf 3227927) (lf 846764697184600096) (lf 3227927) (lf 3227927))) (node (node (lf 11476967587) (lf 783713204097630238) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 963883577471844430) (lf 13624729795) (lf 13624729795)) (node (lf 7584161865) (lf 7010483402019495477262) (lf 7584161865) (lf 7584161865)) (node (lf 3457359) (lf 8560145030894435418160) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 548875) (lf 3490139) (lf 990896383974686776) (lf 548875)) (node (lf 8412490009117514285188) (lf 119857371365406) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630151028807) (lf 1026940568653824090) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958125) (lf 7305739393590442262542) (lf 1958125) (lf 1958125))) (node (node (lf 1006739467) (lf 7516422151) (lf 1006739467) (lf 1006739467)) (node (lf 103915460059301) (lf 7896125293534955274286) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301325) (lf 855771896774901792) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007267) (lf 7969840197942238478356) (lf 2007267) (lf 2007267))) (node (node (lf 1220755) (lf 14362001415) (lf 1220755) (lf 1220755)) (node (lf 3959873587) (lf 16912449590) (lf 3959873587) (lf 3959873587)) (node (lf 102762974708232082422267924) (lf 124807858077766) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16980353213) (lf 7674737329858134196246) (lf 16980353213) (lf 16980353213))) (node (node (lf 119859250970762) (lf 7516635164) (lf 119859250970762) (lf 119859250970762)) (node (lf 9224227824150620029098) (lf 15301640276) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832771233) (lf 7674692288364302270476) (lf 14832771233) (lf 14832771233)) (node (lf 3260711) (lf 8560262115688654241824) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3539303) (lf 8560145037491505184828) (lf 1597587)) (node (lf 1384489) (lf 9298140884738121613342) (lf 1384489) (lf 1384489)) (node (lf 5436416071) (lf 1022425976460066828) (lf 5436416071) (lf 5436416071)) (node (lf 7584194605) (lf 990906276760911886) (lf 7584194605) (lf 7584194605))) (node (node (lf 112711552835723) (lf 1026915279751708679) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488486540) (lf 9371909855430677545006) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644900102929465414) (lf 1022424878559035428) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389566565) (lf 990906277163565076) (lf 8389566565) (lf 8389566565))) (node (node (lf 98966046916740) (lf 112157702848519) (lf 98966046916740) (lf 98966046916740)) (node (lf 93091568025198314593337364) (lf 125351171489846) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441649815) (lf 5903597691702104670220) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326211) (lf 738678306127511584) (lf 3326211) (lf 3326211))) (node (node (lf 52231030448159) (lf 963882476215304220) (lf 52231030448159) (lf 52231030448159)) (node (lf 139100905971885) (lf 15301656676) (lf 139100905971885) (lf 139100905971885)) (node (lf 107598678076773038304280644) (lf 990910674673270796) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522869) (lf 792724800190939174) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1171591) (lf 3506547) (lf 8560181070686570725444) (lf 1171591)) (node (lf 12416524453) (lf 11543560236) (lf 12416524453) (lf 12416524453)) (node (lf 14564335817) (lf 1022399588717477908) (lf 14564335817) (lf 14564335817)) (node (lf 8523751535) (lf 6493974571253223391252) (lf 8523751535) (lf 8523751535))) (node (node (lf 6420178585566483398790) (lf 98964972814388) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131404458762415) (lf 113261777895476) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843434569) (lf 120958091026480) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523800663) (lf 990879889018322966) (lf 8523800663) (lf 8523800663))) (node (node (lf 1253401) (lf 117656804786262) (lf 1253401) (lf 1253401)) (node (lf 31339772796967) (lf 927843783457488954) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384921) (lf 666609716973174796) (lf 14564384921) (lf 14564384921)) (node (lf 3211535) (lf 7010591498306157215776) (lf 3211535) (lf 3211535))) (node (node (lf 1318945) (lf 125351842578460) (lf 1318945) (lf 1318945)) (node (lf 105015911243935) (lf 1144026463994544204) (lf 105015911243935) (lf 105015911243935)) (node (lf 9003074083391570215076) (lf 6789077437138304417806) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260741) (lf 6936804530807277813808) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1187975) (lf 3539325) (lf 990910679236673616) (lf 1187975)) (node (lf 11745452195) (lf 918829986595913774) (lf 11745452195) (lf 11745452195)) (node (lf 14698504331) (lf 1022405086409916438) (lf 14698504331) (lf 14698504331)) (node (lf 13577312605488510992464) (lf 7010555462912068419604) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731956877) (lf 12483338298) (lf 9731956877) (lf 9731956877)) (node (lf 62125695672337) (lf 981883682330198068) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107619411) (lf 972880880249536572) (lf 6107619411) (lf 6107619411)) (node (lf 1007707) (lf 792716004097916950) (lf 1007707) (lf 1007707))) (node (node (lf 12416393365) (lf 11677319196) (lf 12416393365) (lf 12416393365)) (node (lf 12416614552) (lf 119860458373196) (lf 12416614552) (lf 12416614552)) (node (lf 52232909938767) (lf 990883186882166796) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375389) (lf 7674701306558673305632) (lf 3375389) (lf 3375389))) (node (node (lf 8338730055520019054755) (lf 98966650126366) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505150531) (lf 9371927887421373104206) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108407095464) (lf 7969714093854136991758) (lf 128108407095464) (lf 128108407095464)) (node (lf 3342673) (lf 891809489551409200) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 7674737348549831868472) (lf 1138821)) (node (lf 1368103) (lf 138549069316126) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 124807724097604) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958115) (lf 7010609502809062080526) (lf 1958115) (lf 1958115))) (node (node (lf 13624254603) (lf 918821194462494750) (lf 13624254603) (lf 13624254603)) (node (lf 97318390243469) (lf 7896134300734210031662) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 1022424878290599968) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023635) (lf 7231979442191768993812) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 15301640199) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 1144026463994478646) (lf 12148170915) (lf 12148170915)) (node (lf 48934106587207) (lf 120960238510160) (lf 48934106587207) (lf 48934106587207)) (node (lf 14093884496544902529118) (lf 936831192174034966) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 33537319477269) (lf 102262098051100) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860085) (lf 17046683732) (lf 68723570860085) (lf 68723570860085)) (node (lf 1777825) (lf 8560136003903971360780) (lf 1777825) (lf 1777825)) (node (lf 3457325) (lf 8560036937906308562980) (lf 3457325) (lf 3457325)))) (node (node (node (lf 106501) (lf 3506539) (lf 990910677894496316) (lf 106501)) (node (lf 7046766631) (lf 95669054717996) (lf 7046766631) (lf 7046766631)) (node (lf 5973286981) (lf 124803965763596) (lf 5973286981) (lf 5973286981)) (node (lf 8389501005) (lf 1044956069359321102) (lf 8389501005) (lf 8389501005))) (node (node (lf 918828891447050372) (lf 1144008871808172039) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941189349415) (lf 1026916379398012974) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405666967751) (lf 1044959919126413348) (lf 131405666967751) (lf 131405666967751)) (node (lf 7852564533) (lf 8560262109091584475156) (lf 7852564533) (lf 7852564533))) (node (node (lf 84022336846697872777953286) (lf 113257214492679) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916265447589) (lf 113262180548666) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108004270019068102) (lf 7674485122781442850828) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3383707) (lf 7674593220167616217120) (lf 3383707) (lf 3383707))) (node (node (lf 52231030431759) (lf 1144026463994478620) (lf 52231030431759) (lf 52231030431759)) (node (lf 138551150149804) (lf 917606) (lf 138551150149804) (lf 138551150149804)) (node (lf 130307766132933) (lf 5903624714399380570126) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227961) (lf 7674674288259443916838) (lf 3227961) (lf 3227961)))) (node (node (node (lf 57349) (lf 3408249) (lf 990910678431367236) (lf 57349)) (node (lf 15637881001) (lf 918828889500385324) (lf 15637881001) (lf 15637881001)) (node (lf 5302231115) (lf 1022413882368851988) (lf 5302231115) (lf 5302231115)) (node (lf 7449927759) (lf 7305631310497920057364) (lf 7449927759) (lf 7449927759))) (node (node (lf 7600842271574514024582) (lf 1089590) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015105872015) (lf 125356405981236) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448525) (lf 1022420481854636088) (lf 14027448525) (lf 14027448525)) (node (lf 7986667575) (lf 738672808569372694) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972893719) (lf 125353251881060) (lf 5972893719) (lf 5972893719)) (node (lf 34638307581975) (lf 9371873833230728282170) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558312547588464722) (lf 7674521151578461880332) (lf 1558312547588464722) (lf 1558312547588464722)) (node (lf 3178773) (lf 990893083829141536) (lf 3178773) (lf 3178773))) (node (node (lf 1297054836503805968) (lf 94568603549726) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 105015844126878) (lf 9298185946023162839116) (lf 105015844126878) (lf 105015844126878)) (node (lf 108203214782563297027211302) (lf 7969669057857863204878) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227975) (lf 828759094768107568) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1187973) (lf 3441023) (lf 1044956073788506192) (lf 1187973)) (node (lf 12550758539) (lf 9297996778346138517550) (lf 12550758539) (lf 12550758539)) (node (lf 44535388872717) (lf 1022425977131155478) (lf 44535388872717) (lf 44535388872717)) (node (lf 958563) (lf 8560081965106489327636) (lf 958563) (lf 958563))) (node (node (lf 10805715085) (lf 102263507779642) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914660876304) (lf 1135006070466281524) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134467) (lf 1022424880303865918) (lf 14430134467) (lf 14430134467)) (node (lf 2056411) (lf 7969822184643240591382) (lf 2056411) (lf 2056411))) (node (node (lf 14564139161) (lf 12080021532) (lf 14564139161) (lf 14564139161)) (node (lf 1531963) (lf 138552156323916) (lf 1531963) (lf 1531963)) (node (lf 52232909873183) (lf 7674638245168773726220) (lf 52232909873183) (lf 52232909873183)) (node (lf 3211553) (lf 8560145022098342395936) (lf 3211553) (lf 3211553))) (node (node (lf 88255274378863047984037892) (lf 86867056181278) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926090784102505085681668) (lf 117654589980756) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909421) (lf 990882087504740366) (lf 909421) (lf 909421)) (node (lf 3490133) (lf 8560226095687728234544) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 7231970454783723536440) (lf 155653)) (node (lf 125905692565667) (lf 7600896314765679738910) (lf 125905692565667) (lf 125905692565667)) (node (lf 918844288368394372) (lf 7517028436) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1007727) (lf 6936768483318561112078) (lf 1007727) (lf 1007727))) (node (node (lf 1384593) (lf 98964972404764) (lf 1384593) (lf 1384593)) (node (lf 33538393350157) (lf 119858445107246) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724082885) (lf 137998776385558) (lf 114912724082885) (lf 114912724082885)) (node (lf 974899) (lf 7969822183543728963604) (lf 974899) (lf 974899))) (node (node (lf 14027202705) (lf 13825531982) (lf 14027202705) (lf 14027202705)) (node (lf 797232803100295312) (lf 13825065014) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48933972369477) (lf 1022435875822960708) (lf 48933972369477) (lf 48933972369477)) (node (lf 1711436586065756220) (lf 846759199626461206) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 14698143883) (lf 98963563118620) (lf 14698143883) (lf 14698143883)) (node (lf 11585104750433446281258) (lf 125358150811726) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 69825364353055) (lf 7231952416195958210572) (lf 69825364353055) (lf 69825364353055)) (node (lf 3195173) (lf 7674737335355692335136) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1204359) (lf 3424613) (lf 936849883871707192) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 9371873817837565493278) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7896134315035445444742) (lf 1022407284762116108) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859755) (lf 990896381156114446) (lf 1859755) (lf 1859755))) (node (node (lf 1663115) (lf 1144001175697211422) (lf 1663115) (lf 1663115)) (node (lf 103915460010125) (lf 9371873826633658515502) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898083468) (lf 120957017284640) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1728691) (lf 7305793440084505690132) (lf 1728691) (lf 1728691))) (node (node (lf 46732801187861) (lf 917511) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 1135020364117164086) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 124809335472216) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783983) (lf 1044917583902130198) (lf 17114783983) (lf 17114783983))) (node (node (lf 1279055281468375052) (lf 14630469660) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 68723570810925) (lf 138552827412566) (lf 68723570810925) (lf 68723570810925)) (node (lf 843875) (lf 8560145011103226118156) (lf 843875) (lf 843875)) (node (lf 3260721) (lf 8560118002699601379364) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1220741) (lf 3441009) (lf 990906279982137406) (lf 1220741)) (node (lf 7046832169) (lf 102266124582956) (lf 7046832169) (lf 7046832169)) (node (lf 13490512069) (lf 1022413881966198798) (lf 13490512069) (lf 13490512069)) (node (lf 15906676909) (lf 7010438369321756573716) (lf 15906676909) (lf 15906676909))) (node (node (lf 81604190059559036492267526) (lf 11678048302) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34637770711055) (lf 12080037940) (lf 34637770711055) (lf 34637770711055)) (node (lf 936862535504150670) (lf 1022425978204897318) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 138554908639412) (lf 6789122477532624715798) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 118208171548823) (lf 7516880901) (lf 118208171548823) (lf 118208171548823)) (node (lf 6936804533563976614036) (lf 12483084346) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108003719927611542) (lf 6493920523659648335884) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293449) (lf 7010555469509138186272) (lf 3293449) (lf 3293449))) (node (node (lf 105014166282391) (lf 117653516222492) (lf 105014166282391) (lf 105014166282391)) (node (lf 34638576082975) (lf 139654889193596) (lf 34638576082975) (lf 34638576082975)) (node (lf 134706081079493) (lf 7305577264003856629774) (lf 134706081079493) (lf 134706081079493)) (node (lf 3473723) (lf 8560136018197622521894) (lf 3473723) (lf 3473723)))) (node (node (node (lf 204817) (lf 3219847) (lf 990906280519008326) (lf 204817)) (node (lf 3154468875) (lf 981879284283686956) (lf 3154468875) (lf 3154468875)) (node (lf 13758980291) (lf 1022424877485293588) (lf 13758980291) (lf 13758980291)) (node (lf 17114718415) (lf 8560009907512451268628) (lf 17114718415) (lf 17114718415))) (node (node (lf 5435957263) (lf 125351036895237) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715651726) (lf 918833287546896436) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432081) (lf 972878681226281016) (lf 14027432081) (lf 14027432081)) (node (lf 7047159865) (lf 990883187553255446) (lf 7047159865) (lf 7047159865))) (node (node (lf 5972959257) (lf 927828389891653660) (lf 5972959257) (lf 5972959257)) (node (lf 3825655861) (lf 9371927876426256826426) (lf 3825655861) (lf 3825655861)) (node (lf 14698569931) (lf 6789122472035066576908) (lf 14698569931) (lf 14698569931)) (node (lf 3326229) (lf 7674692299359418548256) (lf 3326229) (lf 3326229))) (node (node (lf 2617548835) (lf 783713202218582046) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 8043744299713359953998) (lf 13356277955) (lf 13356277955)) (node (lf 7584161895) (lf 6493974567954688507918) (lf 7584161895) (lf 7584161895)) (node (lf 3457357) (lf 846773493277622320) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286727) (lf 3391835) (lf 846777891324133432) (lf 286727)) (node (lf 125906229469349) (lf 113260301500446) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026932878649892996) (lf 1026938369630568534) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 811051) (lf 792711606051405838) (lf 811051) (lf 811051))) (node (node (lf 1646761) (lf 1089564) (lf 1646761) (lf 1646761)) (node (lf 90673421238057828838834188) (lf 138550143057966) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301381) (lf 1022413883174158368) (lf 121510062301381) (lf 121510062301381)) (node (lf 111830139851395718072385586) (lf 7010609506107596963860) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3422724115) (lf 1106004) (lf 3422724115) (lf 3422724115)) (node (lf 1466419) (lf 15301640246) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 1022431477910601798) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549821) (lf 855766398881218582) (lf 16980549821) (lf 16980549821))) (node (node (lf 102265185779850) (lf 5637586972) (lf 102265185779850) (lf 102265185779850)) (node (lf 12685107371) (lf 139651802185806) (lf 12685107371) (lf 12685107371)) (node (lf 14832836817) (lf 8560117989505461846028) (lf 14832836817) (lf 14832836817)) (node (lf 3162407) (lf 936836689732173856) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3408231) (lf 1044956072177893432) (lf 1335435)) (node (lf 92370185240710) (lf 963857189192777758) (lf 92370185240710) (lf 92370185240710)) (node (lf 963883583311200390) (lf 1022418279878557708) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584194661) (lf 7969885230639977381902) (lf 7584194661) (lf 7584194661))) (node (node (lf 81000833945388945089052676) (lf 11543814188) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 1144009971320127534) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523106831) (lf 1022408385884373028) (lf 44535523106831) (lf 44535523106831)) (node (lf 958565) (lf 8560172037099036901396) (lf 958565) (lf 958565))) (node (node (lf 83418980840616371656237060) (lf 16912449543) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339638464533) (lf 119854284357686) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 127558584336488) (lf 119311441748167) (lf 119311441748167)) (node (lf 2089213) (lf 7010501426313609642016) (lf 2089213) (lf 2089213))) (node (node (lf 52229017165847) (lf 16912449564) (lf 52229017165847) (lf 52229017165847)) (node (lf 103916399665325) (lf 14630649946) (lf 103916399665325) (lf 103916399665325)) (node (lf 1859747) (lf 990900779068473356) (lf 1859747) (lf 1859747)) (node (lf 3424565) (lf 6789194543922755797030) (lf 3424565) (lf 3424565)))) (node (node (node (lf 188423) (lf 3391859) (lf 1044956072580546622) (lf 188423)) (node (lf 12416524455) (lf 117659287601196) (lf 12416524455) (lf 12416524455)) (node (lf 14027399365) (lf 124809334865934) (lf 14027399365) (lf 14027399365)) (node (lf 1135037413527748780) (lf 675621314274443284) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 113810124972175) (lf 12080685108) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318524477583) (lf 837768492375031860) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071970524325265550) (lf 1022418282294476848) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 974935) (lf 7305631311597431685142) (lf 974935) (lf 974935))) (node (node (lf 963853893275631750) (lf 981902375571374166) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002857884217955877012) (lf 7600977394952135344186) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973385241) (lf 7231790286609372577804) (lf 5973385241) (lf 5973385241)) (node (lf 3260685) (lf 792721501656055840) (lf 3260685) (lf 3260685))) (node (node (lf 12819095695) (lf 1026938369496236060) (lf 12819095695) (lf 12819095695)) (node (lf 69823216672815) (lf 927853680941187148) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003074085041039229092) (lf 5903633721598635327502) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277117) (lf 891803991993270310) (lf 3277117) (lf 3277117)))) (node (node (node (lf 598041) (lf 3441021) (lf 972886377472131142) (lf 598041)) (node (lf 11611234467) (lf 9297969756748374245422) (lf 11611234467) (lf 11611234467)) (node (lf 14698537163) (lf 124809334915092) (lf 14698537163) (lf 14698537163)) (node (lf 62129856716849) (lf 7010510426915794632724) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288604689) (lf 138547391594550) (lf 3288604689) (lf 3288604689)) (node (lf 62125695688749) (lf 1026919677798547508) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107603027) (lf 1022424880169648188) (lf 6107603027) (lf 6107603027)) (node (lf 1693417238545760312) (lf 7231916392896497319958) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 12416393367) (lf 11543085084) (lf 12416393367) (lf 12416393367)) (node (lf 11511025036863824265240) (lf 113263388508236) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 139103053766861) (lf 720652912501719052) (lf 139103053766861) (lf 139103053766861)) (node (lf 3277079) (lf 8560136014899087638560) (lf 3277079) (lf 3277079))) (node (node (lf 12013838499) (lf 9297942726354516951070) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 9298122896727891165262) (lf 14161600707) (lf 14161600707)) (node (lf 7584161833) (lf 7231844330904412749838) (lf 7584161833) (lf 7584161833)) (node (lf 3178833) (lf 7674728336952530599984) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286739) (lf 3539291) (lf 855785090578890808) (lf 286739)) (node (lf 8412526037914533249156) (lf 125354929586206) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687948871) (lf 1026940569324912730) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941731) (lf 7674674275065304383502) (lf 1941731) (lf 1941731))) (node (node (lf 9597722763) (lf 138547391594524) (lf 9597722763) (lf 9597722763)) (node (lf 95119232770189) (lf 8043699246124900122670) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 1022421579755667488) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007251) (lf 990895282047123476) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 14362402902) (lf 12013707411) (lf 12013707411)) (node (lf 3691405347) (lf 17046683702) (lf 3691405347) (lf 3691405347)) (node (lf 12544308434414017740820) (lf 1044959921408114758) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9335178535360133824700) (lf 990900779739562006) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 119859250872458) (lf 138546787041308) (lf 119859250872458) (lf 119859250872458)) (node (lf 1548349) (lf 835668) (lf 1548349) (lf 1548349)) (node (lf 1810593) (lf 7969840193544191967244) (lf 1810593) (lf 1810593)) (node (lf 3309863) (lf 120957017243680) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3359083) (lf 990899682778054716) (lf 1597603)) (node (lf 2751782949) (lf 9371927861033094037534) (lf 2751782949) (lf 2751782949)) (node (lf 5973286983) (lf 1022431474018287628) (lf 5973286983) (lf 5973286983)) (node (lf 8389501029) (lf 990910674807488526) (lf 8389501029) (lf 8389501029))) (node (node (lf 112711552868493) (lf 94564845453319) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 8412697177994545545262) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465358) (lf 1022431475628900388) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566549) (lf 936830092662407188) (lf 8389566549) (lf 8389566549))) (node (node (lf 98966248267908) (lf 963883579015348302) (lf 98966248267908) (lf 98966248267908)) (node (lf 93091568007182266614972436) (lf 125351842578486) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 135804250415255) (lf 6493893502061884063756) (lf 135804250415255) (lf 135804250415255)) (node (lf 3416479) (lf 8560027928508030550048) (lf 3416479) (lf 3416479))) (node (node (lf 34636696838159) (lf 981896874993221660) (lf 34636696838159) (lf 34636696838159)) (node (lf 103916332548268) (lf 15301738596) (lf 103916332548268) (lf 103916332548268)) (node (lf 107598678076773038304280612) (lf 972854491634925580) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359031) (lf 8560081975002093977638) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1237127) (lf 3539315) (lf 7969930296323065118788) (lf 1237127)) (node (lf 15637749925) (lf 11543642156) (lf 15637749925) (lf 15637749925)) (node (lf 15638077641) (lf 1022405086275698708) (lf 15638077641) (lf 15638077641)) (node (lf 7584211023) (lf 6789122476433113088020) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600770206283894702214) (lf 98964972896308) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131403519221903) (lf 12080283700) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434513) (lf 124809335144496) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523800631) (lf 720658410059857942) (lf 8523800631) (lf 8523800631))) (node (node (lf 1677910037) (lf 1135024762902249558) (lf 1677910037) (lf 1677910037)) (node (lf 34638441930791) (lf 7896134307331279798330) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311374549144) (lf 8559955859918876213260) (lf 119311374549144) (lf 119311374549144)) (node (lf 3244303) (lf 7305739403486046912544) (lf 3244303) (lf 3244303))) (node (node (lf 10625473221738958618640) (lf 7517028380) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 140200551866543) (lf 963882477289128012) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273252903) (lf 6936651389728249266190) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342661) (lf 7010591507102250238000) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1253511) (lf 3359103) (lf 972891875030270032) (lf 1253511)) (node (lf 12550791339) (lf 927837185984872494) (lf 12550791339) (lf 12550791339)) (node (lf 8043708269824413548682) (lf 1022408384944848918) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577312605488510992432) (lf 7674638249566820237332) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805715087) (lf 927843786880041018) (lf 10805715087) (lf 10805715087)) (node (lf 11215841098488869093392) (lf 1026919677932896308) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107586627) (lf 1022435875286089788) (lf 6107586627) (lf 6107586627)) (node (lf 1007675) (lf 6936804516513626652694) (lf 1007675) (lf 1007675))) (node (node (lf 14563877013) (lf 95663149137948) (lf 14563877013) (lf 14563877013)) (node (lf 101716906541208) (lf 125358016593996) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825364451415) (lf 6936768482219049484300) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490077) (lf 7969849211738563002400) (lf 3490077) (lf 3490077))) (node (node (lf 1351717) (lf 10603642910) (lf 1351717) (lf 1351717)) (node (lf 55531042021443) (lf 113257214689358) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108407095464) (lf 990879888481452046) (lf 128108407095464) (lf 128108407095464)) (node (lf 3375445) (lf 8560181059691454447664) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 7969885253729721565240) (lf 1204357)) (node (lf 56628003282983) (lf 139648580960286) (lf 56628003282983) (lf 56628003282983)) (node (lf 98531217821735768226848774) (lf 1022395190134030348) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056431) (lf 990895281644470286) (lf 2056431) (lf 2056431))) (node (node (lf 1171595) (lf 927828393717252126) (lf 1171595) (lf 1171595)) (node (lf 130304007577765) (lf 8043708253324154880046) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117504253868195217548) (lf 1022425977802244128) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023603) (lf 7674701299961603538964) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 1089638) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 113255335444534) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587159) (lf 124809335406672) (lf 48934106587159) (lf 48934106587159)) (node (lf 14093884496544902529086) (lf 990910675344359446) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 33537319477261) (lf 13690830876) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064438813) (lf 119861129461846) (lf 33539064438813) (lf 33539064438813)) (node (lf 1712289) (lf 7231979437793722482700) (lf 1712289) (lf 1712289)) (node (lf 3359023) (lf 6789194542823244169252) (lf 3359023) (lf 3359023)))) (node (node (node (lf 172037) (lf 3539307) (lf 120958896291900) (lf 172037)) (node (lf 3288670245) (lf 9371729710346070769708) (lf 3288670245) (lf 3288670245)) (node (lf 7047028805) (lf 1044959917515800588) (lf 7047028805) (lf 7047028805)) (node (lf 8389500973) (lf 1044913185855619086) (lf 8389500973) (lf 8389500973))) (node (node (lf 918828891648401540) (lf 810743599498428462) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34637904994343) (lf 1026916380069101614) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858267791) (lf 1022413883576811558) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852433461) (lf 120956211937300) (lf 7852433461) (lf 7852433461))) (node (node (lf 84023517438318590189256710) (lf 1144027564110495822) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916265447573) (lf 12482936890) (lf 103916265447573) (lf 103916265447573)) (node (lf 972895731106496662) (lf 7969633027961332547596) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3178761) (lf 990883188224344096) (lf 3178761) (lf 3178761))) (node (node (lf 10805829783) (lf 113255335444508) (lf 10805829783) (lf 10805829783)) (node (lf 1564735) (lf 16912449638) (lf 1564735) (lf 1564735)) (node (lf 130307766132901) (lf 6124985643284297842702) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309881) (lf 990893084231794726) (lf 3309881) (lf 3309881)))) (node (node (node (lf 139271) (lf 3424633) (lf 8560262135479863541828) (lf 139271)) (node (lf 1400875) (lf 9298077842039919706156) (lf 1400875) (lf 1400875)) (node (lf 6107537483) (lf 828743701940862996) (lf 6107537483) (lf 6107537483)) (node (lf 7449927727) (lf 7674566191972782178324) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 442375) (lf 1187857) (lf 1187857)) (node (lf 131403384938639) (lf 12080431156) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858316945) (lf 882806688678707256) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114783959) (lf 6789149499130388987926) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214797333) (lf 125351842578439) (lf 2214797333) (lf 2214797333)) (node (lf 93696104730989123407855654) (lf 963872580610719802) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1558312547588464714) (lf 990874390789013516) (lf 1558312547588464714) (lf 1558312547588464714)) (node (lf 3195157) (lf 828750298675085344) (lf 3195157) (lf 3195157))) (node (node (lf 10805829785) (lf 6641611579735509680158) (lf 10805829785) (lf 10805829785)) (node (lf 139650796044462) (lf 112157703061580) (lf 139650796044462) (lf 139650796044462)) (node (lf 1908841) (lf 990874390923231246) (lf 1908841) (lf 1908841)) (node (lf 3260743) (lf 8560118009296671146032) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1253509) (lf 3473791) (lf 120960775340120) (lf 1253509)) (node (lf 1417261) (lf 112161863598126) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531386436) (lf 1022431474689376278) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 958547) (lf 6936804515414115024916) (lf 958547) (lf 958547))) (node (node (lf 11879456909) (lf 1135009369605242938) (lf 11879456909) (lf 11879456909)) (node (lf 97318524526761) (lf 12482723894) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134419) (lf 1022431477373730878) (lf 14430134419) (lf 14430134419)) (node (lf 2056379) (lf 990893083158052886) (lf 2056379) (lf 2056379))) (node (node (lf 7969822190145161576596) (lf 918833285130780700) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638710399027) (lf 139651667968076) (lf 34638710399027) (lf 34638710399027)) (node (lf 69825364451359) (lf 7969786150348663422988) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244321) (lf 7305793446681575456800) (lf 3244321) (lf 3244321))) (node (node (lf 88255274414891845003001860) (lf 1026907583170396190) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 117655261069396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 893027) (lf 6936723447322287325198) (lf 893027) (lf 893027)) (node (lf 3359063) (lf 120958090985520) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 548869) (lf 3293529) (lf 7674692312553558081592) (lf 548869)) (node (lf 125906229436579) (lf 837756397747126302) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412634141899923931268) (lf 139646433362004) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909387) (lf 7010555459613533536270) (lf 909387) (lf 909387))) (node (node (lf 1646737) (lf 98959536390151) (lf 1646737) (lf 1646737)) (node (lf 33538124849165) (lf 125356003328046) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724082829) (lf 1044959918186889238) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 990893083023835156) (lf 811091) (lf 811091))) (node (node (lf 7674638256168252850316) (lf 688133) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 97318457409680) (lf 688182) (lf 97318457409680) (lf 97318457409680)) (node (lf 48933972369429) (lf 124809335308356) (lf 48933972369429) (lf 48933972369429)) (node (lf 1711436586065690684) (lf 7674701301061115166742) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14698373279) (lf 1135006070465789980) (lf 14698373279) (lf 14698373279)) (node (lf 11585104751532957909034) (lf 13825261646) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12913148743045081579550) (lf 7674674273965792755724) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227941) (lf 990900780410650656) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335431) (lf 3457381) (lf 990910677626060856) (lf 1335431)) (node (lf 88859811120685952419553286) (lf 963857187447930910) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 927851487757353094) (lf 1022408384273760268) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1663147) (lf 855762000834707470) (lf 1663147) (lf 1663147))) (node (node (lf 1155085) (lf 1144001175831429150) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 963865983540953134) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695823) (lf 124809335013408) (lf 1695823) (lf 1695823)) (node (lf 9224480056518695862450) (lf 7674728321559367811092) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83417800140907063963435012) (lf 1106032) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339638579237) (lf 1144027563506122806) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151174) (lf 124809066037336) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783935) (lf 6493992592248802672672) (lf 17114783935) (lf 17114783935))) (node (node (lf 1302559) (lf 15301640220) (lf 1302559) (lf 1302559)) (node (lf 68723570810909) (lf 139652339056726) (lf 68723570810909) (lf 68723570810909)) (node (lf 811043) (lf 7674728317161321299980) (lf 811043) (lf 811043)) (node (lf 3309873) (lf 990896382632509476) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1351813) (lf 3457393) (lf 936853182406590526) (lf 1351813)) (node (lf 7046897705) (lf 112161729380396) (lf 7046897705) (lf 7046897705)) (node (lf 14027399367) (lf 1022424877082640398) (lf 14027399367) (lf 14027399367)) (node (lf 16980484301) (lf 7674521155976508391444) (lf 16980484301) (lf 16980484301))) (node (node (lf 81605370651179753903570950) (lf 927837189810274350) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 91277957943850287122169894) (lf 981883680853508148) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781587041621250719886) (lf 1022431475763118118) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023543) (lf 6936696430122569564182) (lf 2023543) (lf 2023543))) (node (node (lf 118208171532435) (lf 8926396500) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424759972) (lf 12483166266) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 6789068428839538032652) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 7305703374689027883040) (lf 3326217) (lf 3326217))) (node (node (lf 105014166282383) (lf 125351037141020) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216705583) (lf 7896134317226884448332) (lf 69823216705583) (lf 69823216705583)) (node (lf 130307497435301) (lf 7674512145478718750734) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506491) (lf 7674701309857208188966) (lf 3506491) (lf 3506491)))) (node (node (node (lf 335889) (lf 3375485) (lf 936857580453101638) (lf 335889)) (node (lf 3959775267) (lf 1026915280557473836) (lf 3959775267) (lf 3959775267)) (node (lf 14698520779) (lf 1022425976996937748) (lf 14698520779) (lf 14698520779)) (node (lf 17114718383) (lf 7231862348601457147924) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214731789) (lf 125353251864630) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715618958) (lf 7896134304032744914996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 941365585509941392) (lf 1022435875017654328) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1693418338862825560) (lf 747680007824130070) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 5973155865) (lf 86867055984668) (lf 5973155865) (lf 5973155865)) (node (lf 3825655849) (lf 1026922976467779642) (lf 3825655849) (lf 3825655849)) (node (lf 1126020867820241098) (lf 7010483400919983849484) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3162391) (lf 7969840204539308245024) (lf 3162391) (lf 3162391))) (node (node (lf 2885984291) (lf 7895990176750040891422) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 8412679181188222074958) (lf 13624713411) (lf 13624713411)) (node (lf 7584161893) (lf 6789122473134578204686) (lf 7584161893) (lf 7584161893)) (node (lf 3490125) (lf 990896383437815856) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 155659) (lf 3440987) (lf 8560136028093227171896) (lf 155659)) (node (lf 125906229502117) (lf 10603888670) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 1026938370301657174) (lf 1630279) (lf 1630279)) (node (lf 614443) (lf 8560081961807954444302) (lf 614443) (lf 614443))) (node (node (lf 7379454317793767374980) (lf 1105948) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915728511147) (lf 139649654702126) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306155323589) (lf 1022418281220735008) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023669) (lf 7231970434992514236436) (lf 2023669) (lf 2023669))) (node (node (lf 5570207763) (lf 14362001413) (lf 5570207763) (lf 5570207763)) (node (lf 3691421747) (lf 835638) (lf 3691421747) (lf 3691421747)) (node (lf 12544308436063486623812) (lf 1022435875957178438) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16980484317) (lf 8560145016600784257046) (lf 16980484317) (lf 16980484317))) (node (node (lf 119857371824266) (lf 125351036895260) (lf 119857371824266) (lf 119857371824266)) (node (lf 12819325107) (lf 14362001492) (lf 12819325107) (lf 12819325107)) (node (lf 1810649) (lf 7010609501709550452748) (lf 1810649) (lf 1810649)) (node (lf 3211559) (lf 8560226086891635212320) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3424615) (lf 1044936275599802424) (lf 1597579)) (node (lf 95668787273862) (lf 9371909846634584522782) (lf 95668787273862) (lf 95668787273862)) (node (lf 1646665) (lf 1022420478901846028) (lf 1646665) (lf 1646665)) (node (lf 8389533805) (lf 990900779202691086) (lf 8389533805) (lf 8389533805))) (node (node (lf 81000834017446539126980612) (lf 11543830572) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 8043744282121173909550) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232238784527) (lf 1022418281489170468) (lf 52232238784527) (lf 52232238784527)) (node (lf 958549) (lf 990900779605344276) (lf 958549) (lf 958549))) (node (node (lf 810731505810817156) (lf 17046741118) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538661720085) (lf 1135026961187029046) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748119) (lf 127558583386206) (lf 119311441748119) (lf 119311441748119)) (node (lf 2081020) (lf 7305649331493499338784) (lf 2081020) (lf 2081020))) (node (node (lf 34636831121423) (lf 17046683676) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100906021045) (lf 138553095848026) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876069) (lf 990906276626694156) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 6936768496512700645414) (lf 3473717) (lf 3473717)))) (node (node (node (lf 319495) (lf 3424627) (lf 1044939574134685758) (lf 319495)) (node (lf 15637749927) (lf 119858310889516) (lf 15637749927) (lf 15637749927)) (node (lf 14564270277) (lf 124804099981326) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 8559964871516177481748) (lf 1957999) (lf 1957999))) (node (node (lf 113811198713999) (lf 98964972666932) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403519221927) (lf 837768494254080052) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712209) (lf 1022424879364341808) (lf 1712209) (lf 1712209)) (node (lf 974903) (lf 7674566193072293806102) (lf 974903) (lf 974903))) (node (node (lf 963857191877664902) (lf 1026938371845161046) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 9002857885867424645268) (lf 8043699252721969889338) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12691760790363645214744) (lf 7674512144379207122956) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3293453) (lf 8560081971703559094304) (lf 3293453) (lf 3293453))) (node (node (lf 105014031999119) (lf 1026940568519524380) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216672799) (lf 9298086866831360507980) (lf 69823216672799) (lf 69823216672799)) (node (lf 8707908163813707907236) (lf 6124994650483552600078) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3350935) (lf 990906278371524646) (lf 3350935) (lf 3350935)))) (node (node (node (lf 598057) (lf 3473789) (lf 120959567380550) (lf 598057)) (node (lf 12550774955) (lf 9371756733043346669614) (lf 12550774955) (lf 12550774955)) (node (lf 13893197963) (lf 124804502634516) (lf 13893197963) (lf 13893197963)) (node (lf 62129722695729) (lf 990883187419037716) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5436088337) (lf 139646903238710) (lf 5436088337) (lf 5436088337)) (node (lf 62125695688721) (lf 98963563380788) (lf 62125695688721) (lf 62125695688721)) (node (lf 5704933443) (lf 1022425979681292348) (lf 5704933443) (lf 5704933443)) (node (lf 1024123) (lf 7674638250666331865110) (lf 1024123) (lf 1024123))) (node (node (lf 14563877015) (lf 918828887084204060) (lf 14563877015) (lf 14563877015)) (node (lf 101716906541208) (lf 13690896460) (lf 101716906541208) (lf 101716906541208)) (node (lf 16980353229) (lf 8560009903114404757516) (lf 16980353229) (lf 16980353229)) (node (lf 3293463) (lf 7231979448788838760480) (lf 3293463) (lf 3293463))) (node (node (lf 11476983971) (lf 810734797969588254) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 9371909873022863589454) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638233288) (lf 7305631307199385174030) (lf 15638233288) (lf 15638233288)) (node (lf 3244369) (lf 990899681972748336) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548899) (lf 3162463) (lf 8560145035292481929272) (lf 548899)) (node (lf 8412526040113556504708) (lf 10604036126) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 119854284456026) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941707) (lf 990893082621181966) (lf 1941707) (lf 1941707))) (node (node (lf 1155211) (lf 10603446277) (lf 1155211) (lf 1155211)) (node (lf 103915460059277) (lf 9371864819434403758126) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793800333) (lf 855771898385514528) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007219) (lf 846758100114833428) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 14630821978) (lf 14161191059) (lf 14161191059)) (node (lf 3691405331) (lf 927853678659469366) (lf 3691405331) (lf 3691405331)) (node (lf 12544308436063486509076) (lf 972891875365814352) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2089087) (lf 891795195900248086) (lf 2089087) (lf 2089087))) (node (node (lf 981886983952547978) (lf 12482723868) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 33539064504365) (lf 917588) (lf 33539064504365) (lf 33539064504365)) (node (lf 1777873) (lf 990895281510252556) (lf 1777873) (lf 1777873)) (node (lf 3375405) (lf 1044956070567280672) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 990906279847919676) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 1026907583976079390) (lf 3288670247) (lf 3288670247)) (node (lf 7047028807) (lf 1022435872064864268) (lf 7047028807) (lf 7047028807)) (node (lf 7315693645) (lf 972855591146553358) (lf 7315693645) (lf 7315693645))) (node (node (lf 774698310208405636) (lf 94566926385196) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488437388) (lf 981880383795314734) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644899552838074382) (lf 1022435873675477028) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389566517) (lf 990910675210141716) (lf 8389566517) (lf 8389566517))) (node (node (lf 1237015) (lf 981897977524863054) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 138546787516470) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211661586583) (lf 7231763265011608305676) (lf 118211661586583) (lf 118211661586583)) (node (lf 3449251) (lf 6789149504627947126816) (lf 3449251) (lf 3449251))) (node (node (lf 52228882882575) (lf 1026932871938015260) (lf 52228882882575) (lf 52228882882575)) (node (lf 138551150198964) (lf 138553766936676) (lf 138551150198964) (lf 138551150198964)) (node (lf 107598678076771388835266596) (lf 120955675066380) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424567) (lf 6936804525309719674918) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1368199) (lf 3252619) (lf 990906280384790596) (lf 1368199)) (node (lf 12416589993) (lf 138550008840236) (lf 12416589993) (lf 12416589993)) (node (lf 15638143177) (lf 1022407285298987028) (lf 15638143177) (lf 15638143177)) (node (lf 7584210991) (lf 6936696429023057936404) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600842263877932630150) (lf 1135006071070359604) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 96218744414351) (lf 117659824472116) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396576851988690042896) (lf 1044959919931719728) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986798679) (lf 8560009908611962896406) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214797335) (lf 1144031962157006934) (lf 2214797335) (lf 2214797335)) (node (lf 34638441930775) (lf 8043708259921224646714) (lf 34638441930775) (lf 34638441930775)) (node (lf 1794139) (lf 6493929530858903093260) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 7674674284960909033504) (lf 3260687) (lf 3260687))) (node (node (lf 10625473221738958618640) (lf 138546787516444) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 140200551866527) (lf 1026932872072429644) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563847118798918) (lf 7231799294908138962958) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162439) (lf 7231952435987167510576) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1384583) (lf 3383707) (lf 8560262142076933308496) (lf 1384583)) (node (lf 11745452171) (lf 102266258800686) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 1022420479572934678) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510795824) (lf 990888684977258516) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879456911) (lf 102263507550266) (lf 11879456911) (lf 11879456911)) (node (lf 91882494582086001678942224) (lf 1026919678603984948) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107586579) (lf 120958896332860) (lf 6107586579) (lf 6107586579)) (node (lf 2072827) (lf 7305739397988488773654) (lf 2072827) (lf 2072827))) (node (node (lf 12416458905) (lf 95665028186140) (lf 12416458905) (lf 12416458905)) (node (lf 12416516248) (lf 13691043916) (lf 12416516248) (lf 12416516248)) (node (lf 52232909938719) (lf 7010555458514021908492) (lf 52232909938719) (lf 52232909938719)) (node (lf 3522845) (lf 990896382364074016) (lf 3522845) (lf 3522845))) (node (node (lf 55528894341157) (lf 918821190502891550) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042054213) (lf 1135020364117442638) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638003880) (lf 720654012013346830) (lf 15638003880) (lf 15638003880)) (node (lf 3391829) (lf 990906279042613296) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 990900782021263416) (lf 1335429)) (node (lf 56628540153895) (lf 918821192918990878) (lf 56628540153895) (lf 56628540153895)) (node (lf 113812943986883) (lf 1022398488668962828) (lf 113812943986883) (lf 113812943986883)) (node (lf 1958091) (lf 846754801579950094) (lf 1958091) (lf 1958091))) (node (node (lf 11476787339) (lf 86870478979102) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511117) (lf 927837187595681838) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707800064226900869260) (lf 1022431475360464928) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056419) (lf 990896381558767636) (lf 2056419) (lf 2056419))) (node (node (lf 1466515) (lf 835591) (lf 1466515) (lf 1466515)) (node (lf 12550824099) (lf 963883575726948406) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 124808529166416) (lf 52232775721031) (lf 52232775721031)) (node (lf 14093884496544902398014) (lf 972859989193064470) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 33537050976269) (lf 13825064988) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860077) (lf 125358687682646) (lf 68723570860077) (lf 68723570860077)) (node (lf 120960776274080) (lf 7674701295563557027852) (lf 120960776274080) (lf 120960776274080)) (node (lf 3408175) (lf 8560081973902582349860) (lf 3408175) (lf 3408175)))) (node (node (node (lf 303109) (lf 3285391) (lf 1044956072446328892) (lf 303109)) (node (lf 3825541157) (lf 98967589650476) (lf 3825541157) (lf 3825541157)) (node (lf 5973352521) (lf 1022398488803180558) (lf 5973352521) (lf 5973352521)) (node (lf 7315497005) (lf 5903633724897170210836) (lf 7315497005) (lf 7315497005))) (node (node (lf 1171471) (lf 11677319173) (lf 1171471) (lf 1171471)) (node (lf 26941189316623) (lf 9371972905825460846638) (lf 26941189316623) (lf 26941189316623)) (node (lf 113813078204559) (lf 1022418281623388198) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549861) (lf 1044956069761974292) (lf 16980549861) (lf 16980549861))) (node (node (lf 84023517546404981246148614) (lf 117656804573268) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 117660227125306) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108004270019068054) (lf 990869992742436876) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3211529) (lf 8560036935707285307424) (lf 3211529) (lf 3211529))) (node (node (lf 10805829775) (lf 963883575726948380) (lf 10805829775) (lf 10805829775)) (node (lf 34638576148527) (lf 17046683750) (lf 34638576148527) (lf 34638576148527)) (node (lf 134705812644037) (lf 6789068429939049660430) (lf 134705812644037) (lf 134705812644037)) (node (lf 3359035) (lf 8560118003799113007142) (lf 3359035) (lf 3359035)))) (node (node (node (lf 204807) (lf 3449251) (lf 120959433162820) (lf 204807)) (node (lf 3154485291) (lf 9298086849239174463532) (lf 3154485291) (lf 3154485291)) (node (lf 6107553867) (lf 1022418280415428628) (lf 6107553867) (lf 6107553867)) (node (lf 8523735119) (lf 7969714097152671875092) (lf 8523735119) (lf 8523735119))) (node (node (lf 1140973581) (lf 112159112134710) (lf 1140973581) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 12080513076) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448521) (lf 1022424879901212728) (lf 14027448521) (lf 14027448521)) (node (lf 17047675094) (lf 6936723451720333836310) (lf 17047675094) (lf 17047675094))) (node (node (lf 3825410069) (lf 7517028359) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730989123407855638) (lf 981886979388637242) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1558312547387064394) (lf 675616916227932172) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3227925) (lf 8560118000500578123808) (lf 3227925) (lf 3227925))) (node (node (lf 10805829777) (lf 783713200205316126) (lf 10805829777) (lf 10805829777)) (node (lf 139650796044446) (lf 1135019264605732940) (lf 139650796044446) (lf 139650796044446)) (node (lf 62129454243941) (lf 675618015739559950) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342663) (lf 7010609521500759752752) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1384581) (lf 3506559) (lf 1044956074325377112) (lf 1384581)) (node (lf 26941055131685) (lf 113261375242286) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827885064449117683724) (lf 1022435872735952918) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 958515) (lf 7010591491709087449108) (lf 958515) (lf 958515))) (node (node (lf 14026940557) (lf 13691297868) (lf 14026940557) (lf 14026940557)) (node (lf 97318524526737) (lf 1026922976333217846) (lf 97318524526737) (lf 97318524526737)) (node (lf 14698569923) (lf 124809335259198) (lf 14698569923) (lf 14698569923)) (node (lf 2072701) (lf 828744801116946454) (lf 2072701) (lf 2072701))) (node (node (lf 12550660243) (lf 98961684070428) (lf 12550660243) (lf 12550660243)) (node (lf 94905178124558541550665770) (lf 13825114190) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364418639) (lf 990888684440387596) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277089) (lf 7674728328156437577760) (lf 3277089) (lf 3277089))) (node (node (lf 88255274414894044227608580) (lf 86868264140830) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 125907571876035) (lf 1135024762163740756) (lf 125907571876035) (lf 125907571876035)) (node (lf 893003) (lf 7305658328797149446158) (lf 893003) (lf 893003)) (node (lf 3408215) (lf 1044956071641022512) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 90119) (lf 3342681) (lf 7969840217733447778360) (lf 90119)) (node (lf 99517413531813) (lf 8412553054010376405022) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026930679425286276) (lf 8412697199984778100822) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909355) (lf 7674638246268285353998) (lf 909355) (lf 909355))) (node (node (lf 1384601) (lf 98965106622492) (lf 1384601) (lf 1384601)) (node (lf 90673421238059478307651620) (lf 11677777966) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 112713566560397) (lf 1022407286104293408) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 828743701605318676) (lf 811059) (lf 811059))) (node (node (lf 1204243) (lf 1089620) (lf 1204243) (lf 1204243)) (node (lf 97318457376912) (lf 14362001462) (lf 97318457376912) (lf 97318457376912)) (node (lf 46734814781461) (lf 124807723860036) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020088513050675347516) (lf 7969849206241004863510) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14698373267) (lf 442396) (lf 14698373267) (lf 14698373267)) (node (lf 12819341499) (lf 13825343566) (lf 12819341499) (lf 12819341499)) (node (lf 12913288357382577635358) (lf 990893082486964236) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 3260709) (lf 8560181050895361425440) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597575) (lf 3506533) (lf 972878680890736696) (lf 1597575)) (node (lf 96218610196643) (lf 86868264386590) (lf 96218610196643) (lf 96218610196643)) (node (lf 963880284776317062) (lf 1022413881831981068) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9224444023323630321834) (lf 990899679691046926) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 42334217805837) (lf 94566925910060) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 981880382318870574) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523139655) (lf 124805307940896) (lf 44535523139655) (lf 44535523139655)) (node (lf 2007157) (lf 7969876226739257507860) (lf 2007157) (lf 2007157))) (node (node (lf 83418980732527781374738436) (lf 16912449541) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33538930286629) (lf 119852807913526) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215151126) (lf 1044959922616074328) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114718399) (lf 6789140497428692369440) (lf 17114718399) (lf 17114718399))) (node (node (lf 18144022421519) (lf 835612) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570745373) (lf 125358956118106) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876195) (lf 990899679556829196) (lf 1876195) (lf 1876195)) (node (lf 3375413) (lf 8560145024297365651492) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1613957) (lf 3482023) (lf 990910678028714046) (lf 1613957)) (node (lf 11342766245) (lf 113261241024556) (lf 11342766245) (lf 11342766245)) (node (lf 14564270279) (lf 1022431474152505358) (lf 14564270279) (lf 14564270279)) (node (lf 16980484269) (lf 7969669061156398088212) (lf 16980484269) (lf 16980484269))) (node (node (lf 81605370723237347941498886) (lf 963865986829303854) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169870) (lf 102266661453876) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071971074416656526) (lf 124809335062566) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1040503) (lf 7010483406417541988374) (lf 1040503) (lf 1040503))) (node (node (lf 711652314142883974) (lf 7516880903) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9002857885867424759956) (lf 138550948364346) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401685) (lf 6936642381429482881036) (lf 5973401685) (lf 5973401685)) (node (lf 3195149) (lf 7674638256163890004000) (lf 3195149) (lf 3195149))) (node (node (lf 10671546511) (lf 6845792284) (lf 10671546511) (lf 10671546511)) (node (lf 69823216705567) (lf 8412643151291691417676) (lf 69823216705567) (lf 69823216705567)) (node (lf 134705543946405) (lf 990873291411587086) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522875) (lf 990896382766727206) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598033) (lf 3391869) (lf 8560226107782356140102) (lf 598033)) (node (lf 3959775243) (lf 94565517017132) (lf 3959775243) (lf 3959775243)) (node (lf 13758980235) (lf 1022431474555158548) (lf 13758980235) (lf 13758980235)) (node (lf 16040714415) (lf 7674584206371291693076) (lf 16040714415) (lf 16040714415))) (node (node (lf 3288473613) (lf 8926314550) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 927840486801653812) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 124809335210040) (lf 1728595) (lf 1728595)) (node (lf 1693418338862825528) (lf 6936768487716607623190) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10268893333) (lf 963857187447488540) (lf 10268893333) (lf 10268893333)) (node (lf 3825655833) (lf 1026922977138868282) (lf 3825655833) (lf 3825655833)) (node (lf 14832853197) (lf 7674566187574735667212) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 990895282852429856) (lf 3211543) (lf 3211543))) (node (node (lf 11208532131) (lf 8043564129339985739806) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 963883576800755790) (lf 14161584323) (lf 14161584323)) (node (lf 7047258185) (lf 6936696425724523053070) (lf 7047258185) (lf 7047258185)) (node (lf 3440975) (lf 855780692532379696) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 286731) (lf 3473755) (lf 7674701319752812838968) (lf 286731)) (node (lf 6641602578041397330052) (lf 117658348077086) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 47834058006599) (lf 117655261200470) (lf 47834058006599) (lf 47834058006599)) (node (lf 109412288176133264657432618) (lf 6936804512115580141582) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1138699) (lf 6845333509) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 918829987132964910) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 1022420480244023328) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056437) (lf 7674692292762348781588) (lf 2056437) (lf 2056437))) (node (node (lf 10134659219) (lf 14362386518) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 917558) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486623764) (lf 124809335324742) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980484285) (lf 882787996645490710) (lf 16980484285) (lf 16980484285))) (node (node (lf 119859250970770) (lf 6845546524) (lf 119859250970770) (lf 119859250970770)) (node (lf 12819325099) (lf 14630469716) (lf 12819325099) (lf 12819325099)) (node (lf 1810641) (lf 7231970430594467725324) (lf 1810641) (lf 1810641)) (node (lf 3227943) (lf 972865486751203360) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3457383) (lf 990896384243122236) (lf 1335443)) (node (lf 95668720124038) (lf 8412697169198452523038) (lf 95668720124038) (lf 95668720124038)) (node (lf 4899528773) (lf 1022424876948422668) (lf 4899528773) (lf 4899528773)) (node (lf 7584194637) (lf 891790797853736974) (lf 7584194637) (lf 7584194637))) (node (node (lf 81000834017453136398098436) (lf 918828887084204039) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8707655931444491223180) (lf 963865985285799982) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232104501263) (lf 1022420480512458788) (lf 52232104501263) (lf 52232104501263)) (node (lf 958517) (lf 8560181044298291658772) (lf 958517) (lf 958517))) (node (node (lf 83572884127876) (lf 17046757502) (lf 83572884127876) (lf 83572884127876)) (node (lf 93091568025198314593337380) (lf 1144034160575987766) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415303) (lf 5460875833932270125068) (lf 135804250415303) (lf 135804250415303)) (node (lf 3162371) (lf 7674584212968361459744) (lf 3162371) (lf 3162371))) (node (node (lf 52229017165839) (lf 112155823800348) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100906021037) (lf 139652607492186) (lf 139100906021037) (lf 139100906021037)) (node (lf 57731139018789) (lf 936825694615896076) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506485) (lf 990888686185218086) (lf 3506485) (lf 3506485)))) (node (node (node (lf 581639) (lf 3473779) (lf 7674737355146901635140) (lf 581639)) (node (lf 11879653541) (lf 125355869110316) (lf 11879653541) (lf 11879653541)) (node (lf 15638012101) (lf 1044959917650018318) (lf 15638012101) (lf 15638012101)) (node (lf 7584211047) (lf 6051252713483388846100) (lf 7584211047) (lf 7584211047))) (node (node (lf 113811198828687) (lf 1026919677798285319) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015240155279) (lf 112162266251316) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843434573) (lf 1022431476434206768) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523800679) (lf 7969714098252183502870) (lf 8523800679) (lf 8523800679))) (node (node (lf 963857191810515078) (lf 117656804704342) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638441930803) (lf 8412634134196832010298) (lf 34638441930803) (lf 34638441930803)) (node (lf 14564384969) (lf 990873291277369356) (lf 14564384969) (lf 14564384969)) (node (lf 3162383) (lf 6936804522011184791584) (lf 3162383) (lf 3162383))) (node (node (lf 855771900802154638) (lf 125351171489820) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 69823216607263) (lf 112157702914124) (lf 69823216607263) (lf 69823216607263)) (node (lf 9003056068993060733092) (lf 6493929531958414721038) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3547567) (lf 936839988267057190) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605869320014184452) (lf 3506557) (lf 1044956073117417542) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 11677384750) (lf 11611234443) (lf 11611234443)) (node (lf 14698504387) (lf 1044959918052671508) (lf 14698504387) (lf 14698504387)) (node (lf 62129454063665) (lf 6936768486617095995412) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436219409) (lf 12482723845) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672361) (lf 9298122882434240004148) (lf 62125695672361) (lf 62125695672361)) (node (lf 5704933395) (lf 1022431477239513148) (lf 5704933395) (lf 5704933395)) (node (lf 1040507) (lf 990888685111476246) (lf 1040507) (lf 1040507))) (node (node (lf 10805780629) (lf 1026915279751708700) (lf 10805780629) (lf 10805780629)) (node (lf 12416614568) (lf 117661435084876) (lf 12416614568) (lf 12416614568)) (node (lf 138553297944780) (lf 7231862344203410636812) (lf 138553297944780) (lf 138553297944780)) (node (lf 3326231) (lf 7305766425083811184672) (lf 3326231) (lf 3326231))) (node (node (lf 12013854883) (lf 6862999530218191224862) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 8412697195586731589710) (lf 1613893) (lf 1613893)) (node (lf 15638233256) (lf 7674566188674247294990) (lf 15638233256) (lf 15638233256)) (node (lf 3260753) (lf 8560172052492199690288) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277151) (lf 990899682509619256) (lf 77978150488493595035746308)) (node (lf 8412526040113757855876) (lf 10604118046) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217785703672605851654) (lf 138546787516518) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941675) (lf 828740403070435342) (lf 1941675) (lf 1941675))) (node (node (lf 11476770955) (lf 10604306462) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511141) (lf 927837186387722286) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886822541) (lf 1130507970812559392) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023651) (lf 8560136008302017871892) (lf 2023651) (lf 2023651))) (node (node (lf 1237139) (lf 15301910628) (lf 1237139) (lf 1237139)) (node (lf 12550840499) (lf 1026932871938015286) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 1022435876628267088) (lf 1761367) (lf 1761367)) (node (lf 69826438225983) (lf 990906277297782806) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143888187405) (lf 918836583665713180) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064504349) (lf 16912449620) (lf 33539064504349) (lf 33539064504349)) (node (lf 14564335777) (lf 846753702068322316) (lf 14564335777) (lf 14564335777)) (node (lf 3440941) (lf 1044923081460269088) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1089541) (lf 3457387) (lf 936852082894962748) (lf 1089541)) (node (lf 3825541159) (lf 1134993975838375966) (lf 3825541159) (lf 3825541159)) (node (lf 5436416069) (lf 124809334849548) (lf 5436416069) (lf 5436416069)) (node (lf 7315693613) (lf 120955809284110) (lf 7315693613) (lf 7315693613))) (node (node (lf 918813498284261508) (lf 94565516541959) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1433647) (lf 9371927869829187059758) (lf 1433647) (lf 1433647)) (node (lf 114912858300615) (lf 124809335046180) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852564565) (lf 972858889681436692) (lf 7852564565) (lf 7852564565))) (node (node (lf 47832447049751) (lf 113258758193230) (lf 47832447049751) (lf 47832447049751)) (node (lf 103915996995749) (lf 112162668904506) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804116066455) (lf 7305550241306580729868) (lf 135804116066455) (lf 135804116066455)) (node (lf 3514795) (lf 7010510433512864399392) (lf 3514795) (lf 3514795))) (node (node (lf 52231030431767) (lf 112157702848540) (lf 52231030431767) (lf 52231030431767)) (node (lf 138551150198956) (lf 139653278580836) (lf 138551150198956) (lf 138551150198956)) (node (lf 134706081112293) (lf 1044956069225103372) (lf 134706081112293) (lf 134706081112293)) (node (lf 3522871) (lf 7010591501604692099110) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1630343) (lf 3375481) (lf 8560226106682844512324) (lf 1630343)) (node (lf 15637815465) (lf 139649520484396) (lf 15637815465) (lf 15637815465)) (node (lf 1663051) (lf 1022408384810631188) (lf 1663051) (lf 1663051)) (node (lf 8523735143) (lf 7010483405318030360596) (lf 8523735143) (lf 8523735143))) (node (node (lf 7600842271574581174406) (lf 102263507337270) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015105904783) (lf 119858847760436) (lf 105015105904783) (lf 105015105904783)) (node (lf 12396716465226540187664) (lf 846777891659677752) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7986798647) (lf 6125057705276382412822) (lf 7986798647) (lf 7986798647))) (node (node (lf 3825410071) (lf 119855827959898) (lf 3825410071) (lf 3825410071)) (node (lf 31339772698647) (lf 8412643141396086767674) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696389844703002698) (lf 7010438364923710062604) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3293455) (lf 7969822190140798730272) (lf 3293455) (lf 3293455))) (node (node (lf 1297054836638023696) (lf 139646433361948) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 140200551768223) (lf 1026932872743518284) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563847118798886) (lf 7305586271203111387150) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211591) (lf 990893084902883376) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1646727) (lf 3408255) (lf 120960238469200) (lf 1646727)) (node (lf 12550758563) (lf 837765193840148526) (lf 12550758563) (lf 12550758563)) (node (lf 44535388921869) (lf 1022424877619511318) (lf 44535388921869) (lf 44535388921869)) (node (lf 974965) (lf 792714904586289172) (lf 974965) (lf 974965))) (node (node (lf 14026940559) (lf 1026922978548154426) (lf 14026940559) (lf 14026940559)) (node (lf 11216124826914795094032) (lf 98963563528244) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698602707) (lf 1044959920737026108) (lf 14698602707) (lf 14698602707)) (node (lf 2089211) (lf 7674674279463350894614) (lf 2089211) (lf 2089211))) (node (node (lf 14563942553) (lf 1135002771930857500) (lf 14563942553) (lf 14563942553)) (node (lf 101716906541208) (lf 13691125836) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825364451407) (lf 7231916387398939181068) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178785) (lf 855771896439357472) (lf 3178785) (lf 3178785))) (node (node (lf 88253503491431971867082756) (lf 927828389891850270) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042086981) (lf 1026938369496236116) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108407095464) (lf 8560009904213916385294) (lf 128108407095464) (lf 128108407095464)) (node (lf 3424597) (lf 936845485825196080) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 891813887597920312) (lf 1597573)) (node (lf 56628540203047) (lf 927828390294700062) (lf 56628540203047) (lf 56628540203047)) (node (lf 118211393167559) (lf 1022399588180606988) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958059) (lf 8560136005003482988558) (lf 1958059) (lf 1958059))) (node (node (lf 13624270987) (lf 963857190736281630) (lf 13624270987) (lf 13624270987)) (node (lf 130304812916909) (lf 927837188266770478) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854109071898132620) (lf 972865487086747680) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859795) (lf 855765299369590804) (lf 1859795) (lf 1859795))) (node (node (lf 1728659) (lf 1106022) (lf 1728659) (lf 1728659)) (node (lf 12550824083) (lf 981897974504865846) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 1044959922079203408) (lf 52232775720983) (lf 52232775720983)) (node (lf 14093884496544365527102) (lf 8560262110191096102934) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1279039888305586188) (lf 688156) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 68723570860061) (lf 14362132566) (lf 68723570860061) (lf 68723570860061)) (node (lf 1859683) (lf 990896381021896716) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 7231952429390097743908) (lf 3211569) (lf 3211569)))) (node (node (node (lf 565253) (lf 3375473) (lf 1044938474623057980) (lf 565253)) (node (lf 7046766629) (lf 7896017206044386557996) (lf 7046766629) (lf 7046766629)) (node (lf 7047094345) (lf 1022405085873045518) (lf 7047094345) (lf 7047094345)) (node (lf 16980484325) (lf 6124994653782087483412) (lf 16980484325) (lf 16980484325))) (node (node (lf 25840603766799) (lf 11678031918) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026184060967) (lf 95665028644910) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405532684431) (lf 1022420480646676518) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980549813) (lf 1044916484390502420) (lf 16980549813) (lf 16980549813))) (node (node (lf 84023517546408279848181766) (lf 125353251864660) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 134702591025317) (lf 119859250413626) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076770979996205891734) (lf 639588119208902668) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227913) (lf 6789194540624220913696) (lf 3227913) (lf 3227913))) (node (node (lf 12819112095) (lf 1026933971449659420) (lf 12819112095) (lf 12819112095)) (node (lf 34638576148511) (lf 16912449648) (lf 34638576148511) (lf 34638576148511)) (node (lf 134705812644005) (lf 6936642382528994508814) (lf 134705812644005) (lf 134705812644005)) (node (lf 3391803) (lf 7010609516003201613862) (lf 3391803) (lf 3391803)))) (node (node (node (lf 335879) (lf 3473785) (lf 1044956072983199812) (lf 335879)) (node (lf 3959791659) (lf 8412679162496524402732) (lf 3959791659) (lf 3959791659)) (node (lf 6107521091) (lf 828743703551475732) (lf 6107521091) (lf 6107521091)) (node (lf 8523735087) (lf 990879888884105236) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214731791) (lf 113258757996598) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959783715651750) (lf 138550545711156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448465) (lf 1022425979412856888) (lf 14027448465) (lf 14027448465)) (node (lf 7986683961) (lf 7305658333195195957270) (lf 7986683961) (lf 7986683961))) (node (node (lf 5972893717) (lf 139646433361927) (lf 5972893717) (lf 5972893717)) (node (lf 93696104730988573316399126) (lf 8412679170193105797178) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832853203) (lf 8559964867118130970636) (lf 14832853203) (lf 14832853203)) (node (lf 3277077) (lf 7010609512704666730528) (lf 3277077) (lf 3277077))) (node (node (lf 88521290481808) (lf 95668115193886) (lf 88521290481808) (lf 88521290481808)) (node (lf 139650795946142) (lf 963883575726997582) (lf 139650795946142) (lf 139650795946142)) (node (lf 7047274597) (lf 8559964868217642598414) (lf 7047274597) (lf 7047274597)) (node (lf 3375437) (lf 7969840213335401267248) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1646725) (lf 3539327) (lf 1044953867785846872) (lf 1646725)) (node (lf 33538393350181) (lf 11677630510) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124497688531386380) (lf 124809334931478) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 974947) (lf 7231952420594004721684) (lf 974947) (lf 974947))) (node (node (lf 11879587985) (lf 13690830855) (lf 11879587985) (lf 11879587985)) (node (lf 797232803100295312) (lf 1135009369000722486) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698569875) (lf 1022425980218163268) (lf 14698569875) (lf 14698569875)) (node (lf 1711436586065756268) (lf 7010609507207108591638) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14698143891) (lf 1026919677798285340) (lf 14698143891) (lf 14698143891)) (node (lf 11585104751533025091634) (lf 117661569302606) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 52232641437727) (lf 8560081960708442816524) (lf 52232641437727) (lf 52232641437727)) (node (lf 3326241) (lf 990899680899006496) (lf 3326241) (lf 3326241))) (node (node (lf 99517145063587) (lf 1144001175226859550) (lf 99517145063587) (lf 99517145063587)) (node (lf 125907840311491) (lf 1144034160575987796) (lf 125907840311491) (lf 125907840311491)) (node (lf 892971) (lf 990883187016384526) (lf 892971) (lf 892971)) (node (lf 3424599) (lf 1044931877553291312) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p30519 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x65c6da51bb8042008c0c650bf8dda42fa8dcd085103d21ce2d1865b0dae087c2eb47bd8dda21ca39cc7390f7946de35886330e031bb43804799908e1e628dac45d210d3ede10f8fb68e071bb4381509184c242428d9c28d0c4d440627885730ab121ce380910110e51fa642387e8a36315cc38c4e999d42368c0cb8f789b37010c02080471d323db40cb8d9aa17f42fc3de51af8a561a928d6c6f304c20ef41be4825865e1eb641288470f59213642e84e7109942c6858868a8f3721d43cd51a184663322449c06f234202ba416c12311251f9e416885d0fcd46ae4238824a3530f3457d51a78cae17523f7c4d703ae1fbc41e877c8e7f215439f806e8eff1fc40ea87cd0efd462e26b918b00dd4636037918d03ed4696411885d10d5468e400876590c21d92425c86910961a2a8cac06f0e7e21543d082f690c746543b4475b90c61d6a8d0d1910e79467e3bd81d88eaf1e9440c8756a33b042409d50fd82da051a3a3d0fd0e8d1ed642e87b4a3371ae48ccc85d109b213434547a990d21ea28cbc7770e9f21843a7519590aa1dea8c9c82f0f8546464318746a31f1fcc287518d8f061cf23a0c06f0e82200a8c5c73f10aa1fb28c4c7530f0b21543c2419182f202320c7c1910052063a8c3cbb50c76293a8c2c25f073a0e028c1d0870d6617f437f518189ee0fac211517f8df2198c23587290d3215923e3c7c70f9e204a3ffc85d0ffd42ee37990baa2fb1f3c3e3482f908e20ba884c6f3078244228bdc6f306220efc1be487390e61ef438dc6ef0e361a0c1be5179a15621928bbc08b061145d68998626a21f168c88751738d9e195c38c517181ea034a8b7c4130ba945b62f7916b84aa0dda8b4c4610931459e227808ca2cb1df48b1c74100dd1ee642a87b88f7720643dd479589e2149a39cc7390f2945863288718906f20dc307486789fa00d2399c73310cd457e2678674a2bb09cc313515b819e131a8acc6fb04e60f4c33283910d361ca2404c87510111c7e32e871ea2af1b4c38e51558dda21cc43b87390e662194405855b0ab217f433d86fea2a7030471b4541822e053a182c6fb07aa1ca2180c30501060c0229dc5410d3214ea8a8c65f0dde1b4c1e5871aa29f11b42348034a29b1bbc37f911522971bbc36786570e3517662d185d8a293118489251478b5608a2419c7391066183a383c707228b183c432887510652046863824d0b951cde39b8810a28715dc22e865d0dde19dc33d8719214e155a8a0c869101544fe051818708de00d2233c46708c600d289ec719214f429c405513b8062063289cc3af0c8e0ab289bc5dd0bad44d68898878a26716a42d58034a2631b442be8718a25f21b43f1c8470fc544b631884cf08b2029c23f512b8ce644a643388691081449e842883ea22318c488886730f3621d441f51258c9243aa891c65122431bbc38d511f8b4e1af431f85caa23b07bc117511b819e09cc1e882e2a23309cc17151178b4e190c8755115a20221ca889c85d1059444612e82eb05890dc61b8860ea21f104c2ec510d81f60c1a885c60f101e211c41b510986220df2883c26106220e1238cc6ef0e31441626686708fbf155c23f880910ea1f7a881c809220321d44324741907a1d0287fc3e308490d36022824703ce084a1a1c3430d2a0d3205ac041053a02d287ec8630ef1045607281d28227045408986a4a1f70c5c1c844b9888a12e427250f98d361a8c29c50e18892438287bc1e7042143d67b784351ef143be124824705593e068778f81086e3e327bdcf7b086210bc7be4f7b9f0610dc7bd50f3993610c464e50f1a1e23e1c2178f80a1e310d421d8f7aa1df10fc21d8f7ca1db110c2228498a1d71bec1368626a1d3118431350e180aa4382873c05504960232872c3d90cca0f72871c24106d504b608881710259432686482f2a1c308ac0198426a1bf05d40ef50dd80ae112404650db8546432a86cd0cb016e435e32482aca1ab0e1c0c550d381f2077a868c375219f02242fa50cd88a617d2865c041016943263cf878390c61e0a00ec0550039431e123805503ce08aa00ec22b003a0232862c055049208b2861c011000e000403784150e761f5643087d4a183138404650bd8dda42f42ad837f101219f485fc73910ca1c1a85ec6ed0f7a1f1439c873710ca20442ac855b0cf617f438350bb87061a242ae50b984da0acc156809501f602da39ac1f507421cd285bc6ef0da60f3439050b588a60232859d0b30e0e219439c87bd10920df4305868aa16717ec2ff868b06fa42c6426885d0f8142660878130a1271be484c473587ee1adc05385a10b6a208c39a87970fc2424c306848090731f943078737107142be33384caa15b05fc0c18034a15721d43de50a98dde0c443698385212a1c6a853c73310ed424e31e9092a14b0c5c1a545c98b4e1722851c76910aa1d4a850c6ef0cba117438c86810aad427e37783c70736097c1c0509d87fe00d284dc6f909ee42662358564a12f1ad431d83a30e01425643b87bf90d21efa849c0a705154246187837ca11f113c2fa508d8dde202440587390e66219443b86ff0bf21c62845c5db0dcd1fae3a788610fd520d6377865f04ba1c6c307887706e321a441a436f86e2021c1b750898d5218e438050878de213ac2ab508590ea21ca841c3e9085517be0408087061117b62f6808b0bdd) (ReplayFast.packedGroup 6 0x149a93ac5470a1949ce0b38146a4e308342e5526f8c762962936d1550e3949ae1d286b50e051f2640d86e88ebb1f243ae8124a2cb1d0c43241d3a2ca074a934c62505612da6188837e95f305b40a64acd959a2be41cb8b68959b0e941cf8acca4cf092c11652658bb6172a8bac189030e0e3c8ba526382ea0dd2930c317068d497e1c3818ea4bb1b6c394525b9e3a069c71a5259854a189a92bc169028d495610692538c861742928c5fd0dfd493e1d68712a49b0c3c1c1524b84be0e02924c6670c4d491e274850ca48b0e1c1ee524384da0e42920c3170d4948fe43b923d8e661bfa91dc63324731ac437f409d813a036291bc26d21f548d604b90caa4670804156523189d6489a8c2c465230948be3b981a0a45b0f9c201508da11a155c2fe86050dfe445438c522b8d764662913c6b3212242342ab8877244d1f3e3e787eca45342142ab92278c0a1c62912d1150e011fe63fc886ea4470f8c21152218e0245e41bf521f8d5613c42a39210a43b0e94380521b87f21f4c037521990c21b9490bc7fb10ad485613982e6a4270d841a251e98c7e47a2908c3f722ad483e04d80d0a41b1ccc42c520b822e05ac0a352098d56177c373520784b217d2902c73d0f260882901c2e305ca09c411552018a4a47fe3ff880ca3fb1e9439e51fb84e60e428fcc09b01b147de2ef90d98c6a43628abd157210d47d61068344a3e721dc8a09086a3e3440c38051ef8c761c02848d1410e6642428f6c63f0b9147ae3b28730a3d31af42e451e7813645c28f2c09b01a5478e26c84610981478612682dea3bf16c48eec50d0ff2209a8edc6390dfd47668818702a3af11ac2b48564a39b45e41c051a78fd2203a8cec40d0ba946162b385648e0f1bb4130839f0e0d460e12b85f0a2df11742ab51578a1a1fdc4065111822e051a17cc73d0f4a0be2883c53b0a7213ec0a3510189ee159286cc3f70b6143561308384a1a3095c2fa44c38c3a130a85dc3e3084d42ce2a386e4a10f116c84348938072224a3efc6f10fbd42a637690b2a143116c85d50918dda460a43ac2eb222121a602090d890c31b548b7485d84aa434242dc577214121561e090a890a7168c8e648518de64242427c04b233921262d191a6908f1bbc88048458de6461241ec3bd220d20a637791569043025486a43818de60e022d8c5a10b61049601d81248bab168c2ea41f9807a07e20fdc03d03f507de01e81f687f300fc1fc43fb807e0fea056c039015902a601c80a8815700e405540af807202ba09ec04b027904ee025813a827f012c09f4139809604e2094c03b0251030e02480c2818f012406340c580920312064c0490191088e026822284430134110412b807604aa0fec03d03f908960268224824f00ec0934417809e105a20cc04f0831105602784148837013c20d471d8dde1c722ebc5a30bad1fd643487f4903b21a4410474390ea1d0a3fdc87510511f6e43a87fa8f6721d43d947d1907a1f423c8c83d0f211e1e41e87868e9720f43a547a3907a1e8a3aac83d0ea91f6641e87da8f1f21543c7476990aa1da23aec8550eb91f3e42a87d88f6f1f3c3db47b18f9e1ec23bac7cf0ee91fe640e87f88fcb20743f24773903a1dca41bc847106d208e42388449037217442d47ab90ba1eaa3fbc85d0fed206642e88228f9b1f3440d47d38f9a1f4a403c7cd100d1fc63e687f08fbb1f343ee47a590321e923c9c8190f251e2640c87888e5f2184397481590c220523c5c8610f151a2e429868a907721443454745909e1a2a3a1c8490d15183e41d860e80df1d14037473d8e8601ba39dc73d00dd1cc639d806e802f1cc400b51d587ee18d435b8481014a0acc0f985b4a26f193c2d19136901721dc434880b0aad1c7e377871e86fb1bcc1be43858de60e121bfc6f306fd0e0e37983828dff1bb437f47058dda1c12844c6ed21111c8637787208ab71bc42ad45578de2155a2acc6f10ab11576378855c8b6716842d945b58b4216d239ac63d0e69472602b91c8a397015c8e551c780a2471a87ec05321f945c60289170a303015c8c0511d80aa447205ac0fb016920462d38810a1ff015c87f513984da44e288dc667223515060298540a263197489850fb8df643ea87bc24721ed04b6021812ca1c3093487050cd84b2433286dc09521b508a602a822884570154115422f80aa08ba213c057084d10ae02b842a884b015c212442380ae108a214c0570851420e02b90828e531bdc394422d80aa08b2108c0450421159637c85648173010405c40b7808202da0f8c5ab03e10fb62d483ec8263010c098412f808604ba06ac05101a9036602880d8a133010c84c414980a605220a5c0530295053e029814e829b014c0a640d780a2035a068c05101a1034e02880d28177010405d414780a6051a099c0430265172e2d385ca8b9f169c2e7420f808a083a10bc045042d084e0228212842b011410a4405808e1012201c047080510260238408880f011c203440b808e102a1c8c6fb0721425e37690968b9b169c2e645d18b4e1742389c6f50e25451e02a91468e5f1cbc00b51d3813e189a8e8cbbf15160bac52a43eb884e16a41f586a484f3188c13c82770d4a473e27c84fb0069473632b85d6a39712dc8e4c3e90849471e04f80d2a38b18dc0fa8286a387015c29d51c19b3e3a740cb8f74a37f118426351bd9d76)) (q (ReplayFast.packedGroup 6 0x4c8640e8858a54b46ac952531da10a448298dc8230ce54c5635a83990e0149c6321927084f31bec13c5313a24e19c2988c873043e20c43db835e828300bc014814125c943f608990fc82370cac0fb4119823604643525301812603c486580b7261e0344958c4610cce1f4a8dfc1bd03bd46267b98730a2cf142c0848128a257184430e849c8947128c30a849a8eff03b43bf84d4a1fb05bc09750f58ba6088a874c6430b953dd620384030c8243a27b9c7650f1604e411081a5056e03427b6c6170c4a127a093c197024d3d4636085d08edf1f743b743f98a160f841fc44c9810202da261c4c309911e96027804b1e290bd639e87a505e93cde04392b09e5704e400982209d8f11242144de98cc646fa64bc6110c3a127a3e9c64925251d8e3e98762992b045c87e4c918c5a44aa3c4c4350e7d1d8604583068ea3185431282ac8b83191c35f87128a571214249862689b7057c08485210279007e7bb801f1e8614ac0818f71086e3db407d8d6501ea37a498884311ede136c7b99323262642ea295d33b003e3d0c991804726563dc4218843f1ede3de412b90dc803f136c7b9801f1ede10c498e401f803e35943a8842d0a5616f604185f48a57136c7b987610a623b1c295842d2646007c6b287510b8210342ed8041192a324c64b8c9121ba093412c8f371ea20d5c9958f71086e3db41f185bd080643fc352849521360c2c3c44d9b823a02541c481928f132c3c5868b05161219ac36486ad09d617543a2c82f0e891d8626d93211ee51d462168f7921ea10fc21d8f711eda123c98d401f89b63dcc00f8f79087e4c7200fc01f1e560114991842d04a64ce47b693012652009c1f1933101191d360f582128b8314bc2a940ad848e08a2036c5c10bed01ae25d8428803f007c72b93232669007e99b932f05024c8c216806b1eea06747af801f1e6e078c99c8f6d1b3602b46f48091057a01b486e808d1ede009c218875080db136c7b9806700da09642c58f511ee20cac98881f72312031a056c4db1ee64c8c033806d085a014404d916704b23d4419581f70f021e143b287490b163dc42188f6f07c616f4201847526660034056401f89b63dcc991842d00aa0934046801f1b3610bc21b8f6f1ee23ddc21384250a2e14c425284bb1d8e4c546f4406ba66e4cbc991806b03c63cdc02a824d22ce4cea035d337265e0a04991806b06563d4412c93391eda4cb48b3406b80d6019c03681f70f121d843a6933f824a0034054532d80ce01b42168051004e37a420380910b5a4cb299ec53102954cde7bc843f266d4cbe216932f1ef243d421f843b1ee23db41f184e308054cee7b69339886e4cde9958f70a66b04440975333885a0f8c20184db1ee64c8c0358c93192e154c28b85310a5614bc2b38ec70d4a04ec1c4811d034a0652998cf6f0862138c7b8532f810610b42fa532d815207e43c4874ca657136c7b9858b1ee94ca62e084068ea33dc4245840289b710cc7b7805708723db421e8f7108823de49918067085a43fc25284bb1bd24ca423a848f09b635948b38091049a094c12b8f371e563d0c15e8281262e1d44056532988663dbc21c8f6d085a4c6a993c095016d4c96050818ca6474c8c7b984391eda10cc7b783e3085a100c9918f7308723db421e8f7109163dd2991c551264316547b88431086e3dbc85d8f6c8ea346443a8531f8c86189c14985caa63b16547b852bf824a4afc09d531b87c6100a98cc31b00694c5e04880c6a62b01ac03381b5109e1dac3aa80c5011e02446b280b7092212547b884371ed94c4e048806b00ce145c2988ec7036a03143a987690276213c083812f1cad4c4621684a5086243fc7b745bd8b7a101a987c09301e2034a38dd08521561c6a986c6f3261620dc3e1887b0e354c2e33f868726134484983d09506f94c161278212a25744ac37f530384a208428b3c04722cd4c062e0840aa5ff13dc29e47f58a1a1fd442c52fd90361b9a97dc5f922414be63a18856a5ef0c4485452f581c2037c7a352f381da038c6f152f18ed204e24bec50b12f9399601d803f007a3992977c43d1a3d4bb60b8834aa5d71e2439e52e98112022c1ba52e181064b825ffc4f109d22ffa973c16b06e91f363e6876ea5cb473c29e52e38d9e452c89a8848a5c302041ba52df81120dd285dc44321754b7640d8878a5b7078c0fb52d98532084296bcc6f065a32e296ac39b12f14b4e9698395072e25aa969ca4307422652968c2cf259f03d417f4a5f8c6618ec52f52cd874a25aa965c3a7259318ec38252c782e604ca962c3a714a54b0e0b4814ca58303cc06b52bf8eb61d9a95ec09503194aee0918330a5731aa438152b7874e47ba95ac4e924ed47be35991eea56718d494552b181020c1a240c45b09014abe09185128ee320243b852ad8d8e1c72955c6050aad4aa6186835ca54f029c24052a583e616ca951c1f50d7216ca950c3cd10514a7e1869198a53b18341c2529b8b42466294cc6b30e054a5e3649198a52b09a4171529384d2189a937c63924dd4a46319863b14c94a3e2758558a51b19941e98728a5170fdc2da5289841a0d2a13cc31704f243ea943c3890d4947d636091f4a50b1bfc88a871ca5070fbc32092818d82172293fc6090aad49f60498034a4f718ec37f4aed8d6a1acc57652798cbe2afa90ec6b5243949de09b85278a8e) (ReplayFast.packedGroup 6 0x664467933527c1233e35085a70d2209ec14c9327138e0d1462a849509224fb46378c5d18ce318c11e83270b5e058407688cf03f94fd631186a10b4e16ac34882b1055a271c9fa53fb805204ba982c5a70b564c129fcc12f068d4ebe9d786470d22339c2c68712a7ef113420353f5868e084a9f9c5a70b5225f29f8c167021e04ba9d7c4c90c8e1a4467387130b264ebc65053df87ae1ca29d7c5930b4e17b49d78c8ca7af4f5c630832718a94f5e194832b195d4ebe3718ca88993132496fc5a704b24b7c2f9533f8a164eba976c491016d4bae1b792ed06e932ae11f8239195507f697581fca5af00fc01e8cb0a31b10fc21d8d0099db078c8c64c5182e24cd2264c6470d22339c38985930991303607280ed186514fe3ad933e8993191c3488ce70e26188c9ef84c9055a0acc12a853f02e20dd24bec495081114fe35085a70b521a441a593d906ee05e40b5853f092a101229fc6970d3e14fc2d393f112fa31946378c5118c631a462a85210b5e4f5c2f18c0c92fb1a7c34886970a7e1a841a5897d19ee33b463a8ceb19e614845fbc50b17ed25f60cc93b31a12349c96b897ca7e31a7c34886970a7e1a841a58c8f18a6326c6438c7127523284290832d15d14fb601d803f18c513269cd833d03e60d8467385a709920a649f693ef276626944d389a90d5618ac364934f24114fbe9f08c2d032e31829f0c19927c14fb66478ca918a630840ce93b28993191c3118ce70562094434887130ada13241ba53eb804201c405b4c598c3218842608c5918d94fa634b869f0a72186431084c118a6327464d8ca127524ebc65353e7867a4e6a9efc64719ce1a44389858f27bd4f9612a8374988301340248c40a7c7024c06a53df8b524f7c9748424a1df43bc11553df8c8e1a4467387130c32188431186a127be09542b484c701ea0c1c16780cf0722063a9f0c19b18394f7e323869119ce1c4c31193df0561221e3378886997732ec66a8235199132ee121823919754f7e30c8621098e03c4049856d016d4f763b5813a98b331bc6338c5918ae19bc63284a90ba62fca9edc08301020dda9ecc08901160dda9ebc5a71816179460752398c5648e2673cce707620dba9d7c4a90a3a2f7a673d3af0b32339a9eac16927a3070c0ef4ce799ce1c4469185a70bda1b8c69553c782de04ca9e2c13b2347468c2a647cf8a3a1f3a9d7d3af19cd4ee6088813099cf1c4467353af876209ec9e8824527aa4f5c0b086e327661c449e382a3053a4ebc62a8c5918d200f42ca8c67087e19bc49193b8a75f4f1465b8cd30b2a0cac9d78d1aa7af1c4465253d587624f4438892c727894f4e4cd899f07ee26929e8d3cd0e2234aa9e7c363130d4f362d385eca79710c439d53c988964e629cdc5a70b564e6a9e3c1d127464f1667386e31a454f0e85587a6a7674ecc9e0c5e3134d4efe6428cc919d20d5c4c353bd82aa04ea3e8c7d10ed54eee027804b18f14ee607582f897ef169c5fc85df17ed4ede34b869f0a794ed64d385df13494ece2d389d30bbe27429d8c5ab04554ebe3378adca75b18342ae53ab8b4e16ac1298212a3bf18d41fb91dea75332642858ca08993025426453998b4e16a42034887857a0bd2441c883110e0232245c48b089610124e3c043273127162d389c9138e17744e253a78b4e260c4c085dd12fd4e9643b87bf06fd4e8e6528c37032e4b1c63553858e7e4e129d0d1fd05e54e7e0bc808d04aa0944157478b8f161cc29cec18302fe44ca9cdc251042534966888d250a4232029ccc111012a44ca9cbc81322fa0dfa9cac6bd0e254e4e32886c7224149c636092708e831d042a647cf887a12a420a87cf09a9438e39e87bb21c54e46308861705c5200e3ec8802a71f0d349bf938d8c86172299ec16d26794e2e0b68531088e154a9c4c3e3080d4e1e23584c68a6b14d429b86a4a70b1dec0eb5383849608aa9c0c10f02ce052a9bfc1e7041d4df607d90ca9f5b0b0c7d64277863a09dc1c8537b8ba2094c2e45323830a051a769c6ab264537d66fa8ed303663dda9bcc0f3241d489e2758577244d4dde3699120a6eb215c3745373a44a1c62430c5a310c14dc6881855ca6df1bfc881916ea6db198c182536ba33a13029b4c6ff26cf48343725365881a133426052198ca6168c2f19218a6c705ac0a653618ff621929afc86d104619c29aec081028d4d6e27b8538a6b3080499851b18da246c28cfc73f233d4d5e32182b0a6ab1794372535390f2206c372531984d609bc98c5351a2fa21fc890534fa64216ca9a6c0e705e602a48c8879ea6974c8437253498dca4d1e90b85d48f531ea442c5345a242181c1be53438f56206c8cc83310a0a1ba29a0c6e71036210a99dd2dd22414ce6916840307c614e2413d1ab101d1f963f28826a66f0c343a1532d882644c42be887b0fd212c2989c5db05d219ca91cc6510d8e17949899120a2d313648b44a778c5a48e453b521390f621e48d5881b0b661b9c0f9921294ef18b499687050dfe0e7c3598a76a6671a6c1a2531ba63621ea996c62d265a0e4c3825331862e42941a28171025d4cb631687050dfe49ac1d386a70cee29a451c862d0ca209b487d83bb224221ec411932d0bb619cc1748a85265f083432182aca65b4cb41068a84a65b43a4542532b903a210297ed2fd10f14ca62f285b326421b9a991c5e50b61))) (q (q (ReplayFast.packedGroup 6 0x52327bac4431ee9486e217921aa7eb184c9fa52198daa486298fc5a7263d49de36c927687d7015c1f547df88b61f7a9a8c6d326a152460409334a48f1acc92343fb88660fea0a0c07b028149ce0879272a65b197499653118dae4c42985c60126154ad636c92b4a2af13ac8ab52118d6e484243ac65510e951961889490a8130574a32537f81c64dfa96ac15928111d2e119874a824f056c09343f988660fe28b3c15922cd43d611c90f4823708f408d4395872a4b52966c3a3259948263649208a93711342a9547d81f651f2299c16d0a65514e1d6945280db094c0365499849a08aaa4bc6db25193b4e3158ed2a343184c8d048618cb2218298bc0dd262d4b6612792d8a5eb038c97a52f381de4bca937c62d24dd4a46316929090a71b3c429484f82a6213a424c6cf109120f6379883ca8ef03c4a3b540d812650320b7c16f26694e262219388a7c703c49f15495889a4e6292ac6c124a9472e22291caa1ff110c87f50f7808a43daa49c667019e0b9a9a8c3c126a24422a48c25f07820df2a47c1a70356385a9bbd23f26ed516618d9458a91b48949bb548b832e39ea3e9c7d3090e0abaa44d17d10e21c0aa43c5770ab51f1e3e38382a90b429c39054838bf217fc984548188ca4402a3fc6a90dcd064612a8190a8fb093c14c83088a6714cc0a5544188065104203547b887a03bc39840bb81fa02eaa3cc6450e2551de049930f28eb199c06854738cce483a401c51d28e6200c2a654738a3a12a420a52818096056439f51d3841e4a0410840c78022031a13ac27505b6474aa38c4ad036a0322a37c615098d51b612a8f3706e951ae07d9448a8d303d490747eb81ba0244256937f0fd61352a33c61f0c4a132aa32c32b0255124607e8491264d0b5e16b8626a8c7184430f82aca8c30f94201545f8f461df2a2ec0f701a942d612b90b4a8b7028c0508626891f03f42475459863200d2056c1e70159515e0c38034a4831bec920545588b211ea604d1290ce92fc690e830d22c92fb62d4869f0d2e14e4519c445084928b65f68a2d144615c45194bed97e22fb42bc8c0897e315fc2ba8bf085cb1d3c3b280c5001a04e216ec2e50c3e0b729cac63f2729514e87d86bf0c2e1c4a5b4c8770f7e2da2a23d4470931514610181f08937126c24f86412711513e07991e4a89b00b4018818aa89703e4a24c095219541ce36a8547243141ae71a9073095641aaa23c6492196128aa22d0bb0985488e201942107ca13027bad22307c63dd2a21c09101ba02aaa20c6410b9550fe1498626a87b021c04181dea877078c110543981da467a247c48f016d50de0d281dea5db03f4976543588ea100a15ac4530c8617da155c2ab0c2e0ad23e8c77903a91dbe3b7841887f7142c1f084db0fa20feaa19c11d023e1a92a18c1bd2601218e43193bca85f05e41ba486390c6075aa16c44f080d50ae2248426a853083c9c68212a84f125405b542581f202daa11c0f9219550861f184430805507e36d85c08f7710c420a476d8f761db2a0ec1bb0299506e04880dd018950662238422a82f1de40ec50dd822e052a4d9c09321b91dfe21b8479032e26cc3bf85711361437607880b6914b094c86e48a3914a228c04653fd812a21a23c4c11127f90cfe02787888037006c011808c83d707ac1904019803200840464113822604ba19ac33f066a1a92a0ac4310952135229fd1910a7d486e02783e12435504e12c85f2a82306ac9de412d867604b204bc0970132189a9bfc4ad035e0312123c24726fd503e0e5920ea81b03c4865540b808203e404645c18cc61ca225fc3b10b8112f61f3840885a712f425f862685930b241698626a813148409d50cf810e433a655c2371955501e22491c880db113c0365405809a500e39e87bb06d550060198212a7ff10a42158085005a03529fec173025d4fb60759384a16b040c85a53e1855a0acc07d80b6903b207441553d7813644ca8d0c62323414ebe9eb8cad19b20cb462e52db81be311a8d0c2b3260a0ac28c6c66f1939271628589c499cf314c0af8ca09803178c6004cb982a6042409c4cab86a60daa57ac5e317612bce2d38af30bc62bd262ad18d1a1210dc68f48cf9956468465c474b865a4b6a264c16302b631a21d4c0f1012603420fecce70c46191c0fe83a90566093c15843a98c8e339c0fe80830d22233c38941fd8c8e1a446738713099207f403888cf00e6008c323869119ce188c35085a70b560acc9fc821283fb169c323869119ce132431186a10b564fd40fe808101f61d2a0fec64719ce1a4438981fd0c461d7404683a9119f15b499343a98c8e339c26485a70d224f349d786230eba1a842d5827b0566084c1918347022205cc899808f07521f2c4678cf70dc633ca467c19b18761b8c61a47cb99b2066c61543a987524ecc67b475d808a010415941fda79a4ebc26486470d22339c38986230d42169c2d586fd00ee01fc0428089011610b49fa81fd0eba1d2e1598213266a0d1a1d4c6fd07521f2c3a593b318760394054475d8d421a4413d8299012a271c1a29133020e3154467875d19d232b419693a68ebb056c9eb875d075131563508691068a33dc66c93d7274d07f69fa827b18aa33dc66c824502c24f8414c8095264e271c6579133092a12449f693d7022e33ac6778c750b5e03b402581fca7c34cd49f74c55a7ea) (ReplayFast.packedGroup 6 0x4482addc865210a4e4aadcc6510c5a489298ed31d10c956de853916eab6b1f04ada468ba6161a2c8cc917d2b6b21e49a2530b8c164c2aad9d0a7251d52260e7809b01a92146a448850ab6314f429d84f9084955762d1845d2ab9457637b866522b91d860428760ab5f159434c8728ab5b4d0c43553c3a786527aad5c38b0c4d0c1636d8304ab53112c205526583e61af493251eba3d604eaaa6d45b2a99569e1f79254ab4b0ebc92155a3884a14eaad0c3d323f54cde3669336ab3f1b2c97c90b2a527191c0fe9292a8ab1134205483990725152acec6db27bd566e31f85d0aa4b011c02285d0a9ef53dca9251dd8d5a0fdc8ee9552a7bf19949ef521189d64842a9dc4e92a75566637190388a4f13a429355978b46196422e8836a52f168c94b55958a8e553e85995870a193d461068f512a9e4a223d8c7b110e154a624f9529094142a618886b32151564e26c859ca91f523c1c15591a8b21a92854c4e92151563e266859cab1b0fdca2a558b8cce131aac4c5bb0c95561e2ed83ef0b91540e26c9502ab0b057428755838cc220daac0c4a90ba942a636c90a8aaff1b942818ed2aafb1894157479184421e443b555178c9e545a97bc6cd25ed55ee0458228aaf310342ec55778d9a0c349a145d78c9e178c36485d6aaeb1b6c9ad557389b21302ab8c6430b9955beab785930b1e3e2aab7d0770b363e4aab6c6410b9155ae01d803f0a2555a62f186c90dcd559e1018406aacb133ca2a556388d6456a3f2c7e50901558610185ccaabf13dc352555d8cb220caaadc8092a2542ce35690b2aab315743068380a9d71ab4a75527589d249d2aabc6532a915556333846b0c4d554e1fb8ed29ec302540c94e8d9ec2065c7465551837e077aaa7c3ef0242144a859c6cb21655536a198192aa97022404385f6a15b52d48564771aa261dc40d15549899e19c2aa3c6530bca18ac1fb84cf1da64cae9958670aa8b1f04aa1c55d0c124662aa0c5ef27c954fe1069527005a4f82a60c82f23391f4e92a927129821f4a433d185030605fc433553d89d6195413086f30c5e544c7b3867f0d0e54d2a9dc5470a1d54e612d8836aa6f198ca8055358de62034409919922fa182c1c253438d5a4d0aa99c44d080554c6275845d0ab93d9e22d8f66aa2b3e5c6fb81b51da9540623095148fa709a4a80864904d2169c92a820d0fa554062d3864324aa5404a93552f808a010415555259ea254942e54e05835e3812a96c3e72a49149e3658526aa5711342ce552989c2101aa93d25524e25496227840297b318bc3158bd8aa471364a90c461093d06560188194a5131b04944548f8d0e20da94fc6cd253d0a26053863d05113d9e88595129d933a4c6ca81971ecd37ae6f581b51d9137c676781b51be13b166f38ec5036a3da2781c19d1ecd0f961f284729c3b37cc76881b51f25374e6f28f03035e374a6f2c1ab034e38726e8cdd11eb63b0c0da8de49ba3523c77e81af1ba1547e71e8e61036a36e291bc3ab246d54760a38081281d546e275857922dd457e329915eaa33087ca6355178bc619caa8ac4d9098d4276360909c892f121c24b86268b6b1adc1fb85b52a2713aca86551182463a4aa87cf3729b94ca631593289aa706640cd8d52aa1b116c2ae4097812e02daa85c199033635123d9c35d0f66215aa84d4a90319541e9f080950565541612b8306904f18ac2f28ed3265619ca2dac8270b69540e230915aaa030f9431354ff8c22187424c54fd8c8a45a2a7dc6b70c56179427583f708b616c4413855ca9f31954339509d8c82172484e85caa9ef081401a54c9a9725324201513b805a44eaa7ac3d1029153ce03787f109a953c60538d7ca9df172c2e7844307c6190420154ed810a02240ef54eb8d96151c37454e98bb607cc2e554e7849608a2a72c08b0aa5538e07e9448a97743dc16f82e7049e52ea9a3d3470dcd1fee3fd883ea9c30b7c16e866723c94dae2f1936a9fe738342578ff2a9bf17bca6ec0ff03bd45de2f791770aa552c612b8308a04f52c42b2501ba04e3be4291901aa9b7028c04a849ea2ef02148bb5017a04a3a142859016a9b313ac2ae54d780a601440e754d5a8421724a69c44926f553460818308a99f06f42ce54cd8df61a94a19818910cd532e16f917105cd4dee9bd85f50b915326a5c808b089e083c2e554c78d92193c2f185d7242e1b9aa62c6310511204640885cb211e1742a61c643052e172c2e894c1889e4342a5fc375069152f617394bb81ea0c22839c6ad20e54276102909ca97317449bd820ea2b7199c8ad460f88b6183c41b917d101e4282405d1b109e215cc40554798e6e156a9fcc09501714c0e2b69478a54b1794355862b26364e4c174887b254a0ab2852c31727f204448529303068d4fe618b93310422021c12893f8a6671a34999523384d648ca0a4c27321f5043e0878148a6c74d8c0a68167068d52de31986b10b6552d627e846f0ac952ce2329124a9631a7c31350c189c643028bdc70122f245eaa57c5e5295b4bf49c9531b8ca218ac9c985e5263552ae2ef88728d731ae42f2949ca95313dc8c254a7805600bc0c65341a68219caa52c02b04d64f82990c6370d721794a4e93212545528e1e5949d29434b749c95225a44a4482a4fc30f072e0dfa600c5e5180152761b186cd0dcd45d637d9174a6ef18b49bb548d8c5a)) (q (ReplayFast.packedGroup 6 0xab615682b104024e9604a8034a53b4a742ab5355873e20129a8c39d10094c76379865f04c220da42ac6af293921361e083110de60e1442a85650f821804426530b8d564d52932c63f07821b3418883630d5e0e5cada87ab10360cbc932949ca5571bd4b1f51098de61ab4275953496d359442bb95b690ff0de41da4861a2fa21fc3e2873709e215cc95587208447088c5b48393172e201636686a92211146e2f18860844720145b4851b16d2088c3578ad2a54f475c5c3422384462da456983b1149220161c98b6904be4d443288b948a370ec4524435b8fc64a9a111c3930d9a0f04188868b2b6a206c3da87ab26122da41b1949d06620cbc374835d06b608e408481530882146c0f1854d100a20043c98765044604ec32b95ee96d32da41c986ad2c9e0f043668311124e24ac34595b529064c2c27784ed10362b7c9d28bbf0ca24e4caf3935110f62ed4133826510464c7493853a586f20eda5b4cb690d5a0e4c1e086cd06221a2c98584eb15ae2eac1d886512c3a29325b4d65d07264e941d883c10d9a596c32e8b6922414e961c983c10d9a0c4498593a52ca5597623586ad07260f0436683110e221a2c2738564acb7291c12f93510cae2e12b2cc6ad0d9a0c4437987ab2332489427589a2acaf26849128ad4a5372b5c56c84eb253559562be8b9aaca74e4c890865d15cd594632e85770e41593e3669108ac7719742be8720a44b1ab4188963aa2130c441e094830e024424912564d84d20b82535c39714d521cea268424905319cc338947b0dc91d162d1874510e516961e68828862716941898742ab1f1b9433885452b1d590e32084672c8600d23d9c6cd06c60c343d9535784da4d5ab25c3a72afd59269f8853cac8f1eacb1347b1ac4e1ec493556458bc62122b21c3ff093156563569594aaff09741758288a39b0e7c8e695d2a5530d8c954479589d61b342a38794a9ef151c09b8f1aa98b1b04a7b473990361ab42d0957e86fb09841cd80a705d60df439c94c4aa8b0d8c09183971cf54896a419224a5f713ac97d510990ca181c8559108aa6b54d4aa256278d5a589ab20c2612aed58fe3339292aaff55fc8cc563d8d1a14f2b1dc36302460e5c198481da95620748fb560386221bc4b019545aa8a4eb2abbd0bf06f94c762ed872f295a1b94338867306ce0d94a3d52fba5f617ec300931d0dfd1ece3d994eaa62b1ab41fb91fe9053585c2c087ff105145ee37686ad06c60e6498a917b10d6182cabb56398c5a1bb435686ff2c5221b443591ab103655faa46c651291958de3d5832eac6b1b04aa755b38af656cc38c55d1a56e5744432553b8d5a54eab19c62d0dfd58c6311861f0df60c1436d9433264958be304880929b14cc618b834b02224cc2b16c36302460ccab15c5d706a255a2b14c5a122ca48eab13c363061a0e9495d562582463aeab11c6ed06c60e94abb554f8a8e1ab4aa755cd86c65462847d2712a7e549c92a820d04de0ff484790d101065732b10c4650ad656fc3498564a6170d8c1e083110d8e1bccada930b2aed587e92a952724e20834847802d0106095cae6546587365192af3d5e72725587612f9350ac3700bc0c556198bc61b34889881b0bae0d4c37347bb8faa1eeab0bc5812569567e2d1959eac2b21b4435882f1036584eab483530bad567e2f1959ea327178c41e919310e542a61cf90a8a6eb4cdc9ba523da47a2162b08c16b0295583e328937690670984419560da18e0b7a9d6d3ad070955fe35685e52afd4d2e12f839d23de45e41be51ff8bca4d2c7694795826e15d43ca91ff0ab1582e232856b220147de35691f6ac13181c1c25607843e175a97dc6ed1096466443b886b25f558160d88eceac070efc1889534ac03178c2ea51618d8e4582affc8472bfb429c8d855fb8ca246c2afcd45b0325523e1cd825f0c62523aafbc3bb2725567e35684e92b3d57d684a9392ab2b13a4aca5425812a5092aa7c7430fe6215caa755bf8c8a56faaf9c54709d21ab43fb881b2be61442984c3c50cbe098498455f3ab0e42caaf8d45b031557be1e393a52241463e35684e90a8e1d0c8c755eb8bca18ac36386ad2bd557b6175931aabd721ec43c95e72356206c192c5b3064a1b9aaf4d199101a155aaf3c5e50b421b1c37786ad10f621e48d5881b2afe4662af2c0cf0cce456c31282e2abc702f41735583a4ba187488048338cc2116441950b188ba560a36fc4eb02461ab418783970dbe1574306860921620e0aaf0c0cf039d577e30f82b0a5f74bec37f43698d5a152c1b486e8abbb19742c18718abb7177c95155d98cae1762928d1410e664944a6c55d790de49aaaeac2610705438e12090e28dbf0c3c356880d10261cdc3fb87ab22fa143c19883830dbe182c41d55d3873e1c0a8f7c39d23dd5746404928e90a30e64428430384920c0a948d2910dfd573e134953eab9b02dc155482990f220a228ac6350a291f3636d86a48b0f1f342c354f7aa4a53da19bc3370d49572e27b81c90a795726022804306954c3632e845926194a2e332925c8a2b0d841fb86ad10321fdc94590d903e61b8c1a181210a29043e0b3810ea3e747cc38e55398d361ca28eac7e32356168431a953923a9571e89e9086ab8b4e4c8dc9552ab87033c16e55c18e5e1e040fb51b58aee46d2adfc56b0e2549fe8a0927e8d171bbc34555bd8cbe) (ReplayFast.packedGroup 6 0x20c64d5837914aa0edc1cd8cf50b1a33c23e3c7c70de60c44133872b0fa6567c5dd47d38e562efa3e3c3110d5a1bcc36687430fe6099c3d387c70a1a0fbc42588590dca176c10e8ba32cae1afc8f68b9d0bfe2e823e3c21d0a8e1ede3958ba28e5f1cbc2c6858f0b263454a1c8c9e8e5f34842ca85991a3250e465145158b462ef2277c6bd2b2913b6027804b0a510ffe3fb881b2b290d7e35e863f2b29099e00b87c7175e0c44366821d174a151c4d687a915c21cb437986ad17822e942a384e90bfe2edc360863f0ad212fcaa78a570c121804690859522ee3464668866f0dca217c42c87bf291d087610e83ff0d5a52a4133835f073e574c43290ab100a2a24543837d8c5a4a6a1afc6ad1352266c4d3897123b64d84b034267843a14541ff86f90d5a1b34188928b0cca56741dd934b04ce0e7cae992f710d6219434290ab2c464be450b89f113b258e43e98a1284cf0c4410e83ff0a2a4a2c1dd934b2b3a1b344d4862d2c72099c4b0917b12f1099e33286f912d61f4c4d2421da57e0ffc28a86db09ee0de497d821d06de2b7c1da87a92a8a1514b24421d87fe52a45bc8bbf07fe145436d84f706222eec2f1821d15160ef41be9311103a295409a8bb50c86150c36094d4843b178c327862f1256249c1ff851509ee1ab4366928b2b3a0eec10e93150dca2ed442f85a70d8220bc8ce91ac843b178c32785a307fe145436d84f70d5a1b3418886f30a8a152caba853d081a04d42ea882b1062444c3df884b0f6e210c1c284ef09da0d7c338867304ce0994397821d28f54c6631f9524a62701f4022804300f60dd41a152fb8e56145295fc5150e5626aa94dc6ad0622574cb0a9220a213033c857483988b220e2847c08109c914561ff86ad002e0c441bc89ad211e286c1ee83bf0a2a2b84a54910916f62f0c31c9225873e4882884c9ad295215a45bd84bf14ae4fe40538d9ea11f005c4d68bc10d5a0c448478bc3073e574c316886b177a5864910508f87fe005c5e089ad2c162dec49784f723ae15a45c594b52202551c30a847102fe2edca628f5195c20dbc9dc836310a3048c7424807a2f2201228ad3c324490ffe1ff8bab07fe268c95f86db0d5a0c4428a8a830cca1ca439583bb175a0e7c31692208a2b268c3568311077a09843958bad073e18b4abb43ff89d61ab4366831122124a6c40386ad0d9a1bcc1889629257e26a44b0888b111a2694316959d0dfe25c4436886b077a195442888230fee4d2c97b89790a2a0e4c32192551ea24c4c84783ff2631442695f86db0d9a0c44395910907760ef4394866515154be618883bf06fd1ea635686cd06c648943d486e8a57f005c5d787c78d5a005c3668311135a4a6c3e38bc2a53713ac37995d310d62194b1791988f8f005c5e086f3135a1b3436f8ae1062244241de8a8d077e286c3e386f3135a1b7c57084eb0d5a2dec22d951329f6203c4068813176e46648be863f0c161804a47838314ae0e4cae747c78d7e15b4a819303097e2e2c1c98a572a62097c3e35265a4764d84a5551ad8dee1b6c352854321f205b408c8146a2bf0fbc2ed91e8909b0d8c5344807877e580a402c311235917fe2d092f9261517e65db85e5178113ce08492be880b18bc8af4223a5c2139200bc4050446005c1e086cd27260c448848baa8447088c00b83c10d9a448430384050d5a13cc2358569109913ce00b83c10d9a448432e9393170d101600b83c127262e52111c2230d5a005c1e086cd224217e418895b5002e0f048a58bba8447267c9aa8b96802f005c20283110d9a0f0443b87bf09e6088c2b4851504be0e1228ad1091499088e00b840510ee1efc11183c106224e542ff946514a6579c52744f3802e21dc3df899f28ca292200bc40510ee1efc8a0822307820c4432380170d4e19ec3568713275a15a45c74017802e101443c822307821b3418884f30d7e12fc98185692c3e44245b88bab174e1454a5745ff934a579c4d444f3802e0f0418884f30bfe0d8c93245ff90f2005c27985ff080a191c40d87b50f56088c1e086cd06220d7437494eb026a151427a96568bff1eac36683110de64a6c91296590b42269227ac56909ee58f438944f3802e101411183c10d9a0c449ca85692212201200bc4050c8e0c4436683c110f21ed4a9a88770f7e45041118905133e4bec56986bf26662e3c1c28847275a096c2ff826704ca13cc27a80172606201c5ca953f1802561a999c405133e4bec5698569097d4bee1e09482a4cb2b64af38adc900b268c9328ad6880b10144029351073e25ac202880507320e7c35488770e6621e440d83c10d9a0c443798979133e4bec8ed89a3133657bc2ed9271134a16848cc84e9266557be8599333a9522682202c40510ee1efc43c881b04460f0436683110de626aca328a55172e1ab48848bad26662ed42d0919909d22e8caf794a90a2a2de2999cb970d5a1b34106927124aa176c22790b30dce1b945d183610a8a52a49999338abdf206c36686e70bb649c45da9209177510161e08adf290626aa1f1c3e308094a763df91412539032e0658104ab6f19443384a5b8c5e296aadac6ff10ca4214855960922414f160ac93c4ab0f4e4c43c881b10f6208c32886cd0ce21b94a56843d06ce1532a9ac04d00960d7a997c6712b0e11f2989d27126264cbaa4ec1991c91520e43b87bf293d)))) (q (q (q (ReplayFast.packedGroup 6 0x20ee9888b4086f70dec3608b8286f7195c9a886c70d821a4c1bd883b078e0f345d3918515fa2ed436086bf0d4e1a5491b91fb230e2dcc52789a507261bfc053937310de06c4917483ba6a20dec360869310764614a818a2e90771b049a8837b107628d458b8269140e2ed436086a722121034948886d105e21242f192fa962f1a9c3608bb51426524c10c92f71765281e503821d13f520ee3608273246e20ec51ac46b174d20ee33386c10d7e1a44347864b0c4d0dee3638bb50d821a9c34a92310af60dec8fd83930e06219440495131426540c5b9437b8d822d043638bb5246215ec32b85a30d821a9c1bd886d10ca20bc404951329b2115c58b86672a0613649b58a3486f713ac37686ff0e0617f41bd883b0e6e53629a8c6c115094d2e0c28ba6a6671b045d85311843a2c2a97ec6c90c5a178c9b452fb96ce087459952f78c5a175c9b086fe976b1b0435f8bb4a11719742bb8718908f15cca428846969f11748454b17969e087458b52bf8d8e4bf48b052b38ca6195455152a38bca2e9a603cc0117292d7e349868d0aca1874394410f8c5a1a9c37f9361021d238e58087f5a30a2c22087c6c90c9e178c2ea840d0bae1b042f6862d0b461bb435386930d1a1bfc648886d10d621948d58823103619c437390b30dca03bc21885450a961fd410e835306ae0d4478687390e8613ac2828539180e3a845af8185021d1fd611a804d0d820c8c3fa94b711c6438a94dd5eb22c1492633184c0a427111c21351ad8136062a8c7d1950482090c37340ff81fe0c22845c65d10153d46328880a9e5711ac88447df8c7a029c3ef4da7819e456c85784dd084d33b6399923a99c71b1c38c4cd784e2346262fc7330e09316e20f84c28fcb13ec0c947b7805600bc0c947af8d5a18b491e90b28f5b42cc96e91b08f4f13dc8eb478f846633b23b4c7690f1e3caa2fcc0910185145614e946a83231134023805101ea0642289c52f0985143664f83f70fc90cce8c48b49235a2f0c5cc85150a261e9c2868ae1061a0cccb108b7a866726b435685f9024611d43d786bd03122edc39a8a5704da4f840f983330f5a1ada3d7c5690e2517e6323863f0bf2295c3db8bb68f4f144c8d68bc323122d2428a8569173226b435f95bf16f64e5425f8bb727f2429452b83f70066029c2048da68a2714545cc91ad17862ebc2899395176e1e9c35f87130c8a2f04a7d8b7a8f4f144c4d68f511731144e4d68b99175e1bc43668513174a151c3d3836f0a1a2b841868123231e316c9638ce28f4f2ebc5cc8513174a14548d68bc323122d243d38c5f06c21ebca754c5f8d7e0c5c1a381212a76556c3f947a7a35a2f0c35f85152535144e28a8b99135a46b45e191891692144c090812315c20c5c35f834b068e07cc128837502f205ac3d38bb718be1adc94d4c5fa566207a3d3cb99135a048c57086bf0c7e4a8c909451397322ebc27585150d5a46b45e1918916921b3462f87a7062e1afc66b836124920d1c287851327e215142b68b7b07ee2edc31f921299af2e645d784eb25661ab43f988570a264a8c1f78b7b07ee2edc84591e88f4f2e6427589ad0de2145435691ad178624b48c48b4906de1434570830d0742295c3238cd7266e1e9c19981f30ada42e266bd3b918b5317e5cc8baf09d61bc428a86ad235a2f0c62f87f324924acc1b78ae119ae4cda959c809175e2e64951951316f54a8e35f9302a49314548d68bc30a1a1afc924929ba6062dea949c21f0cb655e2924c7f310122ebca898b9898bf2e6427585150d5a46b45e191891692143c289854507de15b45bd83f7176e18fc35e91e90bb6317c1b0850d24c24fc4909d4d50a75317e5cc86ad0d9a1b9c3d7c8592282544a28acb990d5a26b48d68bc323122d243668393075a1434570830d25761e9c3d78baf0de213ac28a87428f5f0e4c5cc9189169246b45e183ad15c21ab44d6850d061a4aec3d7877302460ebc52b8c5f16f6029c0d14c5fa35a2f0c1c98b9923122d241d68ae10d5a26b4286830d25761e9c091836f2772316c62f933709d252a45d247b787421eda401c433100547b6b1b886aa35b1bf4396519d84e6492205dc4f10ae245ba04cc0b9281a02ec04c84c6a313005c10e8b98a2f74f140018740900f201c380517788b620da86cc6372bb5423e378955c9e071accae94d21832e3c0a68cc6f92aa934560719470828301cc0a04cf58da258ea35bc6b7256533c636795d899a31acc8ed4ca38dea4a4a64fc6b721b12f663168bd897e318dc9514bbd809a4622418c6ab2425209635a8bf08feb00f4a0247c7810617da3dbc637254607d441247a9a91203d40e7472fa37a3e4a2fdc3bd13bd14361b18ae089db2034409919922fa0df6305838286cf0e7c40242678112423a10ec36709d208744d08b9f1742099c1cf837c83db07b4117426786ce13a4133821d0f6d0d9e27687a90d5a1b3418886f30a1a21ac1b391988a1b574c381839912f113b63d4821d0d9a0c443e383678d5a1ea42fd86ff10d61fdcab588652156206c3ff85a30c161b3418887f50a8e13b4a7590b30a1a0d9c1b2843b0e5e0e7c1c147f5843a2e7a3e3c6ad0de658a48cc886b2ba61bfc31489a12c6a26923d4c7c704ce08743db85470e5626ac3d48ade8f8f1f1c133821d0f6e151c2d086ad0e562ed4418927124aa176c1f787f52165) (ReplayFast.packedGroup 6 0x1f4022804300f652fa176c21d13e507962328500821f043c0f285c106261b2c2a382ed062a48ec4358865103620249858a170aea4a3a18ac10f0d7e0c542f28bbe862b0bb42e081e50626475408786bf0d4e13a42a386cb0dca215c3ed885f2356327c42c914114322de42ba8525081a546c2ab8b8908ae198cab942ed862a0d94349918507e617040f285470d96043c35f86a709124c5492382ec891317040f285470d7e1a9c5e48bcd25fa2f2a1f9c5c103ca151c27485170626043c36086a70d26424c2a0858d0b2617b4162907f1e3e3e448ef81ab14110d9608785c103ca151c91386330d961a9c91e930b17550c562e081e50a8e1b2c08786a70d260c54918924706ca206c9858c15230a2f6a1b2c10f062a1a9c31987ba862b1a9c08785c103ca151c91884e90d960c4c35f8693177e551c985831510ae46143ed8a310afe49dc59643158d7e2f72189c31303ca1b2c2e08547021e1a9c162936724750c4e34686bf23aa170418a81e50a8e043c3538312862b4db42f34313977648c45c442ed982e48c45fa42639f822d0a10dc21d1671079613185c10d7e179c13181e50b82043c353869311c648bc176821d16862cdc10d89d085db043c2e0826311c648bc0f286a70d262c34580821b0fe9098e0f2810f04c60bb4587926517710bb613186a7021e1704319923b10da46ac1fa81e50646179432a922f1d1a3244a5b82e905da07cc1898b7514a209b41d590d6862700f497b92fd0a961e3a162c5e50bbe2ee2131c1e50b82043c35f83230d4e2efc4958b11124e18ac2f286550d9a33b45d686f109d61224413867326820fcc421883f06ca206439c879b062616cc18a8351069e0b1443a82632b81122635f8bbf056e475417491d1246e1c9c2444ceda16220745dd44898d7e475491b83d514320eac13682b70b82043c34894fb16f24494324914905622e248fc84890af2454a471c8e3161d1bae3758b3c83cb07942e091d517422c3c544949711c708745a246eb843a2c1a0f2c5c123aa1afc0f28a8b0bce525c5d145e7968e087458841e583ca043c2e0922f23aa1a4c34688e30bce08749468b3f230a2cda0f2c10f0bca18ac2e085a106461a9c275923b10da21ac8d588230b66079467685e50fee206c375864f25ee01349b54ced8b8233b47e0c21d161933b68ea868d150e4a345a14bb584760bcc3d087850e7e002c0fb41e590461bb4329845d192219c441b827d0476134c86481e493a3461459f478f809a1e3a2f3c5e7245e2a222f3ca7b230a2a0a1fac3f50bce16c2383cfc1244117062e0810f176a18cc9b985a10d4e2cec6768b8f13a229fc383899e93a34dcc59d8ced171e1a348ea93df141a043c5da85c10af2199422e86330e520eec4e8899e99db17040878bb50c661b04349918516da2e5460384cf0ca619c467688408b83043c5da863323aa1a9c34693ad16fa17044cf83bb073e48841888b04a75b4dcc59d48338b4220cc41f9186a4631b2c209865924614dce5ca86bf172e4dcc32a810f0bca1a9c91d8e8d192221b417491ab149252dc13683ab03e60aac9fe92e129220d0a9b9ca7f23aa1a3494647078cc2117438351878ca6461a9b4c65b0ba920ce379883289c7159c23293690942138ca2441e5847609f40f281f6a6d718cc339867101de52dc11d85b107ea00f491494f28dd7152cac286eaa6d311942b38498a25702948955229a452327a592c21d16494d560de944ea6a30ccc5894b19843a2c629a5c21d16013a362f2865505d632426c7ce8d1b1d4b7636392dca207440c8a55105a20a456a9a4c017160548361e2920ca6670f345844b1f963e005c5aa5311802e2c2297dc01714dd491e1fb8cd10ff2491a96ed4a1261548c62ef9348a45f554c914d1a519a1489e35f8baca41b0f2c57d51f78796583a8eac6bf0e5946e600b8b04a30f1794aa4428b8516039c143513d901248a2897c65d227a54c2884d0a72115440e8dc91f6a17b2d4458dc01716351fbe0b180ed0fdd42c65bc94a917453f061cf899e976b1afc5cb4b678d8e458496e930a96cb41240d68e36962f3f8470d82bd1f812bf622d865d236a47544074a35831e4c9c13682b0945f03ec9934a0785d20b8a41cc3f7107127461cf90bc939f1a4c346854292df18ac1fb896f19a12736275936e8207040c272496fa25e5592424d5810ce1043e08786c1172120eeab1858f212520a622482530bed1eee43586fe8f5f544c347d10319a1086e32d86c90b4613ac376862d0bc64bdc97e86ff19221ebc026821b0a9621b443582b9105e208c85888370fee206c2ea867108be55ac3dd8828821f043c5da86c11762196c36486a70d261a343478bb30a8a151c31685e3173a1bfc29c94c110d91a3e97e8bb286f74834668410f8d822a141bd8bb50d822ec40878bb286f71b041bd883b07a62eda1bdc37b07762ed436086a7176245343168bb286f74d445da86c10d4e1a541bd868f109247ec1c9870310ca42148a58bb090931a9c5b2914d0c5a2d9a347cbb50d82212450388770e6647bc7818cd10d221a3c4e789b5139a25bca5492b11396274483989be939f1b044e74a078d8e1a9c8a591210c0e47344e74849976a1a9c999914b24a221da1bdc6c117624d443638bb50d821a541bd9227109247ec1c9934b0d8e1a9c3818865210a577450948498d82)) (q (ReplayFast.packedGroup 6 0x3f0404280cd01e603dc2128c991a0233fc0ad93ca9f8305ac1128cf90c46186417481c305c207340a68147005243346608235009a00ec2d38fc11932056c9734fc182d6089467c86230c320ba40e182e1039a051c01480d3029a43346608235009a00ec34b8fc11a06441c0af84bb0e7610f46804fc18c3218842cb8fc0a19b1a5c06d80ef01d6034c6808c990976165c88341c3844a33e486680db01ce03ac0708c2f1932311404981c301a143366608235219a089467c8cc1009a00ec2d3918325cf1cec21691f5282634228c1c16b02b64f4464c50cd82d6020c1ba479fa826315217bc25525cd08960b58cc1044a0aec9f28ccc844b33043cf8225199a08d48668d0101de0bdc869c5a70cde17b468450cd998208946668235009a00ec8668d0923ea434c39d80eb06d9434e0ad836d8b363262112c3bb0d2e1864112872926a1089612a83bb02d63304026878d007621748c18d0906da50bc11c8d0302be1cec06d90d31a024754183936b246e33fc2e9822507822d0a9b5c6230b52111400d84252926051a869c0ed01d2038c64c8c2f188a0704869536784724f3468452138a2e16a428f85231a06484c67f5359a6b231149b1c0f5059f0b3ca0750dfa1be32629acc1b51a0d4d1602682390e754b5e9e68d090dc616646815205809a32c496b81e324094d062ef8d08a307169c21691f5230634228fac42d23ea10d4298c53119fd4c163508691217e0d1c982530781264df205ac09301694bbe85f90b119d609ec0cd80a8a58b0f0453a4c4381be03ac62152a780a20154173529d8ce644a43f3527780a249da944c249045549de02185ab0b52026c0888034a4970e1c1da52478b56526291ec1c924e533660e481468f97336464681990f96271c62e50c9a1922f02918c5a72711489e9138c9aa45748ac220843f1a2d48ae9778d268917169c2d4848aa44f32242e98ca8a44311d4204521d81124e628fac43b0882340a8efc5ab2705475612a94d0a34f4ea462951a582fa0604899518d96920ef4589517384ae1fd2858c5a70b5642c2616cc2d19d611e467751539842322c1408c86a28b0af46444a3188ba28c2298c5a90a62109a89ac16903bd32d61958cb4a243342c67f847918611f1e04287c6a21f193c3588c90a1af092418450c9951a0bac52b50bf8b4e16ac14b90b1849e0842846cca9231a322a65bccb70b5e341283fc6210b4e184c2d4844b093e1022093c00d024d035e25280d6a0db045c9eb4fc18a6213027dbc4530fe909e608795c904f13c7e22d845d16d5383e8b9913519e1338e54182eb1499300e308946e91070e8c1d3888297eb18e435485e326be476a5edca43014e26525e7c68d0d26274a576d0771c6e12ac836490b89b2130a452c6a925f9207636d84f713a51c8623587208f67197467147b1808a2292060c0c1168a1ec440e8bc1030a1eca40ecbc1103a160c4858bbe95c7190c10194a4921713dc953481d830a285a3d8cb4501822f0440e87b11215274e02980570a851ec6a548b0f079a2f6c57689d317ea2f3c3d88ae297eb2bb431c91db229a21ac601964715ed2f6e1e694a90d522fd45ed914d0c6649bc5eb83ab2c3d274ea5489b70c7245344e94bf5879a18e48a68bb89217242c50b4825861a0d8c9a1481d921603045e087b39742160450b45d996ee33445ca44fd8c9245a2244d2ab07b503062ec80c107aa2d12060cb450bb2030450b872b09fa11ac3318b0f07a61be41c7854109121a3434c86c50d2e46143138629177e0e341c38b0f0dda2e8454489a9172a2ee45bb813709d2168c10f881d104a2ecc56e9117258a2fd2244c189030e0e341c3866307a60eec5df8e0f1742249449089a9172a04dc3d98f0115ba0e9c2448a529c1f06240c3838d08d61be42af858f270e0144a07807922ea44cc31486a50d4e043c37f886b0f5626a456e9627172913f633183d309ee1b6c84d858d0b1e061c29e951d270d03063e980c1142d122689986f9021e1a9427e9359006903062ec8b87161e0f4c2bf8ba1124a248454486db018226a41c3838d030e06248fc91330912043c56e836f074a0d8c70745d992163c7c92e864d2516560ca54858d2aea10345ca87d317722ddc54486c919a221b441785d9043e2c3a78fcf1f142e15fc5d04f1f970e45fc2c68593161e150450b8b951742151c09b8ecf03623c1a485c1851689241e483890b011912e622284b909ca12dc3134e938c8e1c4a6c6c39b24951f7610c95e2882f40cc749850b2071031e037873f0fba1d4c06384168f7b197c3de48618da22182676c63b074e1c0260bc45d0176469c25a4c15832e36325fad3632662431c76e47218cc6132a1c2c57309e2218494e838510ee181e303872097bb2194404950c979b13c48b74bc988c2562a36ac445084d1b0636a86c088e3043c37c862108e256425bcc4e90da21a2a596c4eb245528c62bc855a93a303d418349278b4218cc8a291b690eb2194382485fa17e0e0a3fac5a70be51ade66891a50d6d1ef63de87f50cfa4c1a3fad1210cee1ef23f3c62d0e011f6e36993448f77094c108479b821e0d2c1a3825124c51b0632c910e8d7f13c42b986d12119170622e94868a9718e490e452587923eda280c3ab062e4a2462891f489131be4aaf43f399e21f9c25a43658136073a18ac10f008a010c1a44313821e) (ReplayFast.packedGroup 6 0x2240974091895a12bc68540099a0a0244004858f1a0100260048d06817f014493e4029a7f6432a009c5a90da90026076800918c604443c48d0302c600a40eb877b0f7202fc191801318a2337205fc0090262318a014c00918c6010c0d581af18ee311400ac05320d9004e0b185ab002608c411b822b1981004e0048c6302220dac3718d09248e33041ab835318ee33e40b38cd88013002467c80d7193234140148ccd01d6005466e80bf185e04340ae8d070362075c3bd87b90b1a32ac6818cc10dc6042a004c0130012035c64c819919d600a466680eb002a337405f8c2f02ba04f44108107022e341c63b81ab2426218a09ec029199a035c64c80eb002a33740ae81a50392075c63b8d070eee04249098765282104ae1a98a6e817f004c0048d05032e02462c98c988053004c004801519ba00a4617819705ed00a600a8cdd25ae004c0048c99033214546754013802a33740908241047a33349828cb080130244680801519ba05740048c77021200a4617810d024a1d7c0098787017d043600a8cdd0b4e16ac191832b065232c467582a3042900a60048c770212012c0488d01002a33740ae8121007630642d385ab01d2004c092832306560ca46589305069a4eac10a8ccd1982342462a827b03fa0d5c337889316660bd459a8477057e0ae449340138212012c680801519ba057401d85a90eb21d7c3b29163085a31542188cff084e145c09e8357248e3302004c0911a02005466e815d024200ec3508691021a04ac3af82ff00123114024873b0f0600a465883490656049400981fb13024f349a040a98b5616a402093a48053024468082ff0076043400a8cdd02ba002462280490e764644095875f00a6048430c86230b4e16ac2d48045260a33340148323024a041c0068035012a30bc054827b0f7643dc6848cc105c219bc15e8974805300540909305199a012466e815d0076169c2d5834d275608546608d0904f6221a004c053001232c4022906c801304ac3af8029199a024468082ff021a014c00a8cdd02ba00ec19581250012004c836873b00821e0c617828103ed00a6029801519ba0574090930519620cac0928107005241b217fc01519ba03b417bd2d7193104ae0488d010f0e04ac05fc0ef01c602fc6668c4519820a1612482258596451a095c03b01223404086801519ba05748b1804d1982005466e85a702560d34658832b110904ae09086a10d22431c1a4410d885a10f421885311a05042e9238d0881230db400a8cdd02ba048404880eb01ca037c6668c2f188a4c14020851500a241b49d78d0718ee484c0d584f28123005466e815d03b2005466e8c190b3e1dec3be87a3012232c408683230215043600a8cdd02424c14666824102ba00ec2d385ab0b524eac10a834d0426342413d8cc101160cfc1798cff057a109425d8c448217005466e81210b3e30640488cb1260a3334120877b0f721de43ad815d00760494095836b00120424086810b0d9a1ab439f8c77109615248fa88590dc902463bd87b90ef21e0c3ad815d007608f41959409024a0dac0048013021a042c36686ad0e7e07dc0fd87430c6e207c1fa402980f6071c0a34015802a163c6824015812233348ef8cc10076013400a8783017e08d406b8c9902b63404014822519f20a1415e8c45056e434c39f87ed039647e425284d6850b34048698029232908ce38883b6844b08d402682bb21a646520bac0f902ea55420e6d2810ea502460488c9901af164c682409181ae31140e68c2f012200543c191df198202fc0268029232200ec0ad92ef032e32c4119873f0ef607540d68cf9034a4d649058c76839b14542d585a725b232c48ef8cc1002a1e0c67581c38e9609eca3540d7802a1e0c8ef8cc1017e1d6c02881cd1962035c64c815b038601040499133020e02d4675832d033204920e1c03b23be330400a8783017e073465882330052013406b8c9902b61cfc3bd81e3185e065c0e18ceb044a09ec0fe81f706460ed41c38cf91a0e06c40ea4225996208cc07a825505fe4b4415b8cf9240a0d6417b8c76839b014412a80150b4e16ac022939b04224b6419c832304f630bc675819d0a7e054c8368c7681af06f406b41c3850a1d2a06bc17529b902fe68085a70b5603bc07180e9199a311461780b525b24c1c6758cb104f61d2a014c42d039900568ef876700763304026802918ee054c9b382250e76005426d8d00802b0054660802918ee054c9b3803b009a1d9c112873b01b604240e182b701b61d9c3eb8451088a114c6818cff1a124b5429085d3034a02fc20d80d718890056660802918ee054c9b3803b009a1d9c112873b01b6136c00a8d0089b703bc0768ccd1932095493140158ece00a41128c7719821e343eb81c308a211142298d0319fe342429090f50ba6005420c41c3998200a463b815326ce00ec0268767044a1cec08486970d421a7434881c31a064edc1f58cff09b64b541ac81a519f24d6466680eb21bd070e660802918ee054c9b3803b009a1d9c112873b038604240a9884f027a0d6467c9359199a03ac2cb8c98844b31dc2d4842d039a0894684843519fe109421384bb0a2e341c62281b5109d089612c8fb6839b169c3cf41c3a426341a014c02905ee3332014c22519f205ac660804d0076186431185a905d208d40e182e1039a05340a38029219a))) (q (q (ReplayFast.packedGroup 6 0x49c1428c3b184a04e461885d3002a307c004813918620f8493b8c1d187206ac291876f109d005607280b5015630340938c3b01be306c1428c25027230c42e980150012169c02289590b5e308a05ac0ab01da035c0c880b500a20a146778cc503c616ac2d392d91966271c0e18c6683c703b406b80090b5602ac2d392d919660bdc2d78d1f03220a1466281e300a201040499133020e018c03280db0f02059c63d8f7306ae217467042f781da16ac05585a725b2035c6598191050a33140f180510082024c899810705ee33ec19f8781070a059c63d438580c6019406d83591ee50cfe0f1806503f209ec9be42f78156035c0c880db059d035e06f80d70b1e312a06bc0d7027312ec09c40d78156124402881670082024c8998107024e0bdc63f8d290356035a17bc6970d3e059c2a180ab00a218842b28041012644cc14280db22e203540be93df26a20bdc6638d2b0ba6343a17bc5ab0156169c96c800907de2d0c17b8cb71a550bde2d38b31181630441e086d306220e1209cc5a91465049e2299172824b1e4409c40d7826a018c0338009094a12ec17b8d0f02760f843b587d9082902ae07580ed1886123c667809325da334a034d1910eb6049c05540098012525400485a70b5250b4034406f9866065c633406980de035c20d80688217169c2d58cbb25b2233a034c06f024a08e419f80d7021601a403282310b4e16ac8ef8c57184a233c9cd8211064609ec0cb848a824b0cfc037806900ca08c406b810b0b4e16ac637812527360844191833904f633dc0cc84511876122e29f941688a3035c037841b824a169c2d592d923be32ea19fc06f01ae4f9c092d1df119d01be06b8c5100de0494686810b0012135c2458d1701da349c2d385a9099231a401d833f0ef6102424a84f3186901be00485a70b52488400484d70916042c20d84d70012122c91580d7024a136c037845118a23192228c48b18a2319c2548c6c80df135c004848b2456035c09284510216058c2d385a9007601bc39f87f10ef613cc4be8009091630cc6189415187113ce085819703b1136e228810b02c60d84004848b008e169c2d49399081201dc0448495181a136c39d806f23221fc426a8d0b186613cc0cb80ab2886430c623852120da31ea26dc03b007a00e426d8c1c88a3477c228441b81b606446068093284d0496918800881af002426b85a70b52049406b841b12fa30ea20dc00909ae049406b85a70b52102424a8c350dc630aa092c6230b4e184c2d58231024a090c122823f0472332c6568cbd042242fc8774125846216ac67482370456332206bc10b0836002426b848b2456049406b810b01ca00e400485a7271214c468940d7821600240cb80d718dd04960858009024a167c0cb80d718b9167e00484d70916049408580e50072106c915923119be14c6027919e824b002409286e301ae31a2279d33518cd0496085841b0012135c245922b24621b8c68682450216065c07280390012013c19f874900721cec3ad85a70b5616a49cc8409011611d40558893001a09ec09282111969135e00493c909ad02be3a380ae89b7308c9f38c2a89af042c0e8859c898b517c179448f81d60394613447782c6055463e4451809e0134661441b82c6058467242ff8462451c467419181da4b6a085c0090322042c079921d237d089657985df0bca2bda085c10b0322164c6254191821600242d385a9187e50b49e492771952327421f8c5305fe3084074841b044a05740af8c8d03223282112c225190e0a1464481e3195208fc01e8047050a322407a80510b5616a404d906d006a31c40838bbd06b20b3c649441b85fe32a411286230b4e184c8469153055e29942ef8a6686db324c64382851912078c083809301e2314c31186a10d2231c41ac85151ee6323c1a583910eb21e04196874b024a0e6c56042ff9366125465242259952089464694950dc63282112cca9279232742d385ab04a24e6c9f3821106460ce462994951942057c6528225092a26ca112c03b191e09ec21f86230c26308415880e9033a14fc9a282251911042e004810b094a43fc9cc844b01210afe68f84ab1a2504360a984f28217042c15f810c827b186431084c6821b00249e48009027a0434004413d817a1864310813d098a344c2d382fe857f042c05e80090c3218842d3840d057e04349e484c51a3e0bfe4e085df137d0afe0858621081a186405e84cd098a26720fbc09116fd04f630c8621098e43fa085c0bd00121864310810b027a07dc04a848f098e43fc048869703ee059c34f80090c32188405e8095091e131c87f854327e6011c15f800921fe52540fd42f79a52343c2918c7e857f186431080bd098e1a5c4998c6b1a52346c63f81b5109e28843b581bf234a1d543948cfd16a634541e2935083ef00240fb907f273107de05e80090c32188424584c721fe07dc048c0911a3a12ac68841f78012525487f869f0d2e14e40fb8b7f03f734940fd851d0a3e31e20fdcd0d0a4631f20fbc169283904f60858049017a002434b86190c421a7c2d38ca718a600ec09e84c7193a43fc07184ad193643cc0fb9495194214e40af851d17ca2f9c9f98c21033a323c3888beb0c661ac491d886d235616c42ee85e1231507de09e952b2731059e0298117015104f62458ca4821b169c2d4942c8217002406bc1112732) (ReplayFast.packedGroup 6 0x23420e1c07b00fa0dd2021c07b0086011c03e85050a060dd473f4191a12e0e8c1b1830d2b5904e614081391282232c0c8886b1036007402f86a90d8e0cc40e186e88663017c02083a300fa01ec1408373032221ac09c801d0d521b1c377804711ce1eac1b1830d26860cc42858cda85030114023807d00fe043c18982810bea173a181c2f121c50a0649f88e5043a23da0c8c05f008218ec35481908273017c020863b0d5248fc02f80410c761aa409c81918e020e4c989805f0d52010431d870100f601e403e807f110504e600e805f00821b1c377886b032204e448b419190d6206c436882f003a017c8a586a90d8e1b9c429835311b104e62d18045008e176c2f185cf021e23a44a288d307462092020c8ab124209a400e805f0d52010402280470ca218b409c82af0eba0ba41c987e710da208c33985db0bca173448b41398272017c3248643122e48bc47e405f803a1b1c494833f03221bbc03d807900fa01fc18188cb120e23f4455828100be245444586df11e10c0e494833f003a4c4c1d683b1060622a219fc929067e0db446c932112410a063228041008e0a021b6c36d2626232a1b6c36d11960eb4478436d803a005c46c433f80c2245a140c4650ad612820c8c19100c2245c09c83f700fa01ec1ba807911b2087419f827b06120a041b188cb062623c2140c041008a011c7cf8d8305023f5219fc01d07ee0104022821d067e194441388ab05d209a432382ae867f23e402f88b483870d8c46c419192921ab400e86c70dde01ec0218041008e01f447581c3062623541b98191067e360c6a28c290a0e142c9ba433f9292070c189819100fa01ec1b988d50086011c1b6833f0086011c80b84790b2a40821b6c94903860c4c0c8807d00f60dcc46a836d08f2010c416858f1d010db60218047067f20b473f432f88b6202a196c363061a0cba189c31706250c0e00b88a685ef16848cd42db8c72317a16cc68d0e510b56316870485a73c9c1968f4e859f3cbc7c685af1ef90b2e9cb8558850b05847414275819e519ca4941ed8db64bfa00ec01d03c704e4478821d11b1070e475821d11f504e603d807900fa01fc483401d80f601e403e807f120e04e400e86b3292e243c490854725fa246a00ec1390cca0f4c139807b00f201f403f9159003a0b7c494807900fa0ebc184405f875e017a0c8c8eb06c6235209cc33311d9049e212854282271acc94840f586f642ca066c62d2299018635e931880bf09a4323875c80bb015402886250c3a0b9a02dc05b113e15f444d405b8b02160c4994007809a01243d28ee51bba0334003805d1aba018402d864121ee017c76c8f2301ea3bc414088b7116204e42d78f19091a3c3a07ac0f50605016e0248ddd0f4a016c78c80f7024d016e02d8f230272044a02dc05b00c201746ae8007019a01246ee804d1dca09342dc85bb1e1e3b6423c88af05024b3c778411380c201746ae88b71262029c448405b80c201746ae804d1dca1e9487b805f1db23c8c09c895b126216bc02d83e31e1d018602e8d5d019a013477287a50c92190c02f8f2300c2111402d8f19027224c2030c0cd0c8619240248ddd0f4a0f8c78780611e3203dc08940618f4a013477280cd0c86017c791864900ba357409c84791261017600380cd009237740268ee50f4a4f8c25d8f1900ba192415386431db2017c79181390322256a02fc24d089217c202ec049281a377202dc44508863c6423c8f0e800f01246ee804d1dca0b2c0668617218e070c00382ab01e2024c4344059898a075a003c1c3019a0aa46ae86470c86192413d804d1dca431c76c80491bba0b2c77882b700b2001c02d805d00c2017c46d8923176a4d3448c891d125623fc36b854b26c244da0e1c04d1dca431c76c80491bba0b2c77881c3050250346ae41c3809237740268ee505b2033430887a5116622dc0e188b90e521b6c87085e31e45070e026804f1c1d06462d78f0f08860f8a066c0491bba013477287a5190632040c8808503860b5416d80cd2392189a0e1c191010601341168ee4827304e43378ef083231e940268ee50322320c0248ddd038632040f682d283870354016802b2af610920c8c0491bba013477287a51906320416a82cb05b609d41698ef10c4e034ca038f2303221e9422b893921060124026804f2b3a25744af865907e506463378f190b1e3c8209cc04d1dca01246ee82cb04922742093c445022712ec27240d7857a0bca05fc66f087e465205aca8d01570f1c53a4067a58e043c08940658dea1bec1da40638dae1d1200ac0150b36019c031800907de188430984991366346c0718c4a80c7164c00ac067002a018c03280db0b4e16ac05a8c9d01c603bc61f8c8b015649dc96c82cf06d902d6033801509223292055c0410b5616a405f40678156005403380b50b2e162c65240b581d200542cc8c9c80cf1a5c34f853d0156005405a80d7024e04e40338c710b2231fa09ccca10b22348a093c00907de1884309858f0941019e07380dd002a018c03380090b4e166c61f8c8b1936049c14283e10a42489c20c8bd318161f541fb88010a99035e05a80ab01ba03a400a86190c42327462381bd0982036c8f240b58156037407480090b52004ca158c7b188e345c68f8d1d0a3e49dc5fb8c66815700546108593186d005603380e501be02ac05a8c0d1836)) (q (ReplayFast.packedGroup 6 0x29c3b847a3814e048c6a7477d8d760c3c5bc425984a609641a44769a27a219213fc27f064e28f232bc6570ca249e2107c339041d16c6135945087eb095412882aa84fb179431586ab0b42230445e87690ca61cac54686ef0d8e0fd4541845d211615dc43d8b67257e46ac411883702ca16c42d995b7006e10e411d827d09a64e821faca7f0e562a343b4954714f652a4540854707e91da63b4872b15191da653e87691506179453f877d15021e8ca7d8a7a8f471b1c2d6856d0e92136445583ef2712178426185452b26070429d47698d8e1e9c53f8a810a8e178498a83ef0e9229ea300c6050c0257a2340d20d258a29ba33bcb7705d629ea092c57b0ab1030e33b86810f4502fe8be86d6801f090c05f400d846a1da43a980c3001a003c0924689895a0322341c24f06890b2e43e87c506fe1a2416546078d120dfa165c2cb07021a0c30348ab8e924e2425048a982ca500a453c45b26e2476a449c72b1431224617594f891031bc48bb47f98d6622043fc9632911702540c5488988961392443c2670b39120631e848088fb00e401f84590c5e133c23e488583b60774046488381020d3a440c4eb2ad51e2e3688b68891700f4026878b091521c6116822f011600cc212401d803a41b2433c01d234911c600e8470855b00741564863803a590a42ec01d2139214e00e8866908f00748564833803a4302418c01d299920b600e9458904f0074a2b4825803a42d2410c01d2739201600e939e9003007497247f1803a473a3f7c01d22e91f6600e914e8faf007489f4467803a119a3eac01d21cd1f3600e90b8806b007401a408d803a02323dec65f0ef11ee66be8ff508f23fb2239c0a308e51eb642a85b98b72215a3d2c6f70f991e8e8ec85588f3f19941144791887a1fba3c7c6f1165901a6072806884f30c5c13c478d8ae2305a3c3c6a91d191e0601e878e8c6b18d4ac6477f8c56461a3bec6510f591de636888468edf1acc4e64767938a00221d1c4cf07451d7e37d919c81570f3c055475d8d5a49d2286c6350a191d6635492f68e971acc92845b58c6a16d229fc6ab0a7d1d262b694fc8e8f194495945f981ba17e23a2c10f24c11d0e0879240868b043c1a2434b821e0d2a1a3c10f068d1b0e08786c2800f012c0034739837a4de2380c15b0efd1b7e08788308daf1bcca4746d5821e4292347c6f11ecd18de321953e8c1f1abca5145fd821e4cc22f8c6bb2575178635591fe8b7b1bc436f45b98d5e4cda2cfc6af253d165e35593288ad71be4813454d8d8e52b229fc6c7295d14c601f921a8a0f18bcab241d5a6fe465c0ea450584824fb2008c1b502a60424291801127b9105620a83a7074a28f2281c39f25f113ce1d7939489b706b40d98ecc81af08d48fe80d689af35a47c484791efd13161d6939489771b1c9a995dc89633c542558f18894313648f184c328ee325a24ac11726ba483a248c3b707720e241a4c10f06911056966897880231d543ec80c500221052247c5af0a162baa245c23b057650ea0eac1af03a9114601c80dd0e61110e04285bc8837033c33383d12429106621b843f20a1019e0b9806687eb15f45b343f3941e285c5048459099e0fcc50d932d14290fce50b862f099e194c1f988230ce2178c50a43f3942e18bc436872b14320f8e35486fe87c313c42b8936e8747116432984b0870b0b0415e8fc686f738246ff82bb1c450dce016803103250db60ac815720490da60e4920a869f0254a849326867f056409d43318f8a45f439b88710aba17f438241e98c8e0aac15881e904250c561aa8cb88627410c6cf84792081078e35991f129b1007600e81e2861720148bc9088860721b4382401d86260072145ce0d1fd20b0c7d940418c4a127200ec9210082232c00e88bf0d6a23641b1951912350a060d681b31d8104e6357951880ff0cac792407d89e21572020c041125101e627482f680c318ac419405f8de2183a020c0410e5624b2022ce711aea065c7a140418d8e04e443d8823003a01e403e83070082018402f865f008a248448b862b0bca19cc17588ab00fe54bc89c88cb11e20e4c0e141398272017a0e1c30f26110106020892880ff007403c807d07620c1ca97404180fe070c35386b30d62010449f41c380be23648fb892080ff017c03f892103860a0446e95bb19a10a06354960f1241070e35489210ca24ddc4704191824654ea03dc3c500f504e68a888d880ff0f2c46c407b84c21ef202fc01d117d011e347908680870fdc7554041808a011c32085d0806f1944339401d803a017c3548041027200dc470801711ea0c4c4669097074607d41b1830d23d900de09c805f008218ec00e86a90d8e0adc01b8043110201ec46b839d23de21b443591ab0f32206c1fa807f11d219442f2930b0dce32440b2830280ff0fd440d825f0d8e1bbc18781f5238a0da439c828b231d01ee02181390082017c18988c9212e21b48d590d911cd010e020805f00f601e403e807f0086220c021831300be01041d3801d002e2222021c01d0dde017c3638139002e46dc436886b2356010c0e1873903220c4c47c419180be007436381390b421bbc02081911195070e1b0813900be007437786c7008216840c886a906160d3c18a948d11a5010e09c805f003a46dc435881b0dde1b1c02085a103221aa490486e90086466418581c3062a) (ReplayFast.packedGroup 6 0xe1cafc4cb78c26188c1584cb59f2a36dc0cd903c99673e5481e81991d7932c67a0866f1ec532b630a926899571844aef4ca59956329472f4cab9d92066c0cc8d4e994b34846b44c1d87aa073a5eacf6b1cc606746b649bf8bca178c5ea4153937e054a245c36b12723de47998f4d1e7a122c7bc8c1d1da927f633789fc993b111c2144291852249624fecc230bc627f264cc6652c19127e324849e9927065c69e4c918c220aba643d0dd039d320e31586ab269e4c2a640c27d150931fe1e391a8918329048c48a428d9f23047d343599de640041ac8fb4854f0a9ca1f45dd8c2a55f22e9cb430bba2d0221ac43b086a413a063cc69153a3e343678f551f0637bc63c89391e7200ec0ae84350ba6031a193cff31ffd0b4e1698e4f1ca60c9c72a4c7d82da437263acc751cb501fe728807f1e7d31e67c58def095e3e0a63bc1b1035e388252dc62d0c62296a635c62d26be31aa63acf5506563cba635c6b50fcd31a6027804d009237f2632c24f297a0c02621c03b007e00e46a54bf7a8521d345fb49d193a2310a631c5e90832419c2179056925b013c496415382a638f40ab8e5295eb179457a4c5f9252317471d4c4b8bda312a62ec1b103563c3262bc231045a0daa62ac4272491312e60685eb1fb6302e6068c0a97a72f4c6bb4c458bda42324e8c0eb13a1310e4e880ef01ce359a61bc03b007a00e46a041959e863d2c0db8ec0805b00b40ca4c33871a1a92618c9df05d62762617c4c3088e11a2615cde518e930a604d84c6984f184492e4959938225625dac32b176930966fb8c251da914c62988e78984b06cc7bc44198862106257bcaf7047a09147d44c239846403c78283571f89308e6118ef706a63b82611c35506b23ee260fc35506b23eea60ec35506b23cd24e6c9cd1bdd24ae01d803f1d49024e078809312564c3a60dcf490cde3e52596c04b165930662fa85ed04a6566a234c663098e130c234842696f300fc0768b789663012c5984c17895e406260ac0eb01da3fe24afc0eb12bd2da63329202953b2da472d42c985920c0249cc93912bd26fe0ad89be93832a744e081af1de1304611d82411e4d24e60778938981b090c11d824117d63e8a5e9cda90cde3692532cbd314c9302e5f58bbc97ef16ac3524beb84624e3c1b54bd3886e10fc7f74bbd847a09147ce4b79886e467a5b4ce510cde398a59acf3f0cde3d72599c4510e9e4c5a598c04f009a3b7a596c04d0092373257bcfa1047e40aa533c04b14cd015602a824901192bce2668f81087e10c485d8f8685a70b4c194832b1e512bae0248dda95833bac23c8eec85030a0454ec9c11b9d09c630b827104d2474a533c0491b950a16470828485370a6cac4415382ba056c0a98ec294cb3fe421d8fea85af439416b83d893af03740748e0693a3274407280ed1af127466b080e91e8d037e06f89d713a127164e28dee93af03a40718d3093a3359c06e8dee81bf039407680df1a7107fe0ff8348939b3b340da8f8a938b136c7b849c1834e06ac70549bf82c20554720497d87ae073a4bac05101e202324afd2f525e6381a4aeca010782286a4adc24f04aa0d224accde31d8206d47a542818502069c77443f387e6282a4a4c5e51425251631686a92539096612c85f4928319dc522493f9cb639140d38dc4915b230c17588ac923f056c48f493981c237ba498c931148a133c523493185d619dc2678a7c8a6303ac7268e691d563abc0aa823b0a6124b60248dd692574f7c06a4929835e069c7914927835e069c7254921834e357248fc15f02a63b3a48ec15502c6391a48dc5e3123d246615d82c11b75245e0e48540922b1a04546476d8c26188424e436b86d61db412182351f791db61b58fab04723f6a1b5c237048a09047d9431582a60d5418a876d06d5243e35e863f29a647a246cc8d913050ae615c9516920f133c47a48ff8b46178c3d6400d857a0032008c4af002123f669a8d2f1a6e34fc99f8d3a838b0714960427f9d023a3c733827f1ce5198600b89d68c7718ec12e86ed08ba198447e8837101e21b48b7867b24f523f6342867926dd23ee10f875891f317b422490ff26f523de2789201017523d643d847b8c5e208c3f1847b22be19c2478c6bb255d23b6233912491d74db433186972291156627885750ab123a613488e78b4e190c31347dba156421418883c10fb50cde087833691cb093c14b830891c3057c0b181651ca503165078a1b0ae62842000c04b05ca0314000873091bb0424a0848db821e493a46cc363161d235e7d2901106563a720f7c1ef04551b3e6f78f39057a3d1a335c6d30d9e1b445944289814e18c412f845b2a26203c40987e30f3245f423f82890cd61b5a126c055049a0232031c30d00c514160b0850485970e5ca3c82ca91ab1954329864f1539234e0ce819b1cc1234626f84dd011922fe30a861100a2015c26548af915e35947af819d1cad22be45f8199115d233e6cb8e95032e3da2466c0cf2721017e1cd805e9197185c30892a6919300fc01e80391add006e86281f08033006400d819280bf097c31e805e91833a84195901483870e5c0e148bf982a3a2a45cc319042122de27b87a4916b09841e28380916711bc23845198d96444c40d92970baa146437248b18d56206440d85b30dce07cc1b08344915f395c0cd8d488f8b06746b147718246))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd22402d1c113fa19bc634893e8fa332641a447a19d7a065c6db47018ac63d22336ccd917a917360258f128ad73f8c7a081ab1dcd01a603487d0866f26ac4ce89a1066e269a140cc5f1849065614081948acb324c6e345639afa065c73a4487890e0d1a245ccb11ed5121e45c8342889b066c6be43e7870e0eda1f2c5cf0c950a9e1aa8b00853b25ac175897083cb0b0c7d7406d8f121634245806d0cc6478c85d84fc82f3179c5cb406d99f601b2058c6f7286655341ea818c80db33ac036829d091633e42c680b10e4e0a9c392872b0b2a343c0bc86c303c90a9e324828f221a45641eb818f08ca15aa0f2c6490dee4fd4a1981e50ea2330467083e7230905e624580b10e4e0a7437b85a702f251f414784972ae105e614e80b100da1c94049858d0b2a31f42cc85450e560b6460d8cb3054e0f540bc89c10cde0f92153c5e304c502c6245829d19f2343c0368ceb0e5616642c686f70a8a02c48868665090d02c639585990b2a163437b854527ea02c43468723054d02c605886f70e52187c30e9463198211342e382032866218a2a9c6a907c1121e394868d054f0a9c57a8cb305b10a9e9c68487263d079632482a703ca48cc233444d998211342038033296a331c1b9449f905a0d1a0f2c2130e9a0a9c019802f03ca1a92131c2631725122e67f9327053911be36586c9173d111e3a884c687cb41dc0d58f16853b01b42a2858d0b2a1664395829d094611342a98173194a0b6219bc6a924310b664d588a5134d0a76036872b053a05cc2a984550b321634963927115ea32d40b6429d80da1cac2cc858d194a0a569e0816d9336267c4d580f5134100361ab800c80db33ec03685a70b1a2bd469540c7994e323464d8c711912489c2918357165101b63958cff0f1201b414a82a9264e05b463e8cfb018d05b639387252496043c65c40c799d633fc3c4806d264e11d4151829d19f216642ca858d0dee15140b693012a6e2da464e822d018e1cac0bc89c118be19b457a866f21d2308c63b8b5f181905e650a88a51125031e598836b02a62a74063893900762bcc39f848b0fda19bc26a8f4b09523d120b6c5990f12054c67f806d264e0aa414a82a3053a16542c6827b0dee073c6868627092e11842318e652ae24f8ca0c8af5056e318c60d8c151f5240ac7fe8bb51d7901b667d858d0b2a166467f8d0f19f205e4251844d1eda1924402855302da01b414b849f08c6101c64b872b24e20b64874406d8946127c23184070c92548ca6d8f6d0dee0abc03685c70406119ca198725193208b4a4480d5052225c460d8961070a0a02148c72f2382306c0d88ccb13e505e667d8178851b012c49641799a1e33fc39585990b2a163437b8179052e0a7c1468cbb0cca516c3138c7d19d60a4415285cd066e0f94237846b0ac6479457a83f318be1c94238924a87cb063c1c38af50e02317484043378b32163457a8f94854b1134a3042918e5606949ef897d019e341434683e521d22bd43808f9482f333e467f872b0b3216542c68d0319ca2be40bc8089088e0cdc92491e505220a942b28ceb19211e7e0d58e3a854b529c0c7838716d208a43d0429199fe33940bc84470b2a0cdc92491e501122be4681859919f2163437b82a505221e7c3938c1b0f422d7c2e48af51a251e8613d818f07560ddc0a987a082f3339457c8d0319fe1cac2cc85950b1a154c0bc833719de32442b2913b031e306c1368387055e190c2138af524921c048f28c5e99231a8c34c834924960ed4394826d192133be0bc833702a233946818cf919fe16642ca858d04f61bdc148879f0cca1c9c331920f193a1e863d08cee866f339457c8d0319f233fc39586f70bba341c3618d091a2211ac2b191e5066e2bd43928d1398be0fca688d4a7031e0eac1094d098b3216542c68c1a99cb33fc2cc8d1319ca16342ca85991a1e340c68481a50e561bdc1488ceb1a0a3442689c58d0b2a16646878d031a12069467f872b0dee05e40b68d051a1a0a44688cc1b1a221c02681c44d1a0605b42a94cf9811633e2688cd110c862bd2688c5cd15e9343e03b80730aa5343633287270cc65222682c185108e34141da8319069134260d2872b0bba341460d870115ea341e30e861524e2172416cd24b05b11c066db90792102417c3808ebc9a0b061442382010769340e2cc859519fe16342269455284248b420194610aca44ec924856524e2190c395924b06e64574a444d01809e012c7654cff810a02042a94cfd86d62cc439f4bd3807e00e45e94cfb88aa17d467cc0870aa533be4cf89a1134e41cc4ce4ceb82f25394a174cbb8ec23cdc2a943e7889a0f9ca204cb98dee1ca4313846519711e8639791c1197647041b58c4313a21e8221ac43520f11e7e0f3879e981b2c145818b090ede2c42605c29f23652fde6058c0d1f3608fc7ed4337866e2fda60dcc1b1f11339633287270cc64374a4442bf857e313a670d0eb2a99337e72d819d1acd33764b08cdb94020e7c50c4cd99aa636640cb8e9699a706640cd8d4c95ff0e5c1d28afe999f184430f8619066e0aba666d3cf12f1332e60f81159ab6065c72440af815e04521c2c38506f5331e87d821298d306b464947a198d243c47a4873f0f420bcc15d82c11bc133161cb83a5168d330e0cb8daa998302c40599446997706c41f942b38c26188c1594cb9a866) (ReplayFast.packedGroup 6 0x6646a84b3380922cca006c0e100190b0e16082c31f61089e11382dc847f091418a423b977a08fc7d1823b1fb534ce37c86150c3a119404b4d2f8a3e14747654d29923a247c72e4d278892433c126423f848608fa3b6c00907de1db2162caf5058a2eca692c03b0072351a1fac6a121620d2a016c745005a127a19ec3f505560cf41bb4d2388965182055c0ab0d02286a690c4c128e6130a566c441087a41e253cc15902be390a4eac04f009237b2493c9271b9124866b589211a7d069e7128f0b034e3dda4b4c51f02124f1236fc5e50dbd0b96321896882ab102c204808b2801000e0ac815480030b9400087310ea6000c978415582ca3b0a072c16102aa3be2057c0e5015d266681490810dc641ea1cccacd130627541cc899881fb03f49934a6b8bc62d0a0abc1571d9d25de4bb8a6b14f1347622d8f509a37029c602c1371ab52d8e52783f7148928f632895fe872b4b4c1ca8a3c965f0e5c568407996da01e45b946eb8dd62e32496c415135629541d08ade873b0e744968a43074e2d1a1cec99512d60e744d5426b84d600d24c8c017043a301218ccb2f23122d8a0ffc31903fd045608a8ed08cc3266433089909a2b47042b282c31a11344e587836315b915962b28df29a2327cc8c48a009a1b4d449888b3e9a1335c473681971e752fde121823b046a3e6248cc9191cd60af46e045138a262fda471c8e31729043677d810d1d09341e5a18b4715f629d49328b409a0b3c640d49044886b10d47a480e71ad110d607580e51af9106620c84349a072d148c48b0e99f72c0c1b18ad099df2e545d983f716ed33ae028805709850b6e16d887699cb0e1c0e7485b87822c0a381d1430e062194404908510b533865a283c515113366015961a8be30c342f84ccf895212ac70b4ccb895a12a46f64cc79c3a2d9479081a71c6d30263168c0905a90b2618082c9215d330e04385f4922b1a048c6891495832b046aa423f847e09141b5834d1f3532ee23092489973045c95e41d581da0752658cdd31d890a160ad82848d131bc4acb45fb877e17ea071c0e30d112246318889088a301242284bbd84822ef248ec15b1239083e128820e892b071c24a401d80a2007264ec62f265d2bf63778afc993705648bd40d7809a035a2ffc6ab0bfd003e077800e97eb193c5fa43c3878638740d881ab1e112d960d581af1bb50f0e5b28f92816b0a8c0f840ab816a02ac1e18b4899273f9c7028f429923073ca6b8117006932361d8940c8b9b013c2e6498fa45a50842a1447180ae14bc2384757870e263a064c0e101920bce3ab82f299130b0c09548058dea0ebc4024bf7898604f48d74805900a064a5f5cbeb17ed31a637d928698c71bec1c488670d49317e00193bc98bb0d541a98ee2848f0dac1238bbc987f0254a2483af032530be2309446985318940f887d8984712a42568dc298374cac2d94c11a0ee36d423c905c847b3044792823d1e7d01fe7608f3f1ca23d0c03f8314982b330c7564c0da61e0ea44d9940d08c24aaa5ead123224e00da27ec9b309fa50325dacdad0cde36da5bccf971e9619bc7c54b5f96be03b40758ff696bf3d2c0778f8a966b2cd47aa42fd935a268c2b989a085f70bf417d808c966339dc75f866f1d652ca67f1903f0cde40da57cc15b1d092bce7c48eb1032e36b24fec62b0c62293a4ebc487042d273607b920e938311549bd85ec92bf257c831498f876e0ed4151834892d3080c2e847a18f423e521f3c3e72a29259e452826292cb039c4eb40119ef600420f1c45b03c5258e3978e1d03560452008cf4b1e8a378c72880111d81257e2578e309273133c4ce48b9927e27340cb88b8925b0e6c1cf8a549253133c83c48b99ab2069c69c48938012467c5bc842f1a1507ae30f8611055e333c0f5488f81d203bc0718d3290c70c7401a480583fa50ca236c46d1ee11e7e8a28c3e870b1924158437b92be24e219bc32b06290a067fa828101c238c216cd01520620ca4750428191723fd20f2c38506f607947f2406d8f1216542c682d9050201b419b809b031e062c08f9092866f198c9c3818e80db01b467f82d919f20c243958ceb0f3e483c1e9833722b11e7e61782808ac7529c8dd818d0fb230a2236cd9d032e3a6a16cc7890b1a165416c8281039630ba16cc06d050211b4395859918fa15140e78cfb19f233fc67580cf0b2a0c241168c1b05b204542b191c1183e47444528b0c889b3f842268f488bd317a44498d43033639ba2f4cf411ac20674728446da9c602e6a068663098e37a423680b885031e2463e828087e72b1c569821d15850f9e494879f1bbd0a060368cff19f20c2439585990b1a1514a248cfb0502026c8f280d5039633ac4318337876e12441398c98852352d489d4281866e01b467f944919f20c242cc85950b1a0f9c391872519d6480c1168281052224b2140c9590502306c33785e3100a308c4c743e780da33fca24872b0b3216542c6854507e6325c1f3872887e70cdc0368cff289233e418485990b2a16342a28ceb07e61cac2f483e787ce218a2f4c9591ba209040a989d116d20a041168b2d183617a42f18805111e467a19bc06d19fe51242cc858d0e56073c1f38ca50a8a0cda496c96912ce2594839896291733c5c8108fcd1c6200360ab800c9127065c0cc8d728083185c0204863994a0cda0f7d0c703de)) (q (ReplayFast.packedGroup 6 0x208c16d830f00f21af4580862f08b2133c2028c9d096656dc12180e105e617e203cc0790efe2c2a208d2172ad10f5e5cd845d0aee1944525916110f621dc3df86d686ff15f4898887722822f34686430b8ca22c7c2788573236221dc8a087bf0aae2b44306924c85b7005c56140bf899e11ea030c0bf00c22a3453e865d061501860308bc1017e01845c383c50d8e56f443b9141172a54c45d541c38d8e16f205fc061178215a416d8397064a043c56e40618e8e01841bf80bf151a1d1c18540bf838602fc1c983972606043c57040bf8ada02fa0e1c3c507ae070c3bc8d3f07260e5c981810f15a9070e32281c307260e5c981810f15ad070e1e282610e361fcc42b86c703862e6c56b90b3021e565495143d79a7e0e4c1cb9303021e2b4a1bfc06106fe0f5c5518ab1152a2adc55584cf0d962ffc2b886ad0a8e1f7c2de921f22ae28ec53695a715790f5e3a383d7082213b4a89873710fa146c2bb91608a3757ec54c44ed955a2a6caa3857d08b2133c3d988f51565104654b8aa7154a1164405437f8e8e1bcc13084110e7a18bc5c58baf17320dfc22c84cf2a6211ec407441184c21d1c1e284110c5e146c29483c5170213b49c98459120d146e31783c50d8e2df489184590a3514a6a9e86790d1d13b631783c509da11649c9851b878a21ec43b931d0f7e1a1c86a44edab8a2fba208c3c516da2dc45b58b6f09d61e2a1ebca932bfe2a42030c06126a10dfe5bd8b8b17322edc26785a1107101863a380612c420e4c69f92fa80c315a4030837f14f629f4540827d08b2133c89888f5150901862b48393072e01849ca810f15b22b4c567954715a10dfe1eb84bf06fd0f5e1e2826107ae1b1c0e18d65159d0f5e5688b7f0efa2df21bfc8b50f861e641bf851b149655fc5b7437f96d655fc523432587260e6c7498a5285b733843638d37151102fe5c58ba5175e0b6c22e80bb097e203c40980bf14ad0c2e5418a7d1ae62a0216dcba5175e2b84365832480c30e4c1cd93951d2629145238a3900c2293a132c67909d908fe64b84a32176478a009c01302f10886a1584c280270884009823f168a10445a1423f8dd60b6c33191e3081a54dc26c9503073e0694471806d061609945828b0914de13a411f430b8ace533a16dc39f06160f5c9ef86990d8a20ec16d430b873e0c2c1cf88e304ca238c582854712cd0cc69a58b6c85b70b6c3548ba106622e7a16dd3df0d8a0f5c16d43318baa1f9a16dc39f05b642244368865105e20246a18bab04ea2ea2185cb0715020c2c5b742db8d961aa41cf8b7716022dc43f383111a9108fe130854706fe1b2c1cf868525721d2c43587fd10b21fdc29494eb216608fca9d401380262f040098b4900262e943168b130db20c445cc86b30661004e0098b451ada2e8203dc1170325004e1108013167a18b403d82db10ee1ccc403407b8da201ec33395030df211ac305839d16762cdc474922f1681182e3c69563099a3cac20686510c5a1f9cadc886d077620bc411867505d2570c10c8cf1168501ee340912310ee1ccc3c696328027194403d839f002635ac5c640138c5a1b443058f2b2ac6004c41b839f0d6621d43ed8b04906f182cab184cd1e56015c1cf86512b720eec60482e9119a335c2c788468c171a0453b42db8ca2182a03dc07b073e35a4316839f0e0901ee368807b2bfe540c1e082da88232cf42088b3a900f1bfc3c6c6b31675182e8d88b3e8bab21b441782758c9e178c2eb85d50432103413a437f8d521b2c1878d4924d501ee1cf807b15122eac6708861116901ee1cf862d0ca201ecaff8a8286630e7c69e860b10bd0b6e1cf82db175e2dec27888a7066219f41bf42db873e359c5d58b7105b6448a342c39f09e20cc41c0467f8826168c278916f0f1a354440780bd04b620bc6a082e687830f0458444ed8d0a19fc34384ed0ab91e4e00b8b068e7b2c645e846e5a22a4ae228dc3c5194d129e5928be0844305e42538b3d17420e7c5cf864f173e2dfc48689110441129e2538b4516722d0c8398b3a89a7146c5d444a791c6134c1cf821d0dca129a132c21d04c9134e1cf8b0309a62c32372cb9309a71aa428d93610fcd129e5c28b7d0823151c4524265900e29fa110c5a30dda18b435485e30d921f9c4a2886d10d620bc411881b0bae175433895690dca08d420884d3094e059439e88370e821e4c1308265043a08826b9d5fd017535c685391609adf57fc5c04d6d961e2e541e090a89ad71accb278b069ad321943ed8b069acf1b442b9926c900f18b435488069acb18bc9864a77873e18b4891807b10ee1ccc53b4d4990ca202443586ed09e2550a192c4f10ae235245e642f790361abc31585e5064a0bda3fdc7fb2a2d358e28f851d1e25181e30395589aa713c42b88d5322dd3586b0387fb11211466ab483510a31357623592489ab30d443734d55878a34da6a9c7372bad354622e910b0175353e6da87111b2d353632f832e8f1f21e443b927f0f1d352e35a86be9a930c3c35784ed8de613b26a1c4f12a19350610c86c09a7f0f14afa88b49a7b1bb435984e922ca3c0a69acc151f091b7636e83ea99eb1aa427888a6808342ec0204c6d819e31b2653cd3519e931b633382fb252930e66538c6d032e30e269dcdaf1d66065c7c548d38e5e1c44467c8d3119d34deade8d35a12a22d2469c8d31ad6) (ReplayFast.packedGroup 6 0xc9418183e105732e845bf86a92c6621b4411862d15022e7c3ac82b90d110f86278831907c202ec39b886f24d62b721f0c6ed17e62b9c2d1926b10d6167c59043198c5a1aa41f0862d0d521bfc436882f14fa2e14b038b02860706145cd8303030a2eac0c283d5246e0dfc18c865319c625142f18ba886ff0e9c5264303830a2e040c2837f175618b4181882f09a50f5e3549632878b0e941d38a3e874344242e04383874a2b521bec4130fd220bc25a87dd0d810c961be832507050e062b886f10cb219fa192c37d00260c941c08b8b174a02ec39b886f24762edc28092cb14ad0e061be8013064a0e841e28a4716fe0e9c1c043c588ba1c0c32e83a71016292a1d0d23707760f441cd857722aa1c7a1cdcb7f0f7a29f21bec01306fa004c1cd8185175d0e6e009839b06320e840c28b9a874344c443b8733030a293495b8b8e87370c940098185246e0eec2808b9b17022e9c368857d0c661ac49424381a59213c436885730ed10c960098381064a0e0e5e18ba3169e2e221c0c013064a0e041d28ad115c22b548a186be8703004c192838117162b846a98ba487031c0c5688d4b16fd0c96192837d06ff0e940c28ad6864b0c941bec18517590c960c28319175e0614372913117350c660c28b80862b2bbc1d08a60840742640998081291106462f1860e830726cc99380bf8102321a009c0130e56026605f8b3d017e2d240098061017e02640c18191040615a41be41918026018405f80990306080c04c8183032215a49fc8301148629d45a28b3705d62f6c6be4203968a2cfc68e8b3681d303a4a79409983220c54a81866701322cec5218ac7166e0e845ed82031a9e15cc59f4315862a2cea101c5690406424a18ac3010766290c53a8ac7168a151c1d0812305d63f7c9638e6e83232cf40c88b490c8e15cc5a28b3b22c2151c43c8b670fee206c2778b4083230644955846b167d06465a486c711c61a048918191062a12fa0c8c8790fee2cec0c88ac680f701ecaf043158ad22cfa05fc0130e5602fa187cb09043a2e3a05fd351002601843c980bf2bfe19444714265a3122c1202fc45b00be0e6c13242db99022a2205fc2db017e2eaa16dc0bf178215a48498693064a1b1c6aa837d1511060e08786450ada13643a49523061e4c0a05fc2db017e34342b484bf062a060c1be8ba515021b1c18c42f785d62a020c1c569097e0c549fc818321260df42b484bf060213fca5a82f72192295ca788b7a85ef12fc368831905ed0df6a5a846b1b4d0c661e295bd1aaa21ec1c9839b23564e545b18ed3149d0c562b4864509b21d24a919621061f3234a2242f79902230c31f94c4817f0b6c05f8b9b0ad211ac849869305ee080c9558ba51a7e2a020e1c735174d02fe16d80bf09d2070a05fc56921261a4c17b93b908d613a437982030c8e4aac05f8ae1151a1b2c2a3830f024657542ff87c12be62eda101d3b90ad20eccb10939527f212f46528599082d02fe2b490931a7e1b4423584e92556151c10184d90e9233ac1f780bf0bc22a12101c69314f6477454283151d6a048c45d884705ca080ca96911e862b52d4687953305ca211a185ccff0b390b6e18582db23122c9a16dc56908d652d425f83151b4e0b6a18ac39b14910c2e5c7856921260c2c349950305ee0b6a185c56908d6424c34993b905ee0b6c333915b255602642cd83b319490b6e16d8b9885ef0e4c749839485b734fc53f41c3a3121b2c18c8ac5072e0c3c35783c10d150186009872b00c101e639b887d0f6501860308b4500c22d240308079147a2d4c1858b5a825b46d459d407980c2004c03c8b3d16722cfc898887910f6208c8d586c70ca21bbc09696210e16206c3fb86452b2a2cea096c4650ada52d43229529168258840c1918509ce206c2b6862b0d56179417b90b32b1e2b2c1d89422817f461435196210e16214c3228203102216c203cc01300c202fc59e857d0ca244c443d87e30fd2208c03c8b370746013c207840508fa133c22c862f034a11fc052956f033614148de903b025a40a205fcb5116a623cc5a58b5509d2151c2b494b523ba211c5ab802b005e18fc35e9395298a04c41d98ac905ca048ca998eb480f31f8c2b48b5d169a116426780bf0c6a2d82030c0130e56004c9a880611742070c0308b870afa44c443b801722822f345954061838601e403082db062a0dfc1eb43158ca235bc5bf42db821e191c13483b1260618dc8dc831505b62dbc5cd8afd17390c563288b812bfe2f14a7d8be483874d44681807903861e4c2b484bf26920c8c0d2857d09d223041cd825f06fa191427183ef226221e443b87f70ffe206c3df8381070619f42a38527216653ac28885eb06290df69a4839b0ca244c4b0e887b0fc644b458042f38bca320a0e1c569097e2e3458d913110ee1efc5249465160901e6471935100c201e40e182f3171a2e6c185d5310aee35c2179c6512bfe34320e1c06100f2070c597830a83872f7c57281c317c50a261cd828885b719442be913110f621dc3f19141179a2e3c5b88459099e02fc31a8ba680f315a49a4807907660e54b10939505b62e341798b6e85b715f481d407980f24614273962107261e4c36386f3226221dc3df82db061e1abc1be884a80f3069403c879285e7551c5ce40798d8e005c323827b0ca20adc379857d226221ec43c87e30fd2))) (q (q (ReplayFast.packedGroup 6 0x3d8a03cc079236914464a3894305e909961328b3a80fb13b403e450590b62ce2202c2c50bda40aa1ccc40515050e5e1d28399072e25dc57f84b3168513b63958040889b2db40538a48872b4b4c1ca8ac6883b338c5d543cb87962c221e2ccc5158e0e7c56f4315878a0c521f0c62b18350c961928bc28387070c5b842b995a60d8c58241c3949a2b5c0e18b8e854f2b745d58a5316ee1dc45ca42199702133c5b84183857229ea05fca41079628e203ec013008201f405f8183030a4d440c88219272a13b43288191030619ac38c887910ee206c8a082a707a247ec34a930307c22b5c58492a310a90a9e43b914110f6208c276939513fa19440c88c81054e19cc951928f180d0a9e175841d19c508662b6859327f24ee446740bf8082004c03e8183030a4d4405f81dd0b360e1c1c5944b037a06ec388819104323fec18080ff11ca022c12b8249223e0b9c64b840b058a45b4608904d205a0a9c791421985d213b432881910cd61c6443d8877105e450422682e305ba325c10c83e10bae2ea2226c4ed0ca20644335871910ee450443c881b19c6113467d91b5083a13c61758a7e84030b143d0419183220802277c2eb190113b65d08bab169e2e1a0c8c5770ae62dfa05fc013070e010403e81830322503405f9448889b10741758a8129d629fa20eca47236a29220c8d3510082004c03e81850e224ee40c843e19e3e156a0c8c36f06060644469439b849203fa1bfc965111e3612181ce851eb2065c6c3419199f615dc23e4183875e06149a893b9042206441e891fb0d2a4c0c0c188cf115e08042bb87172bfe2dfa0c8c3af04da4ee40c2821126a2064433583af0c8e09b42b6930309e61a54ad283bb07360c0c1f095bd0e3a15f453e430390f221dc40d914106fe0c0a1cdcb95254a2e421bfd1b5073506460c880ba84230ebc2c981bf1d261a54ad241918cbe191ca8381f30cd608440c183bb2b7a21e43d5881b03220c0e23e8b9b29d62e3a108c65f0cd6191c15888cf1e6e43743d483bb2b7a21e43d58191040359545c041919e3e0c0a03ec013008206440c283ad29ea08049a8841d021e4c0c05d865f06fe01f4108441d8b2606fca294211802601041d694f50bfa02b43358301062e043c98193f9030a17a4226938118a24cd4386858f13a2107487d82770c3e189410884c0883b054404380890cbe0dfc25283bb039656f459684c3288a21ec43b82111046450410285f713fa29945e9836b17aa19d49518c072a2653ca108c10f010e05c41a294d5042101f667182eb00f90dfe5d0837f175508061d6810f26060c5c37d8647246e12fc3e681cb02fa06042c7820119d6130c01a841d0db9064602081910025138e33b8a5889a73604a458f4e896b0e1c8e04191830a134c27184b50321138e322856d09b21d24a9090bb281a242a269c185075e134c2b6858f19d606440be83d1255609dc3ec4191a6a21bbc32b80bb080a064427891b1065e202c43c8b01159e18242cf419195aa2c1c5d08191173d134e1d784f31d264ee42f682c50d2a32cc0df95a4880b11f456b8bab161204e45d4437f865e2dda181c80b15aa2c1c5c6830d0d5e58b215ccb7b07962c0205dca8d15122a045418d1d14f501f652b8a4b065e2912020c01301761cb41ea807d246e12d402082878fa62c445dd8a55151602e62f18d608083004c05d872d07aa01f491b84b526da1a5c362868d030a1bb491b80b9008228e45448a8114de2a1c1d392c90bc61d6435484f110d64a5c40d8d58808348dc33186fb050e0ae423084d919760104313840d21f618a43208393058a1c149b093688573196c2d1926f0d521bfc436882f10460ae4529840516ed0ae62f1960711222902143cbb914a218b432a83a705d609749648787128a30244368bb10bb613343cc82872afe07cc5ba94ef197502e65d5837f1752178c3278ce3128901f6009818505721cb405d801326da1a6c1ea818500fa0ee420a84b50722010418184d28083136465d80b9008101f61ea936d0d360614475924307260c0c269841b0432138c03e8b770eb22dd2271c6a908fa2eaca638ba889a729a45408a8314f613c4207430389a601f45808b7711f62dd203ec45b211221ac432881b1012543403e867b06062e82269c6a908fa2eac5849519175112f60e59500896b0f44067911b083617bc12480ff190d12ce35795cc88fb2b5c23dc36316111196435886f0fee1dcc47881a307de44aa207cbdd0a95101612e888087c32c1c8a88a8086fb45445834325874a2b8205dc013064a02ec1f08ba3177e06141ea9237175a13c45dd864f080a1994139837d171110162f18185175a0c048e884050ae2104c7ff8ec71fe110162f18aa114ba224442191132c0e2c8a1bec45d0ae20df4407855680c72b7c5458bbf17762c4435785e300c50f8605d8013030a0ae65d68ba3177e13c43788adf1776168c2f187ad162102ee1928013030a0ae49ef91590d8a0e4c1f080bb17424ae4432880910da208c417862d16fe11742ad8b9f0633194c18c40bba572219440480bb170e1aa427892b910d61bb4432880900fa18248cc80bb103621b44178b852c562c0a1f0cb9b17560e4c35487e710da20bc2698b808633178c4244303973e2b5458383632ad10ae6192801307aa0c0c1f0923705720c645298b87151215c431d43e18026) (ReplayFast.packedGroup 6 0x182c0c98063003e0dbc03e81c9039600f4078811ba2721d44a318ca307b503c69ca81a5069a17fa03fc7490932118c093403d8b3a4b1c7c9939527f200ac98182d3139e4e243a485b0803f002c0e581c9012a182c37a807d0326167496380630e160e1c6cd85131ec20ecc083827b0546201401e852f06de0f6c11e82b7003e31e467d8f54803f0dbc0a98a6706f601f428b81a511c6046c26885288017182c0c9800b06de16749638f93272a007c0e7940d1d261a54ad283f311c617b4245401f80fa16740a2933d038e130c2cf8cfb1eb1002e1b7860b0e16025403e94d7032616742a8854f258e183c0e7940d01e225d41518805075e30fc118852f0f6e041c0058c7507e5002e0d281cf136611d4a06827b00c601f428b807f00160adc680803d02a60cdc218811a801700f40a9891527c608bc00f84a50015183e0a285330a5a318c7b0460b80c61cb2304d49d1e0117fe6f98f3b1da23d640068f48807b00ec01e8e4e866f3b2c7b78e591ea60cdc79645d5895212b4716459f999631e2245c48b166a0ca454e402b93ae0854041802b219510ee48f8d2902b238f21cac3950baa41d421d905289ab357c0cb8e4c894f110c69340e396f2038c305444789aa0e5621e85fe850b431c16e413b850a238430440ed845e08b4015808301a901fe07780ed00fd046e39893a10e7e1d943bd813b03ae3b02005c4d529e61fb4026804b00161e1476b8e3f02363b6a134d463088d000e0b180028407129c5ac419380c601f42cf82030e5a1634388870d0e1209a40a28395039202549938193010603ec13b95a52272084ca6a90f88a532ce48c48b0288cb16f459443958b3e4fe4101426980c61cb4384870d0e22163403e859f0406164c4d981cf0a764fe41dd840d04d20e3ca6a9351058a4b8c5d892a517710c865c58bc1099e2dea134d32701060f6c3db826929aa084ca8342038b3e018c03e85930e5a16342c786f50e221c3438483210c1e014c84c84650392071c0c08867040614a413695a527c243e412794d50e99080e031872d11a601f4101942121f2130c8fd83010bd2432420e85770729080e13b94b9040514165e5931b178d0e564988b868643018c39687110b1e16342c9859f00fa0c84a10853b2132234c0e481c70a0a22ba190c0630e5a1c2438687110dea163c2c9807d0c1e051484c88d30392071c3db88af06420e540fe85350a0b130c9a88d0d0aee14121cac7b706de0e54a5c84d30bda19b457a8d128c1f018c39687090e1a1c442c685930b3e4ee403e853b29aa080a2cfc0630b3d18263048f568c17378c3378df68037006c157460982ba058472e45ff886e10fc82d45e18bc2013c0248e2a8bc31cfca7987ed20d650542ebc4ad1c55175621c844120ad170601d803f1d5116f6598819916f111ee23d8f648b632b44570857715ad167e2b6872c88cb11946698cde8ae71f1472945579c323bfc0068fbe8a370b046fd44659d1e119428d42cb96762e3c5be8b9908ba0b2a25ec0bf14ad12ce0fe852888f73a440cb8d9288cb065c6c8414182460ae2031c07d00c60e640a085568733198ca0f909b08d6072c2c784c682831cac03e86db00c64db41da8cc5028215cc331941f097a15ba1cbc5e30bca2ae2031c72b00c601f4ace8a6915862b7c56e88fb15b50e467ad81971b11018e395806283471c4c6528695012a0e440c9409386c62bea031c07d2b3a0dbc049909903460e4c1da8185072e0e643788465057233ec27595310e6e21bc031446590a204e21cbc1a3076a06141c9807d0db6024c0e48729038e42641b7959d0b1e15bc1cc86f1072e0ae409184eb08ca018e94c8062872f04e409184eb1b7a3a047438465095a4a645c4413994fe2c145c9813917290d961b18b00834701f404990992b3a068c1cb857285b30b1465941a38126068c03e86db03921ca430f83912b3a447434a8611038e42641b7858d21f243fc47c85c9058a0b641b28397874a2a2c5df8bbb09662c421b2cfc3201a322470f41a38126072484c807d028a0e5c0d1958308f5068e6628093038e42641cb858f02f2238c35a926b10d621bc40d877306ca02940d18123057255a45c9436586de233c26982b9024636fc74784ad19f5080e2f682c50cd9024e1cb807d0db6024c1ea83b5198a05040e58203012a0d942c68573aa220dbc15c900886cb1b6c29e81ed0fc9080e36d8141198a0ed41b78ca5119e134c2c6858f057214f40f6812309ce11f40bc8e551b7e351c7488e8f081e10f43f54141826604c4963814081270dbc1cb807d2b3a1b6c10181cf06ca52243d4809328ba021422195b10b1a1c041818af30f4219bc689447b876a064c04a8ca4872f11ec03e83970aaf1b6c9b683f288f701f41cb86db26da11ea1cbc55707aa0e5c1f9455780fa0e5cace85930b3229a40dd807d0db65674ad8853b0ec221c40de81e4872f0e5c1ea847b8e560dbc1da8cc5278e164c2ab40d781c2035a1cbc72b072e01f40dd86db0b32166c2c9818506de1ca430e86112b3a0694ad8853b0a7a4f1c3b090ff10e243b427381bd050207942a586bb202e11ec54588a714f5152e5478aa9099e2a5a1cbc72b06de01f436d959d072e0ed42c985990a9642642abd0092a220ae22a5c53b2b62112481e9599201114a61368647195632b431345279f5a380a28dcf890e22)) (q (ReplayFast.packedGroup 6 0x9ec4d993b9030a426c2aa8517034a0a8c3858e6505ca17dc11d8127019207241ed8153056e002c008805914c90046146815304764e12005c28d02a639947bd801100161cc417a82cf0e9e038a064c07d0002046ca5a81852202187431094a9284a26cc07e859d1a660214031872d0e16020c9f588472a664fe417285f7054603ec9dc92950191049e27b852f2716049a08dc00100c615a439641058b3a472c29d40f193220302005c37b1ef6275411e91630e76205c3c181f91e62167c2c2400180164f1c00040dd8a76015c400400d8d1a1a4c29e40018326000400580630e5a4e5403e8599001a4e240dd853a801b064c000800b00c61cb49ca85990bda0dbc9ca80dd0572003206ed395058a02fa065d0711d62142c82a40bf9d7a41f4285905e80cb2b3421f907c80ab2134537400d858a40aa000c00b00c61cb42cc807d037614ec032841f0842064c2cd81bd1806032ca9184030e1630644878057037e076c0d28001042231b43db8915045e003414b80be801b0dbc00640018016018c396859900fa06ec29d8065083e10840c9859b037a300c065952308061c2c60c8057110a12940df839303ba076c1d9817d07160e240c080350002239402a81f0800301f429d890f0462089c1b7839500fa145c0d2811b00023f94189904b137e138a000c36f01ba3fd47778e09111e012c1b683550001037615384ef0979019600581bb00fa166429d90ff0016018c39680f104220dcc0fe870f0e1606ec03e80cb0b3214ec02b81bd037e01940ed859b0326145c0d284a308e60414174829718161744095891505f60b342168449165a0dbc57b80dd02831b1c9a8412b89460c4c8218e2320922dec2568504820b002c031859b03260dbc0dd807d0b3214ec0de8517034a23e41ca8beb025503c60058063037601f406585990a7606f40df859b0326145c0d290ff01e2050407f82570492022c1188395165a56c436280dd86de04146c390171df6409470a80dd19350506005859b032601f41b780630e5a166429d8517034a0b7486384a7121e08ec1ca812b86de046c9a886c70209046e80b8efb06fe40940258c9a820b11f49a883a119f503c6180807d0a760694251887106de0a040f2800d0a96405c62e8a6e819701f40058599037614ec03181930b36076c0ee81bf037a512c0658421083e4c9c04a8c2f0a2a579486d8d9b034a1cb41b7870b2b4a510448a824d001b3f9471190111e1200347e340cb8a760aa486d93271b361454396870b2b4a0dcc87f88f9084a243ca7f808b2406032648a80bf86de0fcc16286ce80ff10bc219905880572c445808b0524522c2a005d3b900fe002c2ca819300fa3294015807d0016165403f8193194a03f426c8bed090a538c0319125017e0f4433440bf801601fc0c98ca529c609b40be80fd0926018c0d1872c80ff4ee4005859500fa018c03f924b03920e1c29d83b3017e12dc24440bf80fa002c2ca807f070e072429d844506e6109203fc00b0b2a01f40c9806300fe0ecc1da836f005647043978303122a11f49a8857719f601ee03d80a3255500ae1b980fd1ec21364270802a80ff018c1c4807f032601f405f872f29ae219c1c580650016165403183b90e1e0dbc181847d26a215dc67d84dd2b26137c06484b90a7503261dc870f0e16535c433838902fa0194031807d0286071c29a8565019223941648055185103268e0870122360b0425e8a7f14d21e8c53d40bf8712002c03194e300ff5694396402b828a568a00fc6470c8a4fe2005c19300c601f42ce92c70a9e15440058ca50e5e4e8c015916b06061cb4032870f003e0ebc01e83db05a20bec01195f8807b018c652872d075e535c8e082fb1229007e396870b00ca0ecc180838908fa007c06785128057064c03e859d00164b1c39785510a9e00ac1b78303194a0e1c0e58105003208c41d9827b0e02018c0d2847d07e64d441ed81410aee0adc0648dc6805701f40c9859d0016182c2a8854f00c60dbc96391c129ae1cbc652830300560ebc23e891526a231b42bb8cfa80574b1c8e0870106062bcc3978ca5076611f468993510cde15dc3d08cfb0196446c12680bf1a120bac095400b80fa064c2ce92c700c6002c2ce854f0aa203ec02a946b0a2a4c9c14782a105321cb474993950d1a1a4c34a8bcf03e200ac0d18467039233049c489ce8057153c018814527ee01fa005c36f007a072c1bd81c90016182c03e819300c603c49ca802b1d26273c08d807d0b3a4b1c304837b02a6145c0d2834d10520dac1408cb3087e075c02587770ef61d9462f873e805701f42ce92c70c12012c9ca81530a2e06949fc944900564c0c3e389cf19662bdc9c48e6503ae1ddc3bd87650e7e213c21f827e81e300f40e5807d0326167496383bb0c161bd4031870b070e366c28980f0842b17544af40f1a6a234341f985290aee5894165403d832601f42ce92c70016025430585510a9e018c0d2803d272a03c4018802f02fa05149fb8c911a1a054c27e897504620852078d3951ec203c489c94490f8e0b6201ec19300fa1674963800b29ae182c2a8854f00c6069401e81cf02a650344d9897505460ebc1188d0d07e60854a81891511ad0856a06827b26a24f8c29482b70aee2d7c02c8ffa81e33d8413b9395042a0a4c32381a2807b1c2c307401f99f615dc9a8400b8016) (ReplayFast.packedGroup 6 0x16a415985ed27ce43bc17282370e621cfc3a7877b022249dc01a813d011e10ac06381d905fe066c37187ca815f02a43b6806f04ae15bc17d8107021602bc85883f5125a0d52057c25702b200249d981d31952347c61d8d2d19aa32141418479035602ba085c6a10b4e16ac3dd839d06960d52083c6970c3207dc65b40b38eda00241f785a7185a08e467b89bf17ad02a64e38167064201bc19586230d42169c30985ab002a02a417485ed25b251ac1a5827b01664ebc8778353044a0c4c1bb40b38d42169c2d592d906960dba054c69f0d2e01bc29e8095002a0c841958009007e0fbc30c86210d421a742d385ab0d220cdc054834717d602cc109834d01160b941f5873f09824fa462c88930ef6075c0008199261e30aa059c00907de1a841a3869117d6005401f86970c461a7443493af010a08941f58cf7195231bc9dd8199112502a6037833706421a8404a81930696094430c80a90d2e1cb439482450ade11d40598107281e072c8ac818e820f0c8c34f86970a7a041c00a832b001200fc2d585a9027a10ac9dd82cb2706042c62c873b0bc21d6c09442458ace09120c9c6232736064a19bc69f0d2e14f435085a9285607ec96f834727564ebc56a4313995206646374193a7b621a2037c06f27e2064a17fcd1f1a5a4dfc62741938d3e1a5c29e806f03261db42d49277027a10ac0fd856f05f61baa17ac5a7058901be0c9876d0d2e16a42b7855510420bec037801d027a15049ad842501124442037c6970c3201bc0fbc1f726c6083a0fbc69f0d2e14f43b6800907de169c2d4813d08564fa40fd81f706b101be34f86970a7a0054190832b0c32188c30985a9076e0ed413d82af040e0ce417a93b105ca0bfc11b872d0e2a1ca41ec82b7066e10ac252831300de4ecc9df406f801200fc00a8731102a30e4037858886270c8419585a7188a0c4c2888c8a80df0054004803f0b4e01bc0d5918b15ea321219bc69f0d2e14f40fd86ea85ff186431085a70b5250ac2f984c1010a479217ac17b0d3e1a5c29e800907de16a409e842b27d207ec19b81f78b5204f4215806f03ee0bd20c9c9c70a2a064c34b86190d421d5c107c7290e59064e12285670d3e1a5c0b3853d0b56083c30c85a70bda1cb4394925f070e06940e5897d0026539c17f82e50325091697093268473002465785af19ed08de11b8245047232f211bcce9046e33221bbc5a712fe26044c293a7221e260a1b9c06d13510db6456892486cb00242d393d284a300241f786130b5609448e943599362272c1fb89c286ab0acc00483ef0c42184c24e85a7185a32bc4da897b03ea25b21a9ccaf0f0232fa19bc6970d3e14e486e81fb1341074e6798cf70ece31820c9c6190c460b841bd83210656002401f819303a60c4c4b9415988ee0562195c009086e10e468b43218992339a0c9c009007e0dec0c98c410992074a189c00907de469a0cdc19b194104a6285812885f716ac2d48189104d0bd600483ef11fa065c61e41599942056463842e5809a012c639420f8546083a0cdcc35033633ca165c00918f6342c68b82cb18cd007e00f871285c7045c44542d9804601cc09742c9859227da169d2e10e890b466dc819d1a610b3e03b80750fe90b3693983488597459c3b183f88593280c00b8a22855327cc2fd8a00854f1b0c41842a1938a19bc61242999862285a149ccab055632b488b8212851f27c41b189f284ff1b3436389fe84af4fbc6108c8f033a314a126cd8b032e3d72124d4a704550116022866f1d3106560ca866f1d32058c0d48c24847b11b449f84db138a065c69c423ba096411c371901082af3eec15e8e148197032c33780be81cb0cac2474003800603940ab8f5680c7018c29342318d8e4cec374416389aa3b520adc23102b6058c75c42319f22057c73142279afe39e40cb8f4c84233a7c0cb8f7683f315b4322952283cf0d9456741e195be0d8c5884127824e0d6477f83571f7d068e7478d91032e3d8a0c9c79f191505860538d7a825711ec06486e30cd9049e1ac835506a63b7208dcc1f18ba3bea082cebb033a36d2075c0eb02c22be2075cf5902ba397a02cc0eb00b103ee01d80391a890326269950b0191038e1c88e86819315cc7a7407d85f200ec48c88bc80c70aec28d403da002155c7ee40118df656aa005c91d0875000603e800100c652a408d909b2202061430a93b9001600441da870b007a16640dd853b284223e4a6a82c506de40ac05f82b8807b000403e811b030a018c9dc800b00220ecca5a909b0e5e03242a785510b2a2bcc071803d22d6072c181812719f6167c2548c1481c7000403e811b030a018c9dc800b00220ecc880861d0c4a177407180510396211c8e081e705be2452071c00b000201f408d818500c64ee400883b322021774380909b076a52a4064859515e60c84a5a95330e16187430a89c10f42038c33791c1252a3382071d1e9069a59341ed40c9800201f408d818500c64ee40058011076a1c2c1d991010c3a1894a54859d020a348c0298143038e072442391c105ca24541718825040100468808615194a16640dd84f50e59002e000807d02364ee48808621295250949f593f91a66211c042808300162b8c2fb82d88017018c03e8001023652a4a1280fd0b3a1cb488086211a660204041837727d6211c0f094b52a6603ec06d808527f2)))) (q (q (q (ReplayFast.packedGroup 6 0x1cb40f686db2b3a0e643d2814503921ca446a86110b922f6457a815b005619b41c9823301520ba433988410e660b540bc402b95ea004c396959d0ade0e6446a81a5014a4fe4517932704f64b840bc821105aa315c5ec886d10ca21bc41190ab0ee619cc0d0802b1a0e20f402c40458336233a00dc0090ade1be4396801b09ee07b436d9575008a043c459874302324444a26818b0112026c0ea8727098e1092022c56f01be1cb400d81ed016a4a2c88880811e6e4c9c022824d0272091205ac36f0ade037c396801b03da091c1da83c505c604aa00dc0df003602d408781070a8203d40b381a903d62bd492a85c90b9e184430b822683d7058c74c41a98e5a043c022816315ea49542e485cf03d6185c64c416382c606dc0d48f9682cf28bc0fe40f58e5a043c66d8a1502ce178c92a85c90b9e296c07a86110c2e095a113d0c718c9041e00480df0ade006c05a810f0e5a1be4392855f0a823364a269433006a222c04d810707ce2bd492a8159876e0e7465841078012043c66d816724aa173c1db8335025502d61da836f078a150408381590255006e004856f01be1cb400d810f062e094405a92370abe15843a18723044e55044ad8301069209c40f78c64844f002439681eb22ba09cc64c83e483d71cb414386a92c6621b44358799103607ac2f18a51150e592c5ba41eb83d6089a12bd0c718ca3262128c009062e043c39686f90e4a157c35241d7942a178c07a401b8ade037c396839506de04ec2a08247016a093400d83b9125a456465894690345006e396824d0a8215841b786f904a2006c8ac81d7019251a43b084690325094613d8c430e5a0dbc4e88045048a04e415b8665251a23a43468c4b15ea089c0b1804b274104e609c812315860f24534413995a60ae409c401b801209b437c8389052e0a7c605957122ba006c39182a6849b0dbc1478a150bc6093474440b5831215842af89b3145e4fe4993826d010a020c2348b69085208b41f6882704ee0c7405a4247801215bc2b0855f0e5a1be43938725071a492c1e986a50d86445c49693f90602068a122cb3103622a720fec9b305c60f9c4ac82a10cde31dc68241a3834607f4336423985aa21ac40d846f28fd08de38a872c844b11acac54221873e2d12022c04508d908461cf8b3916762d044b78b36841f21fc06041fd8cde17a20fdcc310bd107deb1986b31419075e4678a2f08c9037e0eb80de83d7076485984f11491076617b8a4a81eb03d461881d9257228620ecc86d10d6208c40d86730caa278c85989e483af433c99a41d3873e1e320b6c55f0e85037e2b780df030a05b40948001021e1cb436d95750732572c61388f882db15bc0c285db002605b206fc56f01be1cb4aba81ed0892074a0ead41f10e5074e6619110839744a4aab419b836206e41688de682b326cc1718cb081eb28ac51b8a2901ea287206fc5db01be05b2094c99f130e08744ca40df8ade018c0ac819b0abe1584a268cd90a82037c2f684432856526492a93271a420e7445791e519620aa4a5882dc81bf00242a0800b289a043c39686f90e4e1c941ec86a5286604a415b882d111657c404d8c4301be072c1a180c904a60a6c2dd85e9090e17dc414824104f610b414693a083970024467810f25d20cd4a09842324a60e746588d8f08f6068c506850b1846282a0cdc15900c60edc92a85ec82cf28340bc88e3142648bc50441598012018c396856f0df20ed41e2856106de15040838cb101364c040c588cf1b1e11ec06482b902b222bc28581b7036238f20acc0090e4a0b5ca1985b70d85041e1b7828f2016400c8038e7b200a3bcc21b850b12d1018e2b78159062e018c3a292e904b1018e0048317021e1cb42b0810704b21c8c97485ed00c600420acc72d0ade05648ac836f0ac2059c46780c90326198c2638443241d064e147854123f233ec658857f07062e8a0b3c443264d0566396856f077209b437c8561031217b422188e70c8602dc3918665020e16fca8282ae827b151c507412980121be4a19944d0316026c110412792c20f344c3410b84223682083c0090abe31a2063d0b7130d02ce50c83a513e1018e2dd8348807b00f4093806313b901962668064815f1cac5e0406f89ee01ba00ec241003902a630d81ea812315b4455408f8c061802037c3e908e100761b08246802b15c447b40098012169c2f682f51a5500262c7861900120144310805709961a7c34b89d3059e014c2d3858d03f625344a789330bbe0afa004c58f0b1a164c00a856d03fa00241f786a10b4e184c2d5801d0e2217b403793352772314404391d3068901be12b8364803b15b40fe93f8802b164c00a93f1002a02a43b6806f0b5616a412b83210ade0bec00e8117006a023c048810b276632a468f8d2d03aa313a048c6970c321a848d0834706d2083a00ac0a90eda00241f786970d3e169c2d481590a7a02bc93b813d085607ec00a89b1137a272c890809107e20fdc6248c471006313200ac0af00de02a408386a102ce0054858812921621a84348825525d500562d4869f0d2e14f493b813d085600240cd81fb0b56044401a808f02b20054195803f0b4e31443e580b321ee33f437180c70ea60bfa059c6a101660d1418a41678d42169c2d587bb18a204a61a293b8820f1a7c34b853d02b200541958009007e188c2d386130b56) (ReplayFast.packedGroup 6 0x166471805910ca42ac5828a7f06ce2cea064c03d00561cb466d92b91402285c43288092156181c1dd82a90cca285439488a50db604f201ec0090e5a00f400083d5021e0c5c91b84ed0db6525ca0f82790f4a0e4c27392b910ca20242ae845d170a291c5c38b03018702e453e403d80561cb40038a1703ee21b4417803d292e27cc4ef9607142900f60fb886b10361fdc01e80e3141e048c859875d13e2176c9418948807b289451489f902b6289a015c72d000e00ac0bc8009177e2e5c58884eb0f2a2e8ca4b8a8b007a28c42ae8b8908ae198c8928286807b203c4179607177500ae396802b000d00d602c8221253100ae015847511c618b402c886d10ca20bc4118809215600d494794d90c0a117c01e8262817b086c58140359676140c582402b805600d42bc8a3101921cdc5ca886f07ad00d6a4b80c30d6613ac3a5879d105621040648035161e2e1c5448bb90d9a4a4c65d4035a92e11d4316963310ca20242ae860d0c0a117c01e8b0d00122e1454386632a6e0f248a480bd006a2942064c6b32ba24a3c39b886f247649acb198add1766140452940c38012525c5be8b95160a29fc3319149172602e4524402b818628c439b886f019200ac5d040c994621cdc43780c90d6658cc3ca8b0e81932e5431685528187030c2ba8b7f197610345d08b8d0e9620ac09c8b9e818703245bf8009034a198ca9b8cbb2292042c20681a114be030c382886d10ca20bc404928f17f6041c5cf40c9801206942ac80c90e6e198ca9b886f229203bc085c0090dee4c042308cbb0c8242ec24e40efa476044c5c840c98ab220343ff8b03256a2df2046c50103a501f607788a880c758cc91d926b19da304c578850114c50116a5386d4807b178c45281392a2e19c407787ce806b0bac16340318f1e42da003c00707de00c4396856f284255d44d5803507c621b443587e30fee01146ae803c808b1d744d0403d935e272428389ba806b18b431c89b68067005c4c44031800e1cb42b794212aea00c40c2801280631cb42b78007284215842af9249006200cca268403010a0224227932723ca444401a81a3076a0f149ec812a806b0edc1ce81590276285a019c0070e5a15bc2b0855f00665084aba92490062018c2a08195006a0e4c1dc8045007a28641478a17142a178c11c40458dee47e48f2866511d204c201ec36f021500d62b794212aea15041b7817b030e06242b0924922b209dc8fc8035045e0a340eb826d24861a6c39486112a0e055410483fd011a036c0228a2f00fa02cc01e407da3f215041b7817b030e32c46e8807d032616f2022c36f0192011414741d7860208ca0cac0092842492401895750a82002c0c483ef0e860c5c91b872327f207ec1c980110c52192c2e28349186e4b84aa080d32232274414681d724ce25641f380b5117206548e88bf7088217640f6918b09c621b422c835a83f70de48ac91f9119e011418081fb018100ce39382270fde170c361403180125084aba93f103fa00c462893350e860624044808701021c94391840301a617d491b80330bde08ac88c823307260044314810b03af075c50b42338216074c01e422780121bdc3928c3284230f2c541420f814e12020d1d44d2a4e102209dd3f9289a100c042808b089e0c240d1407d86d604ec13d9323016a25641f3844100f907b605a895907ce1104121807c81bf069406f8baf0aea2e92022c045115d04c6042840a806304c4099803103d906560ca823c83fb513499a81ed8112100a0f5c18503ab26548c48986839b11040e641a98b0206a209ec13d1419074e4ec83a7143106a62a38db28343292c1d38ba281bf037c0624191832228b20cdcb8907022e8a0b6d2e9240d059e36485e30ff64da20b1c4110271056e354963310d6206c376864f0bc614643ac41398d92041a094c9a313360cbc4d040f5924e547a06fc57b0b022e6a003c0df1352037c003856f27e2048439689ab03da0f5c43587f7133e54ec4d040df800e037c11b93f1024215bc5e081ed177e176443587f7172a54ec5d040df800e4fc42b780df030a03d400941078c9e580206fc00727e215bc06f80f583da1cb206fc00701be28649f8856f27722e5c2f38b111746094409b85471e0e581478e40df81be001c9f881210ade044499a93b918a2020499380f5020e062c04d810b9ba20f9c37180b5816a37c40d781ab1bb1041e354963310d61fdc07a8251246e042c083953b16de2e7c52585e32c32029c6d1410797262e342269619020d042e582953b160d041e09b8d5681eb07dc43587f7141a038ea9d8a0e816b496c7c740a9940a005c4fc405985aa074cb19402bac661acc5c64007800e26a4003802b00121cb4087856f02520c5c45b82948057001c4d480070252001c39689ab07ae21ac3da856f030a258414a81ed292e04d44b88979130e0d8c18686cd07920d7200dc5471d6d001e00d856f000e061447140078ade006c06f802b0e5a285c05480b511c600246218b0f021e0de491b831700b2061c06088b70ac21c8c4678d3b0216053c1c580110792058c00580070c962e845bb800f0b9e04dc1138ac0816b4fe491b88e281531cb42b7872511c60166004816c805715bc0008a1700560dbc68980e3041e0322015c9b3264e020497091111a26374200dc0df0ade006c0c28001001215bc00984f7021e)) (q (ReplayFast.packedGroup 6 0x33c0cf951704b6281a0cfc5a30c9e178c13a882b22260dc44218457220900ae015819f046500ae01580012a0625c401581d6833f00ac11e819f03af00040eb423d805600049b6868d22b2446c1dc94c3133626a44d2922f133d08e656a8363160d00ae331830509da08f411c81dd005608d211ec663060a13b41b9423987aa535c04e84df0056198c18284ed046b075c4b842339356198c1828040845f136404e40e988f203a20d1cad906c62c2a018c6bb09d61b4c1868030801300240d1410ba4ae4b0c36d810a844f18b4354839f2c81078e31c81e2827f468c09f4221822e06ec92b421b8436385c81184ab203d086e10d8e110952384a10dc4ad182d037e06f901a843312c46ee4211800225e2107c1e512e108364ae83cd077e2d220fec66721fd07de02991c2811f042c0a74031811e00c206cc6df27250276003859c80f7027403d80d88387178c635416382c6177c2f28abe835321e4950419f800225c20b1c3971575026604c8a7e82c309bc1354063891a120c03140df8a42147c80f40c581be0312094c90b28ea478a063c24b29c1006e3da801a802b104c00a40438086287c2b88a24814b0f34506409f87822cfa04cca75043a29ba021c5750af22f7a00dc6cd2551001e003872b0086001c2b489a3000e15a40218d0d0036000402180070ada15a41d694f50e1a02949fc809f171e0004a7a8baf16e22eac10895c501322e9a04fcb8f06022dc4526841d1736151c0b04043800e1cac021407b813e018a021c07b00860752019c033132d01ee021801b000e15b42b4858f0e2226b403d89a9133e261c4bc865106c61aec02c8129133a070c2068163134d01ee05294f512e226a44c3896b0172269a021c0070e56006c00080070ada010c03d8183014b0ec437a94f5014a12cc063932680f7010c003856d00f6060e1988b3680f7010c00d8001000e15b41d6870d00f62dea04cc5fd021e082ca6a853b02864fc41ba874480f70004a7a830127f2043c5bb8a450cee17a49f88a3d16de14ec0c194d526362dca021c19f0036010c00380990ad24d4447181410ca2571c2bb85292a261cdc43e9123077601ec48a4099833e006c0218099000e15b4386858f0352000408788c111c6050405382890ca2571c2bb822116722d04a6a81c38986071c29d41a996922f041448a56833f010c13240bb87de083a021c0070036010c2b685690e1a00041d685fd2a2607cc39b85b510fa02ec1069237176657dc5db40bb80020eb4a7a81a5075a4fe418086ad2a2620343fb881b03521cdc43e88130eea203c41787e30bfa07cc2da84eb08b64d440a080590176070c31e80a7041e11fc1f7819f0e8a17a41b086e70bb619bc8f48cee833f1ab4087812127e24cd4287819f0a7602243c8840d2c8a4dec5d841c394a612f49c940bb86fa02ea0d4d4eb2a760d8409087448087006c0218006818f524416940a59e6e51b40fe404380020eb4a7a8b9914fe2e54582915110f620bcb038b928037001c3958007003615a40c7401b8036001c2b68043133615a44b089a91346267c2bd8651210e1cdc43e80c6808726b400dc007003615a42b68b7b16e215b45048b7716da15ec328928f0e6e21f485b8b008037001c2b6856926a21c24386858f0e2202945088bab171e06a40e18ad72772048c00d8b9b03ee086c11a841f174e4a8ca108c19008507de5c082190b063aca00dc5810035070e13692370a020eec9528ba68353529c52680a7035208cc0e141a9971e2844a5393f903522e6c113853b29aa1b52052c7110e1a1c2405281f684431794286421ba9aa08d2052c45b0436285c506865100b2202c5058a0f04424ee411a841f284253541178af51832029433642358dea130c87c80ef2b4a4d8c259422184da48dc28083bb254a284a0fed3350e8907dea538221142e28344ec81fd014e0314117853b044e07dc119d13b299108be5068a1729aa2bd42868a12844f49cc90587448443116c10dc57b0ab6082639b887d2542458458741fd8ca209fcae341fb8106093c51a41f79426276439a89f0800f163c00341ed813651720ebc9ab130e269c47d89a883a728544f9821f13bd004607b91e48013002400841a3801257c204bc009012d02c600480b083430024476419b801222da0cac009092d064e0049430830f00243af417b80121e92033c00900cd0566004914882ab00248ae413b80124ac2098c0091a3104ae00494b282330024a19411380123dd2085c009023103be004930081c7002487e40c9801214aa031c0090c4d00ae1e8841b223648dc86b4007800e00ac03185671345018e0158063135501e6364831880c71cb4015800700c6267c4d4899d134e18b41eb86c90ede21b441788230631018e65d840d1352261c1eb886d0d9a20bc08389a680b315dc03c40358aee44ba015c0070ace00ac01a803d861e2cfa01ac02b000e159c5d6802b0e5a001c2b38b090ace1aa4031886b10361eac3fb886d105e2e3c5d5962715ae043c01a8b9b292e2a0cb038ba8806b1d7485983ef0bb655b4951402b8e5a001c015803502f2286400083d5246e2efc5dd8a55050e18c4a81959d0cca066a01ac6f10e5a00f4064800100260c8cace805909d600d4471886d10d61fe4411826300fb206c31686b30c9e545c3ac88a52ad2178c94b8235009a1524338835100f9) (ReplayFast.packedGroup 6 0x1ccc3f38393073a0c5cad0897104ba423c4d3418b831606842ed85e524e226920d0c6530d5218b433888410e6658ca0c5c6530c5a4f043388843103625e442a8986830f18bc0e58cd082b7056c49c89ab17ea269a0adc939133a1cac4d6815b0aee160c4d181eb12c1056e4d6862f0f6621ec41193c12b6d04fe21e851f027d05663318158814b529c1094037972a1cac0c585ad006e061c0528647075e056c1369507294e07ec109418b806e0ebc05c93951721061e08e899e814b03d401bc72b173200dc0c38b9101724e5415c836f171e267c000925f160a2834052857b2025061e0618b91006f00dc3958b9882b700044cf410588c2061a01bc62b171e1b1c35585e5020a00dc42188190b66056c56981f51491056e1d6831711610416363862b120a242452482ef05d60bc413e810515a60eb418b81490dbe57da082c5e50d561b1c32881f517e2165c17983e1103e059421e90852bf61d02018c57b0061024e082903a811f1cac04786db168605e457d8b4502b62cf2047c72b27be280459d8179168a1aa4668886d10d6208c0498ac7021e02e404781a1031602f20d0c6ed11de426c5a1803d09d601f2047cafb0dee01b459e808f29ed024e40d80932ad22d0a0c5c62f104629acaab4161896a15940dc872e823b4d4408e80f500020f741b7826507e6048c3638d1118fe448c43b93b90f7e39f4a4f8092827727bc00b89ec823b1bd408e86952b4a043c00083df02760eec35e83af04da191c9c992a510f221dc5c887ff22822c2c5c18a132c2e46d45ce94a9174d04c62f68af507cd04be8f98b7682532eac2bd8a16823b0ebc98141078c3e1c9c87d40f5817212fa066c2b707bd030e26280b98b1e164c2c6809c8033006408e40b7803208ba04ec019013901de00c8160800f0064003402d803200b203ac019093d01ce00c81a080e300644684061803222ca02ec0190559016e00c94c480af006442e4053803220ca028c019104d010600c940a804f00643f8402580321f5a011c64f0bc6041c9b2867080431cac01580212b3a2e245c28b0302b62dfa010c72b0056000401183d5246e2e140108b0280471cac0158b3914fa2c0c1de8b89167229f45818311044d008602080c3148d0066010872b0046006448940238046014402b80b70986240a011c025125e2494898887b0fd2014402b8053016e15f410c888d0002043c01084c30032018401183ad20d64c0c29083a3120100960288057016e130c00c80cd00e601c403a80771146016c05b80cd00ae0144011906b0a8e2272011c0191a1d0086396888d003203340288057016e130c038807500ee008c010889f129e0004030825100ba17d41259237060e0db41934023911a0064066892500a2015c05b84c3113624dc000806104a2237c02e9237118a02e45234021924a006403680cd016e015c011802100a200944508413042a009c83284cf1132159c0c64027816e015c02882470a3e0932012c88d003224940288057016e130c038807500ee0004030825100ba17d491b830706da246c193401980ae014c29d80cd0032009444d80b700ae01442c68214804b02dc675401983ee006440e8599049d00660fb859900a6223416c81f700ae00040398071004a009c03a807706ea03d400c94a909ee100c2a1869b0b1a1cb41a383490bea12fc38791d281eb2234000805100a633943a240b781ea02dc2cd94d6816f03d4094888d00e601c403a80770002043c0978019049e0e1c05b84e526061cb205bc58f00422234038805700a2242c05b8258825f22340388077030a004c0fb94a909ee162c84984e4825301cc038955081eb225c066c0cd031633ac02b81a500e2008409480b705b2166c07a40cd8316015c02881a500460084066872103190336010888d00e2015c0d2818b025202dc45f8ceb00a2519c029812f0a76009c03b81af12a225542bd894b0262253c46382d9080624f41e7859b016a258c11e85090ad203344a941af80ae062c675812f00a606bc2c88d6320d2148c78d41af825e015c0288053016a34bc28e851f035e375a0c5c07300e2008c010823f016e0914130818a848b08fc02b8053025e14ec12d826b0e5615541378b6f126625441228953099e2fd2137c57f120509ae13585750afe24d2135c9330af2252a11fc1a50042008c0c681a50ace014c028823f198d096e0d2825a825f04bc13594a91a1d09ae0d291ba825f04bc130c07300e250da097c073004604bc446802100a6014403880b70b1a258a12dc05b127615fc4aa419780ce0d1a0c5c12f01eb22340118021034a062c0288053124203d44678197070e37d212cc2d9194909461ea8060849f01cc038802300420144029807500ee063460e801880bb0f4c02e88cb02a909362eb90608497178c4a8424780ae01440298f11095a375a122c94f103a255a11fc07300e2077a08ec11d10c6062a10ac21515d908f66f581af0356375211ac001135108ce1628cb4843f02e44b541d789b208fa020c72b0057010401588e2808300ac0bc86a903ae087c3168041062208cca0f83bb244a08d2119c1d700820874276899e843f567427689a102b6269a0ebc04116221aa40eb959d283e29bc1dd8261239a261a0ebc4ed130d01060eb802b168600ac4ca802b15f60104ace8759043e29d20ebc02b168d067e13a91131086))) (q (q (ReplayFast.packedGroup 6 0x11ac8eb805d09fe199c004405d8726277c055957f00b30ebc4ec404b941a04f450780491412284402590872422203450987f710360d7a025c72b0189012602c8a0b0096286c0248a0d142e28544f9821d140241cc507949703a61d6450c4059941a27cc10e8a010096286c50b84d91976198c37b815900b201b405b805d04e602e4a2581130945017605b87392a6d016626c8cbb2a6e118420f949701720ea424d404b846e0126506856d0e56286c50b80491422258408e805913b2282c31881f909b21284606840d142a2f24618816713bd0126a5482370096282c04894a90091012e507857d141a191409e8a1716ce458450988790d7a0ffa024c5670c8245a425094b50802109a01dc949142d007600085930092077ca76943d00820174a6e801d20524f1c0e880012ade164c2cc907b087a05946da8ffb048203cc71b84510e9e024c9229049058217e40d982211e41007600085930b32077c08080f301b60174a6e801d278e012c110803a80970004a6e805d29da50f402081df01b603cc08085990b2600749e3804b0442145c0328095051e3a148108d871fae213c3b587551c2a12b41609316812b3bec7778d5b1bb63c5c78d80a504820b0406b404b8002053401d804b00cb06e40db8dda8097012c74290211c2a361c8128efb095a506c084851f21460cfa025c001051d00ee0258e9d1e12411c8088e23208629e47f2803b021206d428f843d048247aa00ec0010092077ca76943d00820174a6e80010b26166408080f3287a53b49e38291248a055c00e8e851b0e0674804401d80020a44052872d272a07a43e38217003a04142038095072a033459940498002077c08080f301b653b4a1e804100ba53742cc85930e564f1c14880e5014a019492580c701263f846ca90351c3640e46928241009212b421e80e929e650d48194065a78e00042cc859329da50f439580e50bea266403280c71c3603e48174157894a109410a4065800216642c994ed287a1cac9e380e50bea04140528064820b36c43718db680cb019471880f92085019601c872b077209ec032823b01f2382471c82410cde248c17c40f9800206e414740e5800240a474290211c2a361c8128fd701c212b40af843d24962da480885f503720b0481589e90bd62cca070c0c72011035e21e84ad1665031e4968171078902c65d58a17178200c456e40a582ca057475a40959c66371c7138df901ca38e202ec00103d5014604180c680874ee42b780431972331c02889e313b6279c4f589e109d6103a028cb1700a206646f98f3b057a3d22028ce751cda0af46e340438ade258465c8cc6807f25c42b78156800b001410381bf02e2164c148859b29da03e413693fd0df6064ca1283df007e53fc021956700a1010e103817101f24f540df81df02ee00141ef94250df6064c13693fd02ea05bc3a28593007e166ca7f81fd0a7619343248105012a06340528191272a171c08c86c5207640a475d832900ba0c944f88ad72b662b4a01fc0f9218e0862002c207037e05c42c982910b3603e40ef817702a205d40b7874529da5094324847527aa09b49fe86fb0326025413d915902b21c9c39280ad032a04ac05880a50b7e00342d68427007e010c0028ffa808737246ee8e351c52380470b8e2f06ae0fea01fc213202e010a002c0e101ae00ec01f80050b8224ac75387cf1d45035e070839519fa1fb406b8227088e12ac2568fca844f3f3c1098fb88087010c5c74213851e33ec2bc847c840f05c437d819301f209b49fe8285246e0254a1292430d460c7c103800112e2431c2c981e4840f46140c6405180a24612052d43d0149062636f8ba682532f04060812880a30624028855f296905c60b882270e5905c665582470e4a01320a7d20f23f227340428c54824302e45b681e7202d01366558247017232b41ea804d247a482c8888117029e1d140439101294e0a4a026ccab044e091c05c83d526ae32b41489159009a166c39c94ed098e1094090413182b6266a090c21517122c0c5c18b8524ca29f2026ccab044e091c13680b905564d5c656838507aa0eec8ac80ad03e60ac437d8121009a019c04e84cd139a04c46638171040e32d412982b4840f2c5c0b141718166081c15a8232826325844b880b51ba226a44d286550dc21b8c1f0404d817245640f98745047a25844bc804d294e084c041920f1ba204c446c404d92c202e4880804d06c6374490789cd19fe0272090ccab048e02e41ea83bb22b24b840b8920f047a0482123d539248501364c6899313161adc4c4400f809a0aec0074121998e258202ec12106c20ca44bc8745068e513418d805c848b53b41dc892d082e44ec201404b80962baa11fd3510ca22cdcb0e8b0083b33f247f382bd1c4904d60ec8ba081bf04d406f423d896a3292117c6af0659042e37b810a8167000405942278df612ca03bc6992519017603b805c82e305c419e41f58786046c4b08d1513b9046e08d81f48067056c0194219ac9a48d417041fb8c921bdca9b81fb005603ba0fdc0b92a45027e2bb809e83ef2c245818577162505ce0b9949a83eb3f1c08d8f0906ae40420e0c0f3038244d20f5d3db03bd072e0e38540835f256c18441a1853a26a20c5c6530d5218b40c589ad034210543f3886d10464f0433841a18ca61aa431686fd12d64f043388841107e) (ReplayFast.packedGroup 6 0x1ea4221806702a603ec808902120563f5c0078fba809b010c39580690136001400580b9009a0004015945d06e61672026c495013647e406883a9139a45fc04180810b3a08b40368b0f00d6013409b80731dfa15d45d44073826e149477e8575156901ae5578c0f0a4a28aa034d497039609cc332915907264a3436294970086002c395806900d60274266805d00e22fe45fd8bfd15d2193c0e1407181be406c77e851d1de901aea4b806d172901a605c872b277201a42a2806d161e2ee45df8ba115ba1aa437485a30dda13a42dc4069813a405c07b80638dee018c2258889080600ac148405180a243448f085f480a31154229809c809b258409983028087002c1b7402d992600b40dc81b11bc500b670581ad1e95002e0058007000a00b400583170172010c04d804d069204440c6917f29224792026c09b246e5504970920f01a609cc33282df22fe529c028822a808700b40058317000a02e41e1920b059900b6002800b008202e491b804d0c3e18941c587292b5e1b6c2a080a10c4a0a44992814f022200b49709449194a010c4b0404da46e0c0437b90fb06720d040268069060606847e98fd903623cfa034c0ef289237440409110809b0c0414c8fd68083001491b82730cca52ec102820b0cca32641158c648017001491b804104e6199412b804122b2525c3958005246e02e4005859d0f1233e4a178490801701040c0872b000a05f401581a5062e48dca71800b06920604395817d005602e499a8089010e099c2fa80570809002e2ca9159292e19941398005246e02e437b92e125d2475419d816d09ca5844214800b08ea015c031843504024ed405f8f950a6201a46db404183021cac0028185062e48dc08780b90082073c026830502f658c40a1810727e2009c035849103e24b8497487d480d70ce41028404809b001402081cf03021cac0be802b246e02e463e809d29c60134056830102964e04044808702d6099c2fa830300ae01964b881a1276a0a2a026c0050082073c0be8317246e1cac0a5938102d612441a5404181721cac01581ed0b3a071c0c080d5000a48dca0681a506461bdc97080410a2e1b6c03383030219010605c830127fe3f5c09a90291df6148c80e403b862e1e6a017c72b03c21ebc0f3400581720f54002872b0e4e1c94003838d070e0f541e983bb0dee010401783a928d2483c24a89cd02e24b8404e81a1032e24b42b5402f870e0e3c1ea83d30dee00ec026920b192a44443a2809d1e6e3334017817100d501361c383d507a61bdc021807106de0134087811900c901c66e88745199900ee1c68387071e0f541e986f700ce49cc088809d005e010c032804d02e237443b08f370206333401d807080cb04aca53807280870c040d0895880830104663854124e6045c8888883047901061d489cd047a019c04e402f819203f2002c3d307aa543c020802f038a50f493194ed0b32166c05c872b278e0e1c002944b00860192035c1a1125a3f42021c06b01ca010a035cccd19f6024c10a9181042501961ea83d32a1e0e1c002944b044202e41488041005e0714a1e926329da16642cd87250a7a108c032821519f5019605c872b01c2086c4ce404187aa50f493187250dee043c020402f8e4a00bc1ea810f287a498c37b804181c60e1c3a2402f87aa50f493183d30172010400e94dd199a00bc021c1a11fad01061e983d5278e50f493185990b361c9c05c872b0dee020479b8041270e54046018097005e0ee4a5382290086038412282b880870ee44b8892d162d01061e9808107aa483a017c3d50b32166c392872b03f601341e987270172010484d802f0a7a13ec2b14041a78e0f54a76872b03f61c9c2cd92230b321c9402680b92586010466690252052405c77d851f1385010639581fb07a61c9c00e8f37008500fe9da80bf133d00bea1e94ed0b32166c05c872b24ae49cc9618169038200bc99c801d29ba010411481210f72333401f404387aa0f4c1c3800502e226cc07e938704d202b4021404d87a60dbc970946d07564c9c026405d888a01aa019d3b90e5d002601980090cc100e6121803901ce07342fc405989ae06c4608404b998e001a024c2c31c020aec705403b84aa1a0a019c0330cc100260ad89b8800f002450980070bbe2852003c007143200245098a0d009248a45044009801228041768a0c801300ec08780091422140418b8961009228340038a190d662764676886b103621b4411882f0646282431c89f30096283c0cd8a1b142a4534b098a16809728340038a190dda22542748a1500fa285a01dc9f1000e28640248a09141a334443589f30f56589c4b04009800e258401d8009011a02ca01dc00719ba00265068007143201240f18a08800f01245048a0d001220640038a130076327a003c05d018628344b0805d0d5a00243d58059142213ac3fb89f10246143c2a2804b0b26001a025c961141a00243d5804a80bb1cac68840598ad2030c025d39513e627c414783930be10026004804b1425002650b8049141228341fb880d0fc200242838a0b0f4e544c508404b80922824506804b142213ac406950c8097258400487e10092282439585690f4e4e545058a17225a016468840098092282450689610dea283c274813d0d96012c39585691436285c8ee8a130c7e1af49ca83ff0f2e21e489191311416)) (q (ReplayFast.packedGroup 6 0x61401289f50b0612ec3978b670bb64fe4ab08b0a802b52a40c14011a952002405c909b296a002c2a28011030602e4001872d11b6079a008c65116da1ab400b8231079a2cdc0c28006801f52a4098400b8a7628cc04e4009801202e40024009a95202e4880909b030a18740e4925d001202e40e491010c3a49740e38221014618540c294b521360514a5484f7000201842998537013a03f49f8805b0016159439791c11a6a17b425787a110b6174a005d3f1005a080a002d4a92136088464a88872221000e001800511c6002c5c98b051676003cace91930131003e009899e80170014001872b02f22cec5828007077e1aa418888e30c5a1c1a002c003001e02f4331800b11c61cac0bc8005007a42444158011008e060a008d1e3081a04e413140058006003c05e80b921360012007c0030e5605e4471800b094a02e40078183099e004483b92e90445003e316876f007a52040074011899e061c83b85db0b2a2662007c06d0dd6151c83d400b80061cac0bc88e30c5a1acc00580bd2c6621b4417882300f2098a005c0030e5605e4471862d0d6602e401586630016507c84d83bb07b200f4b19886d105e208c0078afb011e1b340c184610046098a007c0030e5605e435988e32c66219440490ab043a544c422818303f62902005c0030e5600ac00386eb0aea00f4002c0b92126047c8bf891700061cac01583d911c601b437580070a8e46b4112859b0169000e0058361000a02e4395800f002200ac0be8181004200ec191810f246e0c5c0138c1d281a000cace86db060a05eca4487a901da07b464b84f9010a020406d844306d6263c2129335188603ac08d85cd0832500a001c0110e5600ac0108185001e02e4001859d0a8a01b42378bb9174200545d54003800a002c008803b246e003c39580b902fa06040158021062e009c60e940d034a0d842ca81ed01ee017400182730cca4564028802f266a0d042f7826700c62ef402b88c9058a41bc02782c500fe3e549f68ffc805f06bc3e84027807600ac1b081c7004e437463e93810112021c04085ef013a10a42fa81ef09ca432c5b4805700ca00b63978565095e34d2013c03b021e0d840a1817b266a14b40138349013a07fc10294e300a656a42f68201007d0046016800f0016001405c872b00720a3c689802f0082560c036809d0022331a020ccfb1a260784316847d04261dbc15c402f801600e46898005001e02e48bf941f08fa01b405b802e80730014016800f01721cac01c917f283e010c04d8041241e27341854041862e002c1b08041031a04441a44043a83e198c8bf9537008609cc0244043a46e0c040218959000d00e6016800f0072013405c804a809b02e40029583062e002c1b0837923f24c3c0088077008216748c2834902e601b40608c1116ed00e6002803923f2479c8f282730cca0b7c041824880930b9c03994a7251100e6007802d000a02e41e18006805b003c0058361000a02e4939911100d21504043808123ca525cac18307045a00e491b87452892001c0b081a1005900e6109805500920762007c22100160014007803b009a05240de8038809b003c395802b26aa0014005800f007648dc01c838b0cca0b9c1cd8072807700046664039801e00140058039007625c46668987134e48dc10f403b801e00e4002800b0e5600ac01081a50b360d8405c8001246e512c180821521fe21c4251828103ca046c2678a708073002c395802b004200142cd80b91a262a2491b830100d60852010c99d00422e1a007c0b9000a002c1b0859b052253b4007923729be00e401d943d16d208b40ab81e5023629ca01cc31700160d8439c816f00820d22007c0050b36002c05c86f7001e4d540c9917f283e075c23e802f805e0ae2007c03b02ae33ea005c00f00160134087810b000a48dc2cc859b01721caca1e803924c60524020816f092100e639c829129da50f401d842524c608b429d821b007201c454c404d80160884005836f001e00142cc859b01721bdc9e3804d01e64d540c9917f283e075c14894ed287a077ca53840302a208ac77d9011205240848129017023606dc09f404d852253b401d84250a7601c410d8b7e8077507c2344039884a14ec038821b17ce2c742928a20801f001400585990b361cac01581bb037a00e4000836f007625c4a4b915900e6003c84183b9053e055201dc0010e56013201cc005001606f403381dd246e0c5c0d78073030206ec01d838b007101ce332911880731cac01c804d12e100e60ee9449035e1cac01585990b3602e401c806b0a76003c93381e480d721c40f2403983ba06bc0ed872b005616642cd80b900d600e4974807300fa10a436d80dc80fb166c05c821480e7008454f4039805606941a480390f6214ec0074039a0563bec70a90251b0e00e47eb406b80d60d2410285ed02c640aa035c33924ce07c2033c16f0015010e8e88135083a33d44a0400f80e2086c5f480211379002e00593b9000a003c02180b900ce06946e8806b034a374408b81470a82021c0408f37045a0d3c181820e80d7525c2a04069a83e1502033c00f0086002c3958715000e000401581850422269c4d489ab133a268c32785e30d921ad40c58ccf268d01364d586a9134e26a4a8c8986801f0014034804301721bdc04d8495009a507c36d93e328ba47e406a80ed0b3a) (ReplayFast.packedGroup 6 0xb0172000c9a88009000a003c0068ba10002004408780f5075a514c9818a53122e2ddc4d4801f014e301400394f5030a0b6c6a68baa80230de456e8235000e04a41e692a1026e006c43c400186f218fc35e84c5272a26a456e83930002005400381290351003600780050012000c0a0935101721944008800d0c7e1af49ca8393002e006438c8879003a001c1e68021002600da010c01512f1007600a82108033031400082fc802f000c9a8800f0012050400b9123030a0f340034017817200349ca83930d7a18fc008800326a2003c0028879002a084456a80070b4a2b4a00ac81b0f562154a74822e801b0044002800d10f2005440d81a3173a53ac5c8400d8022000c9a8800f0012050489183cd000e061400640158022003c002800326a221e440d80150002001c1e68879103614fc96e86b90472151c56940158d7225e2008c00f000a0024001814126a202e408780f5075a514c18b80c3260627f448b83bb22461b7c5278b9d16e634745d3818527f2269468d8006801f0024001814126a202e4587801100064d445878005160e003c5858ac3130e0004003858125362c12007cac300064d445878005160e18fc35e89870002001c2c0916110f22c1409195f2800b0024001814126a200140078b0f1612194400a8987006e0004ad98006802b02e4008c0f5075a514c18b80c313fa0eec06c8b0a801f00140048379000605049a880b9001e004408780f5075a514c46d9303077618a400b8bab1766294c5bb85a108b620d416d83d1002a00da00bc003028202e4004801128a60eec9a8912310ee45041d6800f000a236c31483170312043c98180f5006e0114a8994f516e6250498d4015975604a40974011801e0014006c009001a00da007c0050012000c9a886ef017218fc35e84c5272a0e4c01b800f079a001c10880011352268c27588ff134d003e0a09351001e001c00880b10027194489195b310f211f456b87ab0be100464bc80311345003e01d821100021aec4d4854d2246176c43c85cb0f5607cc117400980060044004800726a2005c0078b3d0b4a0992007c009000a063a004c003001218fc05c93950726340c00788c10c620044009887b10461f8c9a880170d7a006400280151a1a29ac44895b714ea1334a8180cf18b6075411f80bb26f500660018018802b000c0028d0d0a52002405c8d03001e23043188011002621dc8a09351002e04b2009d351002e45849c983bb122a083400985292262027c0028b3c80274d4437781410cce067c5a14011800602e400493950726340c00788c126a2194457d81d5002245849c983c7122a001c00980051a1a07dc02f95031601004657d825f26a2194443d887722821efc84f8007002600146868d8d21421b5c48a8b0108ba540c294400fa72a0e4c9a884bf001e07540038c7f272621e443b87ab0f7e0044561949f15f500469a88017158e0d8c2f882648013000c1328003002a340c9a88009000e31fc9c9887b23563b4c1f79239099a4b741ee85e501725714af5850b03060fcc8258e9d094603d43e3954b005100260018d03002a18ac9a886ef0172003c460801d0012004429440098006340c0a0935103aa004c00480351a1900760018264801f12fc00740198026075200acb4123122c2a008c8e3000605049a880152a06004413181830776440a00ac8e300064d4416d89152bd90046333819f04c5003600886ef001a084400089a31352269427585a10bca1eb44c3401180064d42006c007001a2eac56b8ba72bd64ccc9c9400d800e13ac2bd82090249002e001872c800b00342c785950b36426ca5a800b00220012006c00d0023061400180091a05003e00081d4801b00341108c950139003627b800d0172424a006c00f001a02742a28009161e1b341dd80030b1a1cb41ee9189220202bc0608615248a4ab446d871310f2344c35387c8801f53b42c98599296a568a006c00d0b26003484d94b529da1664ad1400d8012027400692e1000e003c2c691012136560c8e38b0f01e2069a007c00900062c3c1e68332801b02742c69583013a1be43c4800d001e001c66380ef006647040db8114801f26b466681272021003604e87892202028ca5a801929521874312861521361be403a8349218e532c03d81f505464fe2004c0090c2a02e48804009a952003ca128009000602e42cc859b2202426c006853b28424724a6a88f902de0224045801502b6004200ac011002a1ee45da80cb180241e423c905e802b03fc39680f5003900465b689bf017d003e00494a90a2e02e4880909b296a002c3c48595054a003c00880b90006155400a8b7b0df2133c1018185004a288a00acaf31e2e41dc7c48eb1136623745b285868023000c05c909b001252d4005800f220252a415285950f12151405186f90022005401080250152008c1644025998e03bc26b872f03560452011c4cf15e641dc75889b30b06048c10a806f02750086363909b02fe000402d85ed00424c54585801716ae2d0c26785e320f100862f690bd180224a200ac0b900061be40c280150042331c0778059047900864fb89f9099e551c57989fb27f213cc3964015830a02e437c8007079a331c077823c802352a400480b921362db4a5a800b001e440415287890a8a1ab40088b15002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30519 : (runProg 6 (evenMask 217) (s30519,get4 s30519 0) p30519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2603 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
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
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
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
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h46 h60 h64 h77 h78 h91 h96 h106 h111 h112 h115 h120 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30519 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3725,Z7688,(R u1 Z4 1)⟩,⟨Z895,(R (R Z4966 u32 32) u96 96),Z895,Z895⟩,⟨Z1750,(R (R Z5774 u106 106) u115 115),Z1750,Z1750⟩,⟨(R u53 Z2726 53),(R Z6968 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z168 68),(R Z3915 u91 91),(R (R Z7849 u46 46) u111 111),(R u68 Z168 68)⟩,⟨Z1088,(R (R Z5238 u32 32) u96 96),Z1088,Z1088⟩,⟨(R Z1949 u46 46),(R Z6222 u111 111),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2921 57),Z7122,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4424 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R Z5431 u32 32) u91 91) u96 96),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2131 u106 106),Z6606,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3180 u64 64),(R Z7253 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u77 Z639 77),(R (R Z4794 u78 78) u115 115),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R Z1471 u13 13),(R (R Z5600 u32 32) u96 96),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2420,Z6829,Z2420,Z2420⟩,⟨Z3488,Z7466,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3776,(R Z7719 u46 46),(R u65 Z24 65)⟩,⟨Z938,Z5003,Z938,Z938⟩,⟨Z1802,Z5970,Z1802,Z1802⟩,⟨(R u117 Z2747 117),Z7003,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R Z4104 u115 115),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1118,Z5266,Z1118,Z1118⟩,⟨Z1975,Z6330,Z1975,Z1975⟩,⟨(R u121 Z2943 121),Z7143,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z440,(R (R (R Z4454 u32 32) u96 96) u120 120),Z440,Z440⟩,⟨(R Z1282 u91 91),(R (R Z5460 u91 91) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2198,(R Z6673 u46 46),Z2198,Z2198⟩,⟨Z3237,(R (R Z7287 u46 46) u111 111),Z3237,Z3237⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),(R (R (R Z4829 u32 32) u78 78) u96 96),(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨Z1517,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1517,Z1517⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6853 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3547,(R Z7518 u46 46),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3827,(R Z7772 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1838 4),Z6050,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2785 117),Z7042,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z301,(R (R Z4203 u32 32) u96 96),Z301,Z301⟩,⟨Z1137,(R Z5313 u91 91),Z1137,Z1137⟩,⟨(R Z2024 u111 111),Z6418,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2981 121),Z7190,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z523,(R (R Z4570 u106 106) u115 115),Z523,Z523⟩,⟨Z1331,(R (R Z5515 u32 32) u96 96),Z1331,Z1331⟩,⟨(R Z2240 u111 111),Z6734,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3355,Z7424,Z3355,Z3355⟩⟩,⟨⟨Z736,(R (R Z4854 u78 78) u115 115),Z736,Z736⟩,⟨Z1566,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1566,Z1566⟩,⟨Z2602,Z6892,Z2602,Z2602⟩,⟨Z3593,(R Z7593 u46 46),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3866,Z7818,(R u4 Z147 4)⟩,⟨(R u53 Z1038 53),Z5163,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1900 117),Z6130,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2822 53),(R Z7079 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4330 u91 91) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1178,(R (R Z5351 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u112 Z2067 112),Z6510,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u60 Z3068 60),Z7221,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1394,Z5560,Z1394,Z1394⟩,⟨(R u77 Z2330 77),Z6781,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3418,Z7445,Z3418,Z3418⟩⟩,⟨⟨Z811,Z4925,Z811,Z811⟩,⟨(R u1 Z1663 1),(R Z5716 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2670,Z6933,Z2670,Z2670⟩,⟨Z3674,(R Z7648 u46 46),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R Z7693 u46 46),(R u1 Z9 1)⟩,⟨Z903,(R (R Z4979 u32 32) u96 96),Z903,Z903⟩,⟨(R Z1763 u106 106),Z5795,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2731 53),(R Z6978 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z3994 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1100,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1100,Z1100⟩,⟨Z1959,Z6298,Z1959,Z1959⟩,⟨(R u57 Z2928 57),Z7126,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z5435 u32 32) u91 91) u96 96),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2150,Z6622,Z2150,Z2150⟩,⟨(R u128 Z3196 128),(R Z7261 u46 46),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u77 Z645 77),(R (R Z4801 u78 78) u91 91),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u77 Z1479 77),(R (R Z5606 u32 32) u96 96),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R Z2425 u48 48),(R Z6836 u111 111),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3495,(R Z7475 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,(R (R Z7727 u46 46) u111 111),(R u65 Z28 65)⟩,⟨(R Z966 u115 115),(R (R Z5017 u106 106) u120 120),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R Z1816 u115 115),Z5985,(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨Z2753,(R Z7013 u111 111),Z2753,Z2753⟩⟩,⟨⟨Z249,Z4134,Z249,Z249⟩,⟨Z1122,(R (R Z5273 u106 106) u120 120),Z1122,Z1122⟩,⟨Z1982,Z6342,Z1982,Z1982⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z7149 u111 111),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨Z464,(R (R Z4462 u32 32) u96 96),Z464,Z464⟩,⟨Z1300,(R (R Z5476 u91 91) u115 115),Z1300,Z1300⟩,⟨Z2213,(R (R Z6690 u46 46) u111 111),Z2213,Z2213⟩,⟨(R Z3263 u111 111),Z7401,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z711,(R (R (R (R Z4834 u32 32) u78 78) u96 96) u120 120),Z711,Z711⟩,⟨(R Z1526 u32 32),(R (R (R Z5627 u32 32) u96 96) u115 115),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6861,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3564,(R Z7562 u46 46),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3833,(R (R Z7791 u46 46) u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1854 68),Z6082,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2789 117),(R Z7049 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z306,(R Z4254 u91 91),Z306,Z306⟩,⟨Z1158,Z5329,Z1158,Z1158⟩,⟨(R Z2028 u111 111),Z6442,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u60 (R u57 Z3001 57) 60),Z7194,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨Z541,(R Z4582 u106 106),Z541,Z541⟩,⟨Z1338,(R (R Z5520 u32 32) u96 96),Z1338,Z1338⟩,⟨(R u60 Z2256 60),Z6739,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3375,(R Z7430 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u77 Z743 77),(R (R (R Z4864 u78 78) u106 106) u120 120),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨Z1570,(R Z5658 u115 115),Z1570,Z1570⟩,⟨Z2607,(R Z6898 u111 111),Z2607,Z2607⟩,⟨Z3601,(R Z7602 u111 111),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3875,(R Z7823 u46 46),(R u4 Z155 4)⟩,⟨(R u117 Z1053 117),(R (R Z5195 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1909 117),Z6150,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z2857 u115 115) u120 120),Z7093,(R (R Z2857 u115 115) u120 120),(R (R Z2857 u115 115) u120 120)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4354 u91 91) u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1182,(R Z5373 u106 106),Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z6526,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7229,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4746 u78 78) u115 115),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u60 Z1410 60),(R Z5582 u120 120),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨(R u112 Z2377 112),(R Z6789 u46 46),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3425,(R Z7450 u111 111),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z843 65),(R Z4933 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),(R Z5721 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u60 Z2683 60),Z6937,(R u60 Z2683 60),(R u60 Z2683 60)⟩,⟨Z3684,Z7658,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R Z7701 u46 46),(R u1 Z14 1)⟩,⟨Z913,(R (R Z4983 u32 32) u96 96),Z913,Z913⟩,⟨Z1771,(R Z5823 u115 115),Z1771,Z1771⟩,⟨(R u117 Z2737 117),Z6985,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4035 u78 78) u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1107,Z5249,Z1107,Z1107⟩,⟨Z1965,Z6313,Z1965,Z1965⟩,⟨(R u121 Z2932 121),Z7132,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z4435 u32 32) u96 96),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u57 Z1248 57),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2160,(R Z6642 u111 111),Z2160,Z2160⟩,⟨(R u128 Z3200 128),Z7272,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R (R u77 Z649 77) u78 78),(R (R (R Z4809 u78 78) u91 91) u120 120),(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨Z1495,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1495,Z1495⟩,⟨(R u112 Z2495 112),Z6842,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3503,Z7481,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3792,Z7739,(R u65 Z32 65)⟩,⟨Z970,Z5034,Z970,Z970⟩,⟨(R u4 Z1825 4),Z6002,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2757 53),(R Z7023 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z264,Z4167,Z264,Z264⟩,⟨Z1126,Z5284,Z1126,Z1126⟩,⟨Z1998,Z6370,Z1998,Z1998⟩,⟨(R u57 Z2951 57),(R Z7159 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4499 u120 120),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1311,(R (R Z5494 u91 91) u115 115),Z1311,Z1311⟩,⟨Z2224,Z6716,Z2224,Z2224⟩,⟨Z3327,(R Z7408 u111 111),Z3327,Z3327⟩⟩,⟨⟨Z715,(R Z4840 u78 78),Z715,Z715⟩,⟨Z1544,(R (R (R Z5638 u32 32) u96 96) u115 115),Z1544,Z1544⟩,⟨Z2581,(R Z6874 u46 46),Z2581,Z2581⟩,⟨Z3570,(R Z7575 u111 111),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3840,Z7801,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z5122 u32 32) u96 96) u115 115),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1862 68),Z6102,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2808 53),Z7070,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z328,(R Z4294 u115 115),Z328,Z328⟩,⟨Z1164,(R (R Z5341 u32 32) u96 96),Z1164,Z1164⟩,⟨Z2036,(R Z6477 u46 46),Z2036,Z2036⟩,⟨(R u57 Z3011 57),(R Z7198 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z546,(R Z4608 u120 120),Z546,Z546⟩,⟨Z1343,(R Z5532 u106 106),Z1343,Z1343⟩,⟨(R u112 Z2275 112),(R Z6745 u111 111),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3384,Z7435,Z3384,Z3384⟩⟩,⟨⟨Z758,(R (R Z4890 u78 78) u120 120),Z758,Z758⟩,⟨Z1593,(R Z5671 u106 106),Z1593,Z1593⟩,⟨Z2611,Z6906,Z2611,Z2611⟩,⟨Z3637,Z7633,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3879,(R Z7833 u46 46),(R u68 Z160 68)⟩,⟨(R u117 Z1062 117),(R Z5210 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1917 117),Z6174,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2880 u64 64),Z7109,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4370 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1198,(R Z5393 u120 120),Z1198,Z1198⟩,⟨(R u57 Z2095 57),Z6549,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7235 u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5590 u32 32) u96 96),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2412,(R Z6814 u46 46),Z2412,Z2412⟩,⟨Z3451,Z7455,Z3451,Z3451⟩⟩,⟨⟨Z859,(R (R Z4939 u32 32) u96 96),Z859,Z859⟩,⟨Z1718,Z5731,Z1718,Z1718⟩,⟨(R (R Z2715 u115 115) u120 120),Z6941,(R (R Z2715 u115 115) u120 120),(R (R Z2715 u115 115) u120 120)⟩,⟨Z3696,(R Z7670 u111 111),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,Z7712,(R u65 Z20 65)⟩,⟨Z917,(R (R Z4989 u32 32) u96 96),Z917,Z917⟩,⟨Z1789,Z5923,Z1789,Z1789⟩,⟨(R u117 Z2742 117),Z6992,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4076,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1114,Z5259,Z1114,Z1114⟩,⟨Z1971,Z6318,Z1971,Z1971⟩,⟨(R u121 Z2937 121),Z7137,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4447 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R Z5453 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2191,(R Z6657 u46 46),Z2191,Z2191⟩,⟨(R Z3232 u64 64),(R Z7280 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z664,(R (R Z4822 u78 78) u120 120),Z664,Z664⟩,⟨Z1507,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1507,Z1507⟩,⟨(R u128 (R u112 Z2499 112) 128),Z6846,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,⟨Z3531,Z7499,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3808,(R Z7759 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z5060 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1833 4),(R Z6018 u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2761 53),(R Z7032 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4187,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1130,(R Z5298 u115 115),Z1130,Z1130⟩,⟨Z2009,Z6394,Z2009,Z2009⟩,⟨(R u57 Z2955 57),Z7165,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z514,(R Z4539 u120 120),Z514,Z514⟩,⟨Z1325,(R (R Z5510 u32 32) u96 96),Z1325,Z1325⟩,⟨(R Z2236 u111 111),Z6725,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3341,Z7417,Z3341,Z3341⟩⟩,⟨⟨Z725,(R Z4848 u78 78),Z725,Z725⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R (R (R Z5643 u32 32) u96 96) u115 115) u120 120),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2598,Z6886,Z2598,Z2598⟩,⟨Z3583,Z7582,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3859,(R Z7808 u46 46),(R u4 Z143 4)⟩,⟨(R u68 Z1016 68),(R Z5134 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1874 53),Z6122,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2818 53),Z7075,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z333,(R (R (R Z4318 u32 32) u91 91) u96 96),Z333,Z333⟩,⟨Z1172,(R (R Z5346 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u112 Z2058 112),Z6494,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z3015 57),(R Z7212 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4674 u115 115),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1358,Z5541,Z1358,Z1358⟩,⟨(R (R Z2318 u13 13) u46 46),Z6758,(R (R Z2318 u13 13) u46 46),(R (R Z2318 u13 13) u46 46)⟩,⟨Z3412,(R Z7440 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R (R Z4908 u32 32) u96 96),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5696,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2639,Z6912,Z2639,Z2639⟩,⟨Z3645,(R Z7640 u111 111),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3883,(R Z7838 u46 46),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),Z5233,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1937,Z6206,Z1937,Z1937⟩,⟨(R u57 Z2916 57),Z7116,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4406 u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1208 u32 32),(R Z5413 u120 120),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2123 121),Z6570,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7243,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1447,(R (R Z5596 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2416,Z6823,Z2416,Z2416⟩,⟨Z3470,Z7459,Z3470,Z3470⟩⟩,⟨⟨Z887,(R (R Z4956 u91 91) u106 106),Z887,Z887⟩,⟨Z1734,(R (R Z5756 u106 106) u115 115),Z1734,Z1734⟩,⟨(R u53 Z2721 53),(R Z6955 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3713,Z7676,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,Z7689,(R u1 Z5 1)⟩,⟨Z897,Z4968,Z897,Z897⟩,⟨(R Z1760 u106 106),(R (R (R Z5779 u106 106) u115 115) u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2727 53),Z6972,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z169 68),(R Z3986 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1090,(R (R Z5239 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1951,(R Z6224 u111 111),Z1951,Z1951⟩,⟨(R u57 Z2922 57),Z7123,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4428 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1231 u120 120),(R (R (R Z5432 u32 32) u91 91) u96 96),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2138,Z6610,Z2138,Z2138⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7254 u111 111),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u77 Z640 77),(R (R Z4795 u78 78) u120 120),(R u77 Z640 77),(R u77 Z640 77)⟩,⟨(R Z1472 u13 13),(R (R Z5602 u32 32) u96 96),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2421,Z6831,Z2421,Z2421⟩,⟨Z3489,Z7468,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3778,(R Z7720 u111 111),(R u65 Z25 65)⟩,⟨Z940,Z5011,Z940,Z940⟩,⟨Z1813,Z5974,Z1813,Z1813⟩,⟨(R u117 Z2748 117),(R Z7005 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z4118,(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1119,Z5267,Z1119,Z1119⟩,⟨Z1976,(R Z6333 u46 46),Z1976,Z1976⟩,⟨(R u121 Z2944 121),Z7145,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z459,(R (R (R Z4455 u32 32) u96 96) u120 120),Z459,Z459⟩,⟨Z1288,(R Z5462 u91 91),Z1288,Z1288⟩,⟨Z2207,(R Z6674 u46 46),Z2207,Z2207⟩,⟨(R u128 Z3242 128),(R Z7290 u111 111),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R (R (R Z4830 u32 32) u78 78) u96 96),(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨Z1518,(R (R Z5623 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6854,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3548,Z7520,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3828,(R Z7783 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z5102 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1848 68),Z6054,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2786 117),Z7044,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z302,(R (R Z4204 u32 32) u96 96),Z302,Z302⟩,⟨Z1146,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1146,Z1146⟩,⟨(R Z2025 u111 111),Z6422,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R (R Z2998 u106 106) u124 124),Z7191,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z526,(R (R Z4573 u106 106) u120 120),Z526,Z526⟩,⟨Z1335,(R (R (R Z5516 u32 32) u96 96) u115 115),Z1335,Z1335⟩,⟨(R Z2241 u111 111),Z6736,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3357,Z7425,Z3357,Z3357⟩⟩,⟨⟨Z737,(R (R Z4859 u78 78) u106 106),Z737,Z737⟩,⟨Z1567,(R (R Z5652 u32 32) u96 96),Z1567,Z1567⟩,⟨Z2603,Z6894,Z2603,Z2603⟩,⟨Z3594,Z7595,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3868,(R Z7819 u46 46),(R u4 Z152 4)⟩,⟨(R u53 Z1039 53),(R Z5168 u120 120),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 Z1903 117),Z6138,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2846 117),Z7080,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4345 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1179,(R Z5359 u120 120),Z1179,Z1179⟩,⟨(R u112 Z2071 112),Z6513,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u60 Z3072 60),(R Z7223 u46 46),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4740 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u60 Z1398 60),Z5565,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨(R u77 Z2339 77),Z6782,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3420,Z7447,Z3420,Z3420⟩⟩,⟨⟨(R u1 Z814 1),(R Z4927 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z5717,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u60 Z2671 60),Z6934,(R u60 Z2671 60),(R u60 Z2671 60)⟩,⟨Z3675,(R Z7649 u111 111),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3735,(R Z7694 u111 111),(R u1 Z10 1)⟩,⟨Z905,(R (R Z4980 u32 32) u96 96),Z905,Z905⟩,⟨(R Z1764 u106 106),(R Z5802 u115 115),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2732 53),(R Z6979 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z173 68),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1101,(R (R Z5245 u32 32) u96 96),Z1101,Z1101⟩,⟨Z1961,Z6302,Z1961,Z1961⟩,⟨(R u57 Z2929 57),Z7128,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1235,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1235,Z1235⟩,⟨Z2151,Z6630,Z2151,Z2151⟩,⟨(R u128 Z3197 128),(R Z7262 u111 111),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R (R (R Z4803 u78 78) u91 91) u106 106),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨(R u77 Z1481 77),(R (R Z5607 u32 32) u96 96),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u112 Z2491 112),Z6837,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3498,(R Z7476 u111 111),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,(R Z7728 u46 46),(R u65 Z29 65)⟩,⟨(R (R Z967 u91 91) u115 115),(R Z5025 u120 120),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨(R Z1817 u115 115),Z5986,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u53 Z2754 53),Z7017,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z250,(R (R Z4138 u32 32) u96 96),Z250,Z250⟩,⟨Z1123,(R Z5276 u106 106),Z1123,Z1123⟩,⟨Z1984,Z6350,Z1984,Z1984⟩,⟨(R u60 (R u57 Z2948 57) 60),Z7150,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨Z466,(R (R Z4463 u32 32) u96 96),Z466,Z466⟩,⟨Z1302,(R (R Z5484 u91 91) u120 120),Z1302,Z1302⟩,⟨Z2217,(R Z6694 u46 46),Z2217,Z2217⟩,⟨(R u128 (R u112 Z3293 112) 128),Z7402,(R u128 (R u112 Z3293 112) 128),(R u128 (R u112 Z3293 112) 128)⟩⟩,⟨⟨Z712,(R (R (R Z4836 u32 32) u78 78) u96 96),Z712,Z712⟩,⟨Z1531,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1531,Z1531⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6865 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3566,Z7567,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3835,(R Z7792 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5118 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1857 68),(R Z6086 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2805 u120 120),(R Z7050 u111 111),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z316,(R (R Z4262 u32 32) u96 96),Z316,Z316⟩,⟨Z1161,(R Z5330 u106 106),Z1161,Z1161⟩,⟨(R Z2029 u111 111),Z6450,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u60 (R u57 Z3002 57) 60),Z7195,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R Z543 u91 91),Z4592,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1339,Z5521,Z1339,Z1339⟩,⟨(R u60 Z2258 60),Z6740,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3376,(R Z7431 u111 111),Z3376,Z3376⟩⟩,⟨⟨(R u77 Z745 77),(R Z4870 u78 78),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨Z1571,(R Z5659 u120 120),Z1571,Z1571⟩,⟨Z2608,Z6902,Z2608,Z2608⟩,⟨Z3602,(R Z7615 u111 111),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3876,(R Z7824 u111 111),(R u4 Z156 4)⟩,⟨(R u117 Z1056 117),Z5206,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1911 117),(R Z6154 u46 46),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2869,Z7098,Z2869,Z2869⟩⟩,⟨⟨(R u4 Z351 4),(R Z4362 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1186,(R Z5376 u106 106),Z1186,Z1186⟩,⟨(R u57 Z2089 57),Z6538,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7230,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1415 u32 32),(R (R Z5587 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2382,(R Z6790 u111 111),Z2382,Z2382⟩,⟨Z3427,Z7451,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z845 65),Z4935,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),Z5723,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u60 Z2684 60),Z6938,(R u60 Z2684 60),(R u60 Z2684 60)⟩,⟨Z3689,Z7661,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3741,(R Z7702 u111 111),(R u1 Z15 1)⟩,⟨Z914,(R (R Z4985 u32 32) u96 96),Z914,Z914⟩,⟨Z1782,(R Z5824 u120 120),Z1782,Z1782⟩,⟨(R u117 Z2738 117),Z6986,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4042 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1108,Z5250,Z1108,Z1108⟩,⟨Z1966,Z6314,Z1966,Z1966⟩,⟨(R u121 Z2933 121),(R Z7133 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4436 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1250 57),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2161 u46 46),Z6646,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3209,(R Z7274 u46 46),Z3209,Z3209⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R (R Z4811 u78 78) u91 91),(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨Z1500,(R (R (R (R Z5612 u32 32) u96 96) u106 106) u115 115),Z1500,Z1500⟩,⟨(R u128 (R u112 Z2496 112) 128),Z6843,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,⟨Z3505,(R (R Z7483 u46 46) u111 111),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,(R Z7744 u46 46),(R u65 Z33 65)⟩,⟨(R u4 Z973 4),Z5035,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1827 4),Z6006,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2758 53),(R Z7027 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z270,(R Z4171 u115 115),Z270,Z270⟩,⟨Z1127,Z5286,Z1127,Z1127⟩,⟨Z2001,Z6378,Z2001,Z2001⟩,⟨(R u57 Z2952 57),(R Z7160 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4520,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1312,(R (R Z5495 u91 91) u120 120),Z1312,Z1312⟩,⟨Z2225,Z6719,Z2225,Z2225⟩,⟨Z3331,Z7409,Z3331,Z3331⟩⟩,⟨⟨Z722,(R Z4841 u78 78),Z722,Z722⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R (R Z5639 u32 32) u96 96) u120 120),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2582,(R Z6875 u111 111),Z2582,Z2582⟩,⟨Z3572,Z7576,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3841,Z7803,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1863 68),Z6110,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2809 53),Z7071,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z329,(R Z4298 u120 120),Z329,Z329⟩,⟨Z1165,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1165,Z1165⟩,⟨Z2040,(R Z6478 u46 46),Z2040,Z2040⟩,⟨(R u57 Z3012 57),(R Z7199 u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4616,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1346,Z5533,Z1346,Z1346⟩,⟨(R (R Z2292 u106 106) u124 124),Z6746,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3385,Z7437,Z3385,Z3385⟩⟩,⟨⟨(R Z779 u32 32),(R (R (R Z4894 u78 78) u115 115) u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1594,(R Z5675 u115 115),Z1594,Z1594⟩,⟨Z2623,Z6907,Z2623,Z2623⟩,⟨Z3641,Z7634,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3880,(R Z7834 u111 111),(R u68 Z161 68)⟩,⟨(R u117 Z1064 117),(R Z5211 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1919,Z6182,Z1919,Z1919⟩,⟨(R Z2881 u64 64),Z7112,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),Z4380,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1203 u32 32),(R Z5403 u115 115),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2100 57),Z6550,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7238,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4774 u78 78) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5592 u32 32) u96 96),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2413,Z6819,Z2413,Z2413⟩,⟨Z3456,Z7456,Z3456,Z3456⟩⟩,⟨⟨Z864,(R (R (R Z4953 u32 32) u91 91) u96 96),Z864,Z864⟩,⟨Z1720,(R (R Z5743 u115 115) u120 120),Z1720,Z1720⟩,⟨(R (R Z2716 u115 115) u124 124),(R Z6942 u46 46),(R (R Z2716 u115 115) u124 124),(R (R Z2716 u115 115) u124 124)⟩,⟨Z3707,Z7671,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,Z7713,(R u65 Z21 65)⟩,⟨Z924,(R (R Z4990 u32 32) u96 96),Z924,Z924⟩,⟨Z1790,Z5954,Z1790,Z1790⟩,⟨(R u117 Z2743 117),(R Z6997 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z4080,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1115,Z5260,Z1115,Z1115⟩,⟨Z1972,Z6322,Z1972,Z1972⟩,⟨(R u121 Z2938 121),Z7139,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4450 u32 32) u96 96) u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R (R Z5454 u91 91) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2193,(R Z6658 u46 46),Z2193,Z2193⟩,⟨(R Z3233 u64 64),(R Z7283 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z666,(R (R (R Z4826 u32 32) u78 78) u96 96),Z666,Z666⟩,⟨Z1508,(R (R Z5617 u32 32) u96 96),Z1508,Z1508⟩,⟨(R u128 (R u112 Z2500 112) 128),Z6848,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,⟨Z3536,Z7501,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3809,(R (R Z7763 u46 46) u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),Z5072,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1834 4),Z6022,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2762 53),(R Z7034 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4192,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1134,(R Z5299 u120 120),Z1134,Z1134⟩,⟨Z2010,Z6402,Z2010,Z2010⟩,⟨(R u57 Z2956 57),(R (R Z7167 u46 46) u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z515,Z4552,Z515,Z515⟩,⟨Z1326,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1326,Z1326⟩,⟨(R Z2237 u111 111),Z6726,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3351,(R Z7419 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u77 Z732 77),(R (R Z4849 u78 78) u106 106),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨Z1553,(R (R (R Z5645 u32 32) u96 96) u115 115),Z1553,Z1553⟩,⟨Z2599,Z6888,Z2599,Z2599⟩,⟨Z3586,(R Z7584 u46 46),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3860,Z7810,(R u4 Z144 4)⟩,⟨Z1023,Z5136,Z1023,Z1023⟩,⟨(R u53 Z1879 53),Z6125,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2819 53),Z7076,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z334,(R (R (R Z4319 u32 32) u91 91) u96 96),Z334,Z334⟩,⟨Z1174,(R (R (R Z5347 u32 32) u96 96) u115 115),Z1174,Z1174⟩,⟨Z2060,Z6501,Z2060,Z2060⟩,⟨(R u121 Z3037 121),Z7216,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4679 u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1363,(R Z5542 u106 106),Z1363,Z1363⟩,⟨(R (R Z2319 u13 13) u46 46),(R Z6760 u46 46),(R (R Z2319 u13 13) u46 46),(R (R Z2319 u13 13) u46 46)⟩,⟨Z3413,(R Z7441 u111 111),Z3413,Z3413⟩⟩,⟨⟨(R u112 Z791 112),Z4921,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5698 u115 115) u120 120),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2666,(R Z6913 u46 46),Z2666,Z2666⟩,⟨Z3647,Z7641,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3884,(R (R Z7843 u46 46) u111 111),(R u68 Z165 68)⟩,⟨Z1076,(R (R Z5235 u32 32) u96 96),Z1076,Z1076⟩,⟨(R Z1945 u46 46),Z6210,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2917 57),Z7118,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4414,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1209,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1209,Z1209⟩,⟨(R u121 Z2125 121),Z6578,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7244 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z595,(R Z4787 u78 78),Z595,Z595⟩,⟨Z1448,(R (R Z5597 u32 32) u96 96),Z1448,Z1448⟩,⟨Z2417,Z6824,Z2417,Z2417⟩,⟨Z3471,Z7461,Z3471,Z3471⟩⟩,⟨⟨Z888,(R Z4960 u91 91),Z888,Z888⟩,⟨Z1736,(R (R Z5757 u106 106) u120 120),Z1736,Z1736⟩,⟨(R u53 Z2722 53),Z6961,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3716,(R (R Z7682 u46 46) u111 111),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3730,Z7691,(R u1 Z7 1)⟩,⟨Z899,(R Z4969 u106 106),Z899,Z899⟩,⟨Z1761,(R (R Z5785 u106 106) u120 120),Z1761,Z1761⟩,⟨(R u53 Z2728 53),Z6973,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z170 68),(R Z3987 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1093,(R (R Z5241 u32 32) u96 96),Z1093,Z1093⟩,⟨Z1954,Z6226,Z1954,Z1954⟩,⟨(R u57 Z2926 57),(R Z7124 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z384,(R (R (R Z4429 u32 32) u96 96) u106 106),Z384,Z384⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2140,(R Z6614 u46 46),Z2140,Z2140⟩,⟨(R (R Z3182 u46 46) u64 64),Z7259,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u77 Z641 77),(R Z4797 u78 78),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R Z1473 u13 13),(R (R (R Z5603 u32 32) u96 96) u115 115),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R Z2423 u48 48),Z6833,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3491,(R Z7470 u46 46),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,(R Z7723 u46 46),(R u65 Z26 65)⟩,⟨Z942,(R Z5012 u106 106),Z942,Z942⟩,⟨(R Z1814 u115 115),Z5978,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u117 Z2751 117),(R Z7006 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z228,Z4120,Z228,Z228⟩,⟨Z1120,(R Z5268 u106 106),Z1120,Z1120⟩,⟨Z1977,(R Z6334 u46 46),Z1977,Z1977⟩,⟨(R u121 Z2945 121),Z7146,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z461,(R (R (R Z4456 u32 32) u96 96) u120 120),Z461,Z461⟩,⟨Z1290,(R Z5463 u91 91),Z1290,Z1290⟩,⟨Z2210,(R Z6678 u111 111),Z2210,Z2210⟩,⟨(R u128 Z3244 128),Z7399,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z705,(R (R (R Z4832 u32 32) u78 78) u96 96),Z705,Z705⟩,⟨Z1519,(R (R Z5624 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6857,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3550,(R Z7535 u46 46),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3829,(R Z7784 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z5115 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1851 68),Z6070,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2787 117),Z7047,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z303,Z4212,Z303,Z303⟩,⟨Z1151,(R Z5319 u91 91),Z1151,Z1151⟩,⟨Z2026,Z6426,Z2026,Z2026⟩,⟨Z2999,Z7192,Z2999,Z2999⟩⟩,⟨⟨Z532,(R (R Z4574 u106 106) u120 120),Z532,Z532⟩,⟨Z1336,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1336,Z1336⟩,⟨Z2242,Z6737,Z2242,Z2242⟩,⟨Z3359,Z7427,Z3359,Z3359⟩⟩,⟨⟨Z739,(R (R Z4862 u78 78) u106 106),Z739,Z739⟩,⟨Z1568,Z5654,Z1568,Z1568⟩,⟨Z2605,Z6895,Z2605,Z2605⟩,⟨Z3595,Z7599,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3873,(R Z7820 u111 111),(R u4 Z153 4)⟩,⟨(R u53 Z1041 53),(R Z5179 u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1905 117),Z6142,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2847 117),Z7087,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4346 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1180,Z5364,Z1180,Z1180⟩,⟨(R Z2079 u120 120),Z6514,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7224 u111 111),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4741 u78 78) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u60 Z1403 60),(R Z5572 u115 115),(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨(R Z2342 u111 111),Z6784,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3422,Z7448,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z817 1),Z4928,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),Z5719,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u60 Z2677 60),Z6935,(R u60 Z2677 60),(R u60 Z2677 60)⟩,⟨Z3677,(R Z7656 u46 46),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,Z7695,(R u1 Z12 1)⟩,⟨Z908,(R (R (R Z4981 u32 32) u96 96) u106 106),Z908,Z908⟩,⟨Z1765,(R Z5803 u120 120),Z1765,Z1765⟩,⟨(R u53 Z2735 53),Z6980,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1104,(R (R Z5246 u32 32) u96 96),Z1104,Z1104⟩,⟨Z1962,Z6306,Z1962,Z1962⟩,⟨(R u121 Z2930 121),Z7129,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4433 u32 32) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1239 57),(R (R (R (R Z5438 u32 32) u91 91) u96 96) u115 115),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2157 u46 46),Z6634,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u128 Z3198 128),Z7263,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R (R Z4807 u78 78) u91 91),(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨(R u77 Z1485 77),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u128 (R u112 Z2492 112) 128),Z6839,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,⟨Z3500,Z7477,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,(R Z7730 u111 111),(R u65 Z30 65)⟩,⟨(R (R Z968 u91 91) u115 115),Z5028,(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨Z1818,Z5990,Z1818,Z1818⟩,⟨(R u53 Z2755 53),(R Z7018 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z251,(R (R Z4140 u32 32) u96 96),Z251,Z251⟩,⟨Z1124,Z5277,Z1124,Z1124⟩,⟨Z1986,Z6358,Z1986,Z1986⟩,⟨(R u60 (R u57 Z2949 57) 60),(R Z7154 u46 46),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4466 u32 32) u96 96),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1305,(R Z5486 u91 91),Z1305,Z1305⟩,⟨Z2219,(R Z6702 u111 111),Z2219,Z2219⟩,⟨(R u128 (R (R (R Z3312 u96 96) u120 120) u124 124) 128),Z7404,(R u128 (R (R (R Z3312 u96 96) u120 120) u124 124) 128),(R u128 (R (R (R Z3312 u96 96) u120 120) u124 124) 128)⟩⟩,⟨⟨Z713,(R (R (R Z4837 u32 32) u78 78) u96 96),Z713,Z713⟩,⟨Z1533,(R (R Z5630 u32 32) u96 96),Z1533,Z1533⟩,⟨Z2560,(R Z6870 u46 46),Z2560,Z2560⟩,⟨Z3568,Z7568,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3837,(R Z7794 u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z5119 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1859 68),(R Z6090 u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2806,Z7051,Z2806,Z2806⟩⟩,⟨⟨Z317,(R Z4274 u106 106),Z317,Z317⟩,⟨Z1162,(R Z5336 u120 120),Z1162,Z1162⟩,⟨Z2030,Z6462,Z2030,Z2030⟩,⟨(R u60 (R u57 Z3003 57) 60),Z7196,(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R Z544 u91 91),Z4600,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1340,Z5524,Z1340,Z1340⟩,⟨(R Z2264 u48 48),Z6742,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3378,Z7432,Z3378,Z3378⟩⟩,⟨⟨Z748,(R Z4877 u78 78),Z748,Z748⟩,⟨Z1572,Z5661,Z1572,Z1572⟩,⟨Z2609,Z6904,Z2609,Z2609⟩,⟨Z3613,(R Z7619 u46 46),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3877,(R (R Z7827 u46 46) u111 111),(R u4 Z157 4)⟩,⟨(R u117 Z1058 117),Z5207,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1913 117),(R Z6158 u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2872,(R Z7103 u46 46),Z2872,Z2872⟩⟩,⟨⟨(R u4 Z352 4),(R Z4366 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1192,(R (R Z5378 u106 106) u120 120),Z1192,Z1192⟩,⟨(R u57 Z2091 57),Z6542,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7232,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4756 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5588 u32 32) u96 96) u106 106),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 Z2388 112),Z6791,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3428,Z7453,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z849 65),(R Z4937 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,Z5724,Z1706,Z1706⟩,⟨(R (R (R Z2713 u115 115) u120 120) u124 124),Z6939,(R (R (R Z2713 u115 115) u120 120) u124 124),(R (R (R Z2713 u115 115) u120 120) u124 124)⟩,⟨Z3691,(R Z7663 u46 46),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3750,Z7703,(R u1 Z17 1)⟩,⟨Z915,(R (R (R Z4986 u32 32) u96 96) u115 115),Z915,Z915⟩,⟨Z1787,(R (R Z5828 u115 115) u120 120),Z1787,Z1787⟩,⟨(R u117 Z2740 117),(R Z6988 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),(R (R Z4069 u32 32) u96 96),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1110,Z5257,Z1110,Z1110⟩,⟨Z1968,Z6315,Z1968,Z1968⟩,⟨(R u121 Z2934 121),(R Z7134 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4438 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1251 57),(R Z5443 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2162 u46 46),Z6653,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3211,(R Z7275 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u77 Z651 77),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1505,(R (R (R (R Z5613 u32 32) u96 96) u106 106) u120 120),Z1505,Z1505⟩,⟨(R u128 (R u112 Z2497 112) 128),(R Z6844 u46 46),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,⟨Z3527,(R Z7484 u46 46),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,(R Z7755 u46 46),(R u65 Z34 65)⟩,⟨(R u4 Z976 4),(R Z5043 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1828 4),Z6010,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2759 53),(R Z7028 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4174 u120 120),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1128,(R Z5288 u120 120),Z1128,Z1128⟩,⟨Z2003,Z6382,Z2003,Z2003⟩,⟨(R u57 Z2953 57),(R Z7163 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z493,Z4524,Z493,Z493⟩,⟨Z1316,(R (R Z5504 u91 91) u120 120),Z1316,Z1316⟩,⟨Z2230,Z6723,Z2230,Z2230⟩,⟨Z3333,Z7412,Z3333,Z3333⟩⟩,⟨⟨Z723,(R Z4843 u78 78),Z723,Z723⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5641 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2585,(R (R Z6878 u46 46) u111 111),Z2585,Z2585⟩,⟨Z3575,Z7578,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3854,(R Z7804 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5125 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1864 68),Z6114,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2810 53),Z7072,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z330,Z4306,Z330,Z330⟩,⟨Z1167,(R (R Z5343 u32 32) u96 96),Z1167,Z1167⟩,⟨(R Z2052 u48 48),Z6486,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3013 57),Z7200,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4620,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1347,Z5534,Z1347,Z1347⟩,⟨Z2295,Z6752,Z2295,Z2295⟩,⟨Z3386,Z7438,Z3386,Z3386⟩⟩,⟨⟨(R Z780 u48 48),(R (R Z4899 u78 78) u120 120),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1595,(R Z5693 u115 115),Z1595,Z1595⟩,⟨Z2634,Z6909,Z2634,Z2634⟩,⟨Z3642,Z7635,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3881,Z7835,(R u68 Z162 68)⟩,⟨(R u117 Z1065 117),(R (R Z5222 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1924,Z6194,Z1924,Z1924⟩,⟨(R Z2883 u64 64),(R Z7114 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4382 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1205,(R Z5404 u120 120),Z1205,Z1205⟩,⟨(R u57 Z2102 57),(R Z6553 u46 46),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7241,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4780 u78 78) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z5593 u32 32) u96 96) u115 115),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2414,Z6820,Z2414,Z2414⟩,⟨Z3458,(R Z7457 u46 46),Z3458,Z3458⟩⟩,⟨⟨Z882,(R Z4954 u91 91),Z882,Z882⟩,⟨Z1726,(R Z5748 u120 120),Z1726,Z1726⟩,⟨(R (R (R Z2717 u115 115) u120 120) u124 124),(R Z6943 u111 111),(R (R (R Z2717 u115 115) u120 120) u124 124),(R (R (R Z2717 u115 115) u120 120) u124 124)⟩,⟨Z3708,(R Z7674 u46 46),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R Z7714 u46 46),(R u65 Z22 65)⟩,⟨Z926,(R Z4998 u120 120),Z926,Z926⟩,⟨Z1792,Z5958,Z1792,Z1792⟩,⟨(R u117 Z2744 117),(R Z6998 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4084 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1116,(R Z5263 u115 115),Z1116,Z1116⟩,⟨Z1973,Z6326,Z1973,Z1973⟩,⟨(R u121 Z2939 121),(R Z7141 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R (R Z4451 u32 32) u96 96) u115 115),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u121 Z1279 121),(R Z5455 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,(R Z6662 u111 111),Z2194,Z2194⟩,⟨(R Z3234 u64 64),(R Z7284 u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z669,(R (R (R Z4827 u32 32) u78 78) u96 96),Z669,Z669⟩,⟨Z1509,(R (R Z5619 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u112 (R Z2502 u111 111) 112),Z6850,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3538,Z7510,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3823,(R Z7764 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z5075 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1836 4),Z6030,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2763 53),Z7038,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z281,(R (R Z4201 u32 32) u96 96),Z281,Z281⟩,⟨Z1135,Z5302,Z1135,Z1135⟩,⟨Z2016,Z6406,Z2016,Z2016⟩,⟨(R u121 Z2977 121),(R Z7168 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z517,(R Z4556 u106 106),Z517,Z517⟩,⟨Z1328,(R (R Z5512 u32 32) u96 96),Z1328,Z1328⟩,⟨(R Z2238 u111 111),(R Z6727 u46 46),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3352,Z7421,Z3352,Z3352⟩⟩,⟨⟨(R u77 Z733 77),(R Z4850 u78 78),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1564,(R (R (R Z5646 u32 32) u96 96) u115 115),Z1564,Z1564⟩,⟨Z2600,Z6890,Z2600,Z2600⟩,⟨Z3589,Z7586,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3861,(R (R Z7812 u46 46) u111 111),(R u4 Z145 4)⟩,⟨(R u53 Z1027 53),Z5146,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1885 53),Z6126,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2820 53),Z7077,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4322 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1176,(R (R (R Z5348 u32 32) u96 96) u120 120),Z1176,Z1176⟩,⟨(R u112 Z2061 112),Z6502,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R (R Z3050 u91 91) u115 115) u124 124),Z7217,(R (R (R Z3050 u91 91) u115 115) u124 124),(R (R (R Z3050 u91 91) u115 115) u124 124)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4695 u115 115) u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1364,(R Z5543 u106 106),Z1364,Z1364⟩,⟨(R (R Z2320 u13 13) u46 46),(R Z6761 u111 111),(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨Z3415,Z7442,Z3415,Z3415⟩⟩,⟨⟨(R u112 Z793 112),(R Z4922 u91 91),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5700 u115 115),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2667,(R Z6914 u111 111),Z2667,Z2667⟩,⟨Z3651,Z7643,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3885,(R Z7844 u46 46),(R u68 Z166 68)⟩,⟨Z1077,(R (R Z5236 u32 32) u96 96),Z1077,Z1077⟩,⟨Z1947,Z6214,Z1947,Z1947⟩,⟨(R u57 Z2918 57),Z7119,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4422 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1211,(R Z5425 u91 91),Z1211,Z1211⟩,⟨(R u121 Z2126 121),(R Z6586 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3158,(R Z7245 u111 111),Z3158,Z3158⟩⟩,⟨⟨(R u77 Z637 77),(R (R Z4789 u78 78) u106 106),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1469,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1469,Z1469⟩,⟨Z2418,(R Z6825 u46 46),Z2418,Z2418⟩,⟨Z3472,Z7462,Z3472,Z3472⟩⟩,⟨⟨Z890,(R (R Z4961 u91 91) u115 115),Z890,Z890⟩,⟨Z1741,(R Z5759 u106 106),Z1741,Z1741⟩,⟨(R u53 Z2724 53),Z6964,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3718,(R Z7683 u46 46),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3732,Z7692,(R u1 Z8 1)⟩,⟨Z901,Z4973,Z901,Z901⟩,⟨(R Z1762 u106 106),Z5790,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2729 53),Z6976,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z171 68),(R Z3988 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1098,(R (R (R Z5242 u32 32) u96 96) u115 115),Z1098,Z1098⟩,⟨Z1957,Z6294,Z1957,Z1957⟩,⟨(R u57 Z2927 57),(R Z7125 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z387,(R (R (R Z4430 u32 32) u96 96) u106 106),Z387,Z387⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z5434 u32 32) u91 91) u96 96),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2145,(R Z6618 u111 111),Z2145,Z2145⟩,⟨(R Z3183 u46 46),Z7260,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u77 Z644 77),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u77 Z1476 77),(R (R (R Z5604 u32 32) u96 96) u120 120),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R Z2424 u48 48),(R Z6835 u46 46),(R Z2424 u48 48),(R Z2424 u48 48)⟩,⟨Z3493,Z7472,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3782,(R Z7724 u111 111),(R u65 Z27 65)⟩,⟨Z944,(R (R Z5016 u106 106) u115 115),Z944,Z944⟩,⟨(R Z1815 u115 115),Z5982,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u117 Z2752 117),(R Z7012 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z248,(R Z4130 u91 91),Z248,Z248⟩,⟨Z1121,(R Z5269 u106 106),Z1121,Z1121⟩,⟨Z1978,(R Z6338 u111 111),Z1978,Z1978⟩,⟨Z2946,Z7147,Z2946,Z2946⟩⟩,⟨⟨Z462,(R (R Z4461 u32 32) u96 96),Z462,Z462⟩,⟨Z1299,(R (R Z5465 u91 91) u106 106),Z1299,Z1299⟩,⟨Z2212,Z6682,Z2212,Z2212⟩,⟨(R u128 Z3246 128),Z7400,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z710,(R (R (R (R Z4833 u32 32) u78 78) u96 96) u115 115),Z710,Z710⟩,⟨Z1520,(R (R Z5626 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6859 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3563,Z7537,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3830,(R Z7787 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z5116 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1853 68),Z6078,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2788 117),Z7048,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z304,Z4220,Z304,Z304⟩,⟨Z1153,(R (R Z5327 u32 32) u96 96),Z1153,Z1153⟩,⟨(R Z2027 u111 111),(R Z6434 u46 46),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u60 (R u57 Z3000 57) 60),Z7193,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4575 u106 106) u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1337,(R (R Z5519 u32 32) u96 96),Z1337,Z1337⟩,⟨(R u60 Z2245 60),Z6738,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3373,Z7428,Z3373,Z3373⟩⟩,⟨⟨(R u77 Z742 77),(R (R (R Z4863 u78 78) u106 106) u115 115),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1569,Z5657,Z1569,Z1569⟩,⟨Z2606,(R Z6897 u46 46),Z2606,Z2606⟩,⟨Z3596,(R Z7601 u46 46),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3874,Z7821,(R u4 Z154 4)⟩,⟨(R u53 Z1043 53),(R (R Z5183 u115 115) u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1907 117),Z6146,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2848 117),Z7089,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4350 u91 91) u115 115),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1181,(R Z5369 u120 120),Z1181,Z1181⟩,⟨Z2083,(R Z6518 u46 46),Z2083,Z2083⟩,⟨(R (R u60 Z3074 60) u64 64),Z7228,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4742 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u60 Z1404 60),(R Z5573 u120 120),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨(R u112 Z2376 112),Z6787,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3424,(R Z7449 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z840 65),Z4929,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R Z5720 u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u60 Z2680 60),Z6936,(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3683,(R Z7657 u111 111),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3738,Z7699,(R u1 Z13 1)⟩,⟨Z911,(R (R Z4982 u32 32) u96 96),Z911,Z911⟩,⟨Z1770,(R (R Z5807 u115 115) u120 120),Z1770,Z1770⟩,⟨(R u53 Z2736 53),Z6982,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z175,(R (R Z4029 u78 78) u115 115),Z175,Z175⟩,⟨Z1105,(R Z5248 u106 106),Z1105,Z1105⟩,⟨Z1963,Z6310,Z1963,Z1963⟩,⟨(R u121 Z2931 121),Z7131,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4434 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2159 u46 46),(R Z6638 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u128 Z3199 128),(R Z7269 u111 111),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R (R u77 Z648 77) u78 78),(R (R (R Z4808 u78 78) u91 91) u115 115),(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨(R u77 Z1487 77),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u128 (R u112 Z2494 112) 128),Z6840,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,⟨Z3501,(R Z7480 u111 111),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R Z7737 u46 46),(R u65 Z31 65)⟩,⟨(R (R Z969 u91 91) u115 115),Z5030,(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨(R u4 Z1822 4),Z5998,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2756 53),(R Z7019 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z254,Z4143,Z254,Z254⟩,⟨Z1125,(R Z5281 u120 120),Z1125,Z1125⟩,⟨Z1995,Z6362,Z1995,Z1995⟩,⟨(R u60 (R u57 Z2950 57) 60),Z7156,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4468 u32 32) u96 96),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1310,(R Z5487 u91 91),Z1310,Z1310⟩,⟨Z2223,Z6713,Z2223,Z2223⟩,⟨Z3317,Z7405,Z3317,Z3317⟩⟩,⟨⟨Z714,(R (R Z4839 u78 78) u106 106),Z714,Z714⟩,⟨Z1535,(R (R Z5631 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2576,(R Z6871 u111 111),Z2576,Z2576⟩,⟨Z3569,(R Z7574 u46 46),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3839,Z7797,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5121 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1860 68),Z6094,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2807 53),Z7068,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z327,Z4291,Z327,Z327⟩,⟨Z1163,(R (R Z5340 u32 32) u96 96),Z1163,Z1163⟩,⟨Z2033,Z6470,Z2033,Z2033⟩,⟨(R u57 Z3010 57),Z7197,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4604 u115 115),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1342,Z5526,Z1342,Z1342⟩,⟨(R u112 Z2273 112),(R Z6744 u46 46),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3382,Z7434,Z3382,Z3382⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4889 u78 78) u115 115),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1573,(R (R Z5668 u106 106) u120 120),Z1573,Z1573⟩,⟨Z2610,Z6905,Z2610,Z2610⟩,⟨Z3620,(R Z7620 u111 111),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3878,(R Z7828 u46 46),(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1914 117),Z6162,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2878,Z7108,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4369 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1195,Z5388,Z1195,Z1195⟩,⟨(R u57 Z2093 57),Z6546,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7234 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4762 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z5589 u32 32) u96 96),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6798,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3430,Z7454,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z851 65),Z4938,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,Z5726,Z1712,Z1712⟩,⟨(R (R (R Z2714 u115 115) u120 120) u124 124),Z6940,(R (R (R Z2714 u115 115) u120 120) u124 124),(R (R (R Z2714 u115 115) u120 120) u124 124)⟩,⟨Z3692,Z7665,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3754,(R Z7708 u46 46),(R u1 Z18 1)⟩,⟨Z916,(R (R (R Z4987 u32 32) u96 96) u120 120),Z916,Z916⟩,⟨Z1788,(R (R Z5864 u115 115) u120 120),Z1788,Z1788⟩,⟨(R u117 Z2741 117),(R Z6989 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4072 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1113,(R Z5258 u106 106),Z1113,Z1113⟩,⟨Z1969,Z6316,Z1969,Z1969⟩,⟨(R u121 Z2936 121),Z7135,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z4446 u32 32) u96 96),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u121 Z1268 121),(R Z5448 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,Z6654,Z2189,Z2189⟩,⟨Z3231,(R Z7279 u46 46),Z3231,Z3231⟩⟩,⟨⟨Z663,(R Z4814 u78 78),Z663,Z663⟩,⟨Z1506,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1506,Z1506⟩,⟨(R u112 Z2498 112),(R Z6845 u111 111),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3530,(R Z7486 u111 111),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z35,Z3806,(R Z7756 u111 111),Z35⟩,⟨(R u4 Z978 4),(R Z5052 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1831 4),(R Z6014 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2760 53),(R (R Z7031 u46 46) u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4175 u120 120),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1129,Z5291,Z1129,Z1129⟩,⟨Z2004,(R Z6386 u46 46),Z2004,Z2004⟩,⟨(R u57 Z2954 57),(R Z7164 u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z512,(R Z4536 u115 115),Z512,Z512⟩,⟨Z1319,(R (R Z5509 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2235,Z6724,Z2235,Z2235⟩,⟨Z3337,Z7414,Z3337,Z3337⟩⟩,⟨⟨Z724,(R (R Z4845 u78 78) u120 120),Z724,Z724⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5642 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2597,(R Z6879 u46 46),Z2597,Z2597⟩,⟨Z3579,Z7579,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3858,Z7806,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5126 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1871,Z6118,Z1871,Z1871⟩,⟨(R u53 Z2817 53),Z7073,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z332,(R Z4314 u91 91),Z332,Z332⟩,⟨Z1169,(R (R Z5344 u32 32) u96 96),Z1169,Z1169⟩,⟨(R Z2055 u48 48),Z6493,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z3014 57),Z7202,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4632 u115 115),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1349,Z5536,Z1349,Z1349⟩,⟨(R Z2316 u46 46),Z6755,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3388,Z7439,Z3388,Z3388⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R Z4900 u78 78) u120 120),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1599,(R Z5694 u120 120),Z1599,Z1599⟩,⟨Z2635,Z6910,Z2635,Z2635⟩,⟨Z3644,(R Z7639 u46 46),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3882,(R (R Z7837 u46 46) u111 111),(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),(R Z5225 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1928,Z6202,Z1928,Z1928⟩,⟨(R u57 Z2914 57),(R Z7115 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4398,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1207 u32 32),(R (R Z5408 u115 115) u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2121 121),Z6562,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7242,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4782 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z5594 u32 32) u96 96) u120 120),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2415,Z6821,Z2415,Z2415⟩,⟨Z3469,(R Z7458 u111 111),Z3469,Z3469⟩⟩,⟨⟨Z885,(R Z4955 u91 91),Z885,Z885⟩,⟨Z1729,(R Z5755 u106 106),Z1729,Z1729⟩,⟨(R (R Z2718 u120 120) u124 124),Z6944,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3710,(R Z7675 u111 111),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,(R Z7715 u111 111),(R u65 Z23 65)⟩,⟨Z935,(R Z5002 u106 106),Z935,Z935⟩,⟨Z1796,Z5962,Z1796,Z1796⟩,⟨(R u117 Z2745 117),Z6999,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4088,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1117,(R Z5264 u120 120),Z1117,Z1117⟩,⟨Z1974,Z6329,Z1974,Z1974⟩,⟨(R u121 Z2942 121),(R Z7142 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R (R Z4452 u32 32) u96 96) u115 115),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u121 Z1280 121),(R Z5456 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,Z6666,Z2196,Z2196⟩,⟨(R Z3235 u64 64),Z7285,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z674 u13 13) u46 46),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R (R Z674 u13 13) u46 46),(R (R Z674 u13 13) u46 46)⟩,⟨Z1510,(R (R (R Z5620 u32 32) u96 96) u115 115),Z1510,Z1510⟩,⟨Z2507,(R Z6852 u46 46),Z2507,Z2507⟩,⟨Z3546,Z7514,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3826,(R Z7766 u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),Z5079,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1837 4),Z6042,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2784 117),Z7040,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z289,(R (R Z4202 u32 32) u96 96),Z289,Z289⟩,⟨Z1136,(R (R Z5303 u115 115) u120 120),Z1136,Z1136⟩,⟨Z2022,Z6410,Z2022,Z2022⟩,⟨(R u121 Z2979 121),(R Z7170 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z518,(R Z4566 u106 106),Z518,Z518⟩,⟨Z1329,(R (R Z5513 u32 32) u96 96),Z1329,Z1329⟩,⟨Z2239,(R Z6728 u111 111),Z2239,Z2239⟩,⟨Z3353,Z7423,Z3353,Z3353⟩⟩,⟨⟨(R u77 Z734 77),(R Z4853 u78 78),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨Z1565,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1565,Z1565⟩,⟨Z2601,Z6891,Z2601,Z2601⟩,⟨Z3591,Z7588,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3862,(R Z7813 u46 46),(R u4 Z146 4)⟩,⟨(R u53 Z1032 53),Z5159,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1888 53),Z6127,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2821 53),(R Z7078 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4328 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1177,(R (R Z5350 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u112 Z2065 112),Z6506,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u60 Z3062 60),Z7220,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4719 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1367,Z5553,Z1367,Z1367⟩,⟨(R u77 Z2328 77),Z6762,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3417,Z7444,Z3417,Z3417⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4924 u32 32) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5708 u106 106),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u60 Z2668 60),Z6915,(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3671,Z7647,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3886,(R Z7846 u111 111),(R u68 Z167 68)⟩,⟨Z1087,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1087,Z1087⟩,⟨(R Z1948 u46 46),(R Z6218 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2920 57),Z7120,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4423 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1229 u96 96),(R Z5429 u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2128 121),Z6602,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7248,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u77 Z638 77),(R Z4793 u78 78),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨(R Z1470 u13 13),(R (R Z5599 u32 32) u96 96),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2419,Z6827,Z2419,Z2419⟩,⟨Z3475,(R Z7464 u46 46),Z3475,Z3475⟩⟩,⟨⟨Z892,(R Z4965 u91 91),Z892,Z892⟩,⟨Z1744,(R Z5767 u106 106),Z1744,Z1744⟩,⟨(R u53 Z2725 53),(R Z6967 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3719,(R Z7685 u111 111),Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30519 ok30519)
