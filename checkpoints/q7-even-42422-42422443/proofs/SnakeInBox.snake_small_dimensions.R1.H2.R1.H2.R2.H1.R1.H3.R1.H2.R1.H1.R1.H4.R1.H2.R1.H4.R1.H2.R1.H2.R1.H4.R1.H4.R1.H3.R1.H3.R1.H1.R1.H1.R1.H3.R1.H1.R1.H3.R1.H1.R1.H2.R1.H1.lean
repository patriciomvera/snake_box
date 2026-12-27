import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s24510 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3539315) (lf 155659) (lf 155659)) (node (lf 3825606697) (lf 125351037190172) (lf 3825606697) (lf 3825606697)) (node (lf 59928820162573) (lf 9371981930616901648462) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523735119) (lf 792723705108496420) (lf 8523735119) (lf 8523735119))) (node (node (lf 5033385995) (lf 117656670355486) (lf 5033385995) (lf 5033385995)) (node (lf 131403519221903) (lf 116554273030174) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107586579) (lf 1130517865746268182) (lf 6107586579) (lf 6107586579)) (node (lf 8389566565) (lf 8191183122324250886182) (lf 8389566565) (lf 8389566565))) (node (node (lf 1812127763) (lf 8926216250) (lf 1812127763) (lf 1812127763)) (node (lf 3825655861) (lf 954862082686631988) (lf 3825655861) (lf 3825655861)) (node (lf 119311441764505) (lf 124809066807384) (lf 119311441764505) (lf 119311441764505)) (lf 141304358756543)) (node (node (lf 156132597514260) (lf 963864884028997660) (lf 156132597514260) (lf 156132597514260)) (node (lf 55531042021443) (lf 1144039658134208566) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273252903) (lf 846773496498749454) (lf 57731273252903) (lf 57731273252903)) (lf 3408183))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 3959808043) (lf 95661135872030) (lf 3959808043) (lf 3959808043)) (node (lf 121509793800333) (lf 9371972926716181774420) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040730801) (lf 855785095008075832) (lf 16040730801) (lf 16040730801))) (node (node (lf 42334217805837) (lf 94566925942828) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702701) (lf 138546787385374) (lf 11879702701) (lf 11879702701)) (node (lf 121510330785941) (lf 12617777251) (lf 121510330785941) (lf 121510330785941)) (node (lf 8523800663) (lf 7969876246530466807864) (lf 8523800663) (lf 8523800663))) (node (node (lf 83418980840614172431630340) (lf 116557158760532) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124557991190806554) (lf 954862083089530932) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1826911) (lf 124809335472216) (lf 1826911) (lf 1826911)) (lf 3514795)) (node (node (lf 10805772432) (lf 98962489376796) (lf 10805772432) (lf 10805772432)) (node (lf 1630279) (lf 963886874261880890) (lf 1630279) (lf 1630279)) (node (lf 1049465172316979368) (lf 999887088139354132) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3293509))) (node (node (node (lf 1171591) (lf 98964972404764) (lf 1171591) (lf 1171591)) (node (lf 97318390292621) (lf 113254932594718) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929465358) (lf 9372081023002843512934) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974965) (lf 936853186835775550) (lf 974965) (lf 974965))) (node (node (lf 81604190059559036492267526) (lf 1035923580733145134) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339638464533) (lf 94564040261676) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775720983) (lf 1022418281489170468) (lf 52232775720983) (lf 52232775720983)) (node (lf 1693417238545760312) (lf 990910678565584966) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 117657878806662) (lf 125353251864672) (lf 117657878806662) (lf 117657878806662)) (node (lf 4228243487) (lf 138546787074102) (lf 4228243487) (lf 4228243487)) (node (lf 69825364451359) (lf 792721504743063564) (lf 69825364451359) (lf 69825364451359)) (lf 3244303)) (node (node (lf 99517413499043) (lf 112155286781980) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973286983) (lf 125351037239354) (lf 5973286983) (lf 5973286983)) (node (lf 1941675) (lf 103364831658006) (lf 1941675) (lf 1941675)) (lf 3424599))) (node (node (node (lf 1384581) (lf 125353386082332) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488486540) (lf 126450682773534) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125265038) (lf 1022413882368851988) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056439) (lf 140751985180760) (lf 2056439) (lf 2056439))) (node (node (lf 5436219409) (lf 8925954102) (lf 5436219409) (lf 5436219409)) (node (lf 6936804533563976614036) (lf 918829986595946542) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653068439) (lf 1022425978875985968) (lf 135804653068439) (lf 135804653068439)) (lf 141304224522429)) (node (node (lf 14563942553) (lf 3892559900) (lf 14563942553) (lf 14563942553)) (node (lf 4228325425) (lf 1144030862041055286) (lf 4228325425) (lf 4228325425)) (node (lf 811043) (lf 720658413281001486) (lf 811043) (lf 811043)) (lf 3227941)) (node (node (lf 88859811084653856798556166) (lf 113256140750876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638077641) (lf 9371900864724097204300) (lf 15638077641) (lf 15638077641)) (node (lf 8389500973) (lf 855771900465889306) (lf 8389500973) (lf 8389500973)) (lf 3424613)))) (node (node (node (node (lf 548883) (lf 3424633) (lf 548883) (lf 548883)) (node (lf 11879653543) (lf 138546787385372) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082885) (lf 9298122900026426048596) (lf 114912724082885) (lf 114912724082885)) (node (lf 2089199) (lf 140748495519780) (lf 2089199) (lf 2089199))) (node (node (lf 13624254603) (lf 8926265374) (lf 13624254603) (lf 13624254603)) (node (lf 7010555477762724118670) (lf 1135023662652096542) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134467) (lf 1044959918186889238) (lf 14430134467) (lf 14430134467)) (node (lf 7852564533) (lf 1153025969352065062) (lf 7852564533) (lf 7852564533))) (node (node (lf 12013707411) (lf 125353251864634) (lf 12013707411) (lf 12013707411)) (node (lf 466985) (lf 1144013269854765108) (lf 466985) (lf 466985)) (node (lf 119311240331416) (lf 1022435875822960708) (lf 119311240331416) (lf 119311240331416)) (lf 9445881521099734106334)) (node (node (lf 52228882915351) (lf 1135001672419213340) (lf 52228882915351) (lf 52228882915351)) (node (lf 97926681079912863791333380) (lf 963882476215304250) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 855787292823371790) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391803))) (node (node (node (lf 106501) (lf 3408255) (lf 106501) (lf 106501)) (node (lf 11611234443) (lf 963865983540641822) (lf 11611234443) (lf 11611234443)) (node (lf 8117504253868195217548) (lf 117654187360342) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17248919729) (lf 120958628397112) (lf 17248919729) (lf 17248919729))) (node (node (lf 81000834017453136196747268) (lf 1026915281966759980) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 797232803100295312) (lf 1144052852273938462) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 134704738771093) (lf 124807724400708) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986667575) (lf 1153040264211398712) (lf 7986667575) (lf 7986667575))) (node (node (lf 810731505810817156) (lf 116557293027412) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16912982196) (lf 963869282746941492) (lf 16912982196) (lf 16912982196)) (node (lf 53332690034719) (lf 140754334449752) (lf 53332690034719) (lf 53332690034719)) (lf 3211529)) (node (node (lf 11208532131) (lf 1144013269854748700) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 1035944469373550650) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 892971) (lf 7010591491709087449108) (lf 892971) (lf 892971)) (lf 3260743))) (node (node (node (lf 139271) (lf 3624108039) (lf 139271) (lf 139271)) (node (lf 103915728511141) (lf 6442893342) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609573945543) (lf 1022431474018287628) (lf 122609573945543) (lf 122609573945543)) (node (lf 974947) (lf 140750240350270) (lf 974947) (lf 974947))) (node (node (lf 113811198697611) (lf 98964972453940) (lf 113811198697611) (lf 113811198697611)) (node (lf 11363716796102272647188) (lf 918828888426643500) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 103367511432038939215151126) (lf 1022435873675477028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007675) (lf 140752254009424) (lf 1007675) (lf 1007675))) (node (node (lf 5972893719) (lf 1135032459349426276) (lf 5972893719) (lf 5972893719)) (node (lf 34638576148511) (lf 112156226453558) (lf 34638576148511) (lf 34638576148511)) (node (lf 140202699579599) (lf 936836692819181580) (lf 140202699579599) (lf 140202699579599)) (lf 3227925)) (node (node (lf 125906229469349) (lf 6040272924) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047028805) (lf 1035953265466703930) (lf 7047028805) (lf 7047028805)) (node (lf 1958059) (lf 999887088273571862) (lf 1958059) (lf 1958059)) (lf 3391835))) (node (node (node (lf 1646737) (lf 139647037456412) (lf 1646737) (lf 1646737)) (node (lf 34637904994343) (lf 963882476215304222) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396576851988690042896) (lf 1022425976996937748) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056419) (lf 140752387833950) (lf 2056419) (lf 2056419))) (node (node (lf 14026940559) (lf 117656670355510) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424645268) (lf 95663551889454) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076770979996205891734) (lf 1044959919931719728) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9445872513900345131196)) (node (node (lf 50029859676187) (lf 117653515780124) (lf 50029859676187) (lf 50029859676187)) (node (lf 21475344432) (lf 1035945568885194806) (lf 21475344432) (lf 21475344432)) (node (lf 1859747) (lf 7010456380421731205134) (lf 1859747) (lf 1859747)) (lf 3211559)) (node (node (lf 8486285992611741450374) (lf 963886874261880860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107537483) (lf 9371981929517390020684) (lf 6107537483) (lf 6107537483)) (node (lf 1941709) (lf 120957017735194) (lf 1941709) (lf 1941709)) (lf 3424615)))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (node (lf 12416524453) (lf 94561892663326) (lf 12416524453) (lf 12416524453)) (node (lf 112713566560397) (lf 1135023662652145748) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 140748629737510) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 126452897726494) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959783715618958) (lf 1035945568885194782) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972369429) (lf 828747000475746330) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443547861) (lf 1153025970023153712) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161207443) (lf 954875280114745420) (lf 14161207443) (lf 14161207443)) (node (lf 12416614552) (lf 98962086772788) (lf 12416614552) (lf 12416614552)) (node (lf 12765696388194831515674) (lf 124809335324742) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 17249067261)) (node (node (lf 34636696838159) (lf 927837185984806940) (lf 34636696838159) (lf 34636696838159)) (node (lf 117111747322053) (lf 1035940071326974010) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274597) (lf 1153049057485979662) (lf 7047274597) (lf 7047274597)) (lf 3522875))) (node (node (node (lf 1155205) (lf 3539327) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 927840484519739422) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 9372081014206750490710) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638077617) (lf 104466222415934) (lf 15638077617) (lf 15638077617))) (node (node (lf 918813498284261508) (lf 95666437537838) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959873587) (lf 963864884029079596) (lf 3959873587) (lf 3959873587)) (node (lf 8117540287063797563540) (lf 15235514528) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139654554501334) (lf 1044939579771912254) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 1237015) (lf 1144030862511161428) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1144013269855109172) (lf 1564735) (lf 1564735)) (node (lf 69825498701903) (lf 140752723886174) (lf 69825498701903) (lf 69825498701903)) (lf 3326217)) (node (node (lf 12013854883) (lf 116553870131228) (lf 12013854883) (lf 12013854883)) (node (lf 127008023060679) (lf 117654187327546) (lf 127008023060679) (lf 127008023060679)) (node (lf 811083) (lf 140750106034196) (lf 811083) (lf 811083)) (lf 3359055))) (node (node (node (lf 79791760605869320014184452) (lf 3892543495) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304007577741) (lf 139646432886814) (lf 130304007577741) (lf 130304007577741)) (node (lf 113813078204559) (lf 124805308334094) (lf 113813078204559) (lf 113813078204559)) (node (lf 811059) (lf 140750643003460) (lf 811059) (lf 811059))) (node (node (lf 927837190414786694) (lf 963869285229969460) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 103915996995749) (lf 94564443177004) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610110881991) (lf 1022418281623388198) (lf 122610110881991) (lf 122610110881991)) (node (lf 1711436586065756268) (lf 1153049062854688862) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10268893333) (lf 1144040757645852677) (lf 10268893333) (lf 10268893333)) (node (lf 69823216705567) (lf 113255738097718) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690018385) (lf 140748226920460) (lf 53332690018385) (lf 53332690018385)) (lf 3211543)) (node (node (lf 8412526037914533249156) (lf 138546787074076) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512069) (lf 1144052852273938490) (lf 13490512069) (lf 13490512069)) (node (lf 2056363) (lf 855787293360242710) (lf 2056363) (lf 2056363)) (lf 3539291))) (node (node (node (lf 7379454317793767374980) (lf 9060139038) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122169870) (lf 1035940071326973982) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027432137) (lf 140752723279892) (lf 14027432137) (lf 14027432137)) (node (lf 1859763) (lf 7010591500505180471332) (lf 1859763) (lf 1859763))) (node (node (lf 11879587985) (lf 125353251864630) (lf 11879587985) (lf 11879587985)) (node (lf 31339772698647) (lf 1144009971319914542) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 1022425979412856888) (lf 53332287348821) (lf 53332287348821)) (lf 14093884496544902529118)) (node (node (lf 50031738707979) (lf 126450682544156) (lf 50031738707979) (lf 50031738707979)) (node (lf 5570601027) (lf 126450683035702) (lf 5570601027) (lf 5570601027)) (node (lf 107598678076773038304280644) (lf 103364831592462) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3375405)) (node (node (lf 1384489) (lf 1135023662652096540) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 9298113889528636407886) (lf 13758980235) (lf 13758980235)) (node (lf 15906676909) (lf 7010591495007622332442) (lf 15906676909) (lf 15906676909)) (lf 3391851)))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 15637881001) (lf 1026915279751708702) (lf 15637881001) (lf 15637881001)) (node (lf 130306960662733) (lf 1135023662652194900) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040714415) (lf 120958091526192) (lf 16040714415) (lf 16040714415))) (node (node (lf 24740957888523) (lf 139647037456414) (lf 24740957888523) (lf 24740957888523)) (node (lf 3288703017) (lf 125351037190174) (lf 3288703017) (lf 3288703017)) (node (lf 12544308434414017740820) (lf 124805576917028) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974951) (lf 140750106329144) (lf 974951) (lf 974951))) (node (node (lf 1220629) (lf 113258623926350) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909034) (lf 1144013269854797876) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14832795852) (lf 1022435876628267088) (lf 14832795852) (lf 14832795852)) (lf 3260675)) (node (node (lf 10805772432) (lf 927840484519739420) (lf 10805772432) (lf 10805772432)) (node (lf 8412634141899923931268) (lf 113255738097722) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257893) (lf 855771900063236116) (lf 15638257893) (lf 15638257893)) (lf 3440961))) (node (node (node (lf 122887) (lf 2013495303) (lf 122887) (lf 122887)) (node (lf 11068532859376786292748) (lf 98962489376798) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 61029271347279) (lf 139646433230938) (lf 61029271347279) (lf 61029271347279)) (node (lf 1071986469257216176) (lf 14765490336) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1171471) (lf 954858787440328750) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 1135001672419295276) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834291348) (lf 127558583844968) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1693418338862825560) (lf 8191327250706466537534) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 84023517546404981246148614) (lf 1144031961552699399) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8523341883) (lf 117653516009526) (lf 8523341883) (lf 8523341883)) (node (lf 69825364451415) (lf 6051198665889813790732) (lf 69825364451415) (lf 69825364451415)) (lf 3260685)) (node (node (lf 55528894308389) (lf 125351036895260) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466154191170060422) (lf 125351037190202) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958125) (lf 7010456384819777716246) (lf 1958125) (lf 1958125)) (lf 3375445))) (node (node (node (lf 1384583) (lf 117656670355484) (lf 1384583) (lf 1384583)) (node (lf 130304812884109) (lf 117653516009502) (lf 130304812884109) (lf 130304812884109)) (node (lf 131406606491791) (lf 1130517865209397262) (lf 131406606491791) (lf 131406606491791)) (node (lf 2056437) (lf 120960239009872) (lf 2056437) (lf 2056437))) (node (node (lf 3288473615) (lf 1026919680013271092) (lf 3288473615) (lf 3288473615)) (node (lf 103916265447573) (lf 95661404373038) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415255) (lf 1044959919260631078) (lf 135804250415255) (lf 135804250415255)) (lf 1711436586065756268)) (node (node (lf 10805780629) (lf 94560953024540) (lf 10805780629) (lf 10805780629)) (node (lf 1564846) (lf 116554273030198) (lf 1564846) (lf 1564846)) (node (lf 193520556769360) (lf 1153022669072302092) (lf 193520556769360) (lf 193520556769360)) (lf 3490077)) (node (node (lf 56628540153895) (lf 112156226453532) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399365) (lf 954875277631717452) (lf 14027399365) (lf 14027399365)) (node (lf 8389501029) (lf 140752253534230) (lf 8389501029) (lf 8389501029)) (lf 3440993))) (node (node (node (lf 2885787659) (lf 112159246352414) (lf 2885787659) (lf 2885787659)) (node (lf 105015240155303) (lf 1035941170838618142) (lf 105015240155303) (lf 105015240155303)) (node (lf 5839167571) (lf 1022413882503069718) (lf 5839167571) (lf 5839167571)) (node (lf 1024117) (lf 140750106165284) (lf 1024117) (lf 1024117))) (node (node (lf 1543675923) (lf 112159112134714) (lf 1543675923) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 1144009971320176686) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973385241) (lf 120958628094008) (lf 5973385241) (lf 5973385241)) (lf 115457101795695841518534718)) (node (node (lf 1269898) (lf 94561892663324) (lf 1269898) (lf 1269898)) (node (lf 13624713411) (lf 126450683084854) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229092) (lf 999887087736700942) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375413)) (node (node (lf 7046766631) (lf 1035945568885194780) (lf 7046766631) (lf 7046766631)) (node (lf 1679437) (lf 9371909873022863589454) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 8191210137324945391642) (lf 1957999) (lf 1957999)) (lf 3482023))))) (node (node (node (node (node (lf 286731) (lf 3252619) (lf 286731) (lf 286731)) (node (lf 7046832169) (lf 126450683035676) (lf 7046832169) (lf 7046832169)) (node (lf 12249124497688531386436) (lf 9372081009808703979598) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735087) (lf 828752502127525924) (lf 8523735087) (lf 8523735087))) (node (node (lf 9597722763) (lf 117656804573214) (lf 9597722763) (lf 9597722763)) (node (lf 105015105904783) (lf 116554675683358) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430150867) (lf 1022435872735952918) (lf 14430150867) (lf 14430150867)) (node (lf 8389566549) (lf 1153022670817132582) (lf 8389566549) (lf 8389566549))) (node (node (lf 3422773267) (lf 6442926085) (lf 3422773267) (lf 3422773267)) (node (lf 466999) (lf 98962086740020) (lf 466999) (lf 466999)) (node (lf 119311374647496) (lf 15235514556) (lf 119311374647496) (lf 119311374647496)) (lf 140204310388959)) (node (node (lf 156132597514252) (lf 94564040146972) (lf 156132597514252) (lf 156132597514252)) (node (lf 55531042054213) (lf 1144052852273938486) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798918) (lf 7674638246268285353998) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424567))) (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (node (lf 3959775267) (lf 95661404307486) (lf 3959775267) (lf 3959775267)) (node (lf 130305886822541) (lf 9298194957620464107604) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248919785) (lf 882806692772347960) (lf 17248919785) (lf 17248919785))) (node (node (lf 80999653353768227677749252) (lf 918828890909671468) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702673) (lf 139646433230878) (lf 11879702673) (lf 11879702673)) (node (lf 121510599237829) (lf 15235252384) (lf 121510599237829) (lf 121510599237829)) (node (lf 8523800631) (lf 990899682509619256) (lf 8523800631) (lf 8523800631))) (node (node (lf 99516071190675) (lf 116554675683333) (lf 99516071190675) (lf 99516071190675)) (node (lf 139100905971885) (lf 954862083492184116) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690034775) (lf 1022439175700070488) (lf 53332690034775) (lf 53332690034775)) (lf 3547567)) (node (node (lf 10805772432) (lf 1026919677798285340) (lf 10805772432) (lf 10805772432)) (node (lf 56630151028807) (lf 116554273030202) (lf 56630151028807) (lf 56630151028807)) (node (lf 909421) (lf 140748226986004) (lf 909421) (lf 909421)) (lf 3342661))) (node (node (node (lf 1237127) (lf 98965106622492) (lf 1237127) (lf 1237127)) (node (lf 103915460059301) (lf 116553870131230) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644899552838074382) (lf 124805308317708) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 958563) (lf 972881983854805054) (lf 958563) (lf 958563))) (node (node (lf 81605370651179753903570950) (lf 1135002772535476270) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11363716797751741530148) (lf 94564442914860) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 48934106488855) (lf 124807187562532) (lf 48934106488855) (lf 48934106488855)) (node (lf 1024123) (lf 8191327255104513048646) (lf 1024123) (lf 1024123))) (node (node (lf 1253401) (lf 125353386082400) (lf 1253401) (lf 1253401)) (node (lf 8523341871) (lf 139646432919606) (lf 8523341871) (lf 8523341871)) (node (lf 69825364418639) (lf 828750301762093068) (lf 69825364418639) (lf 69825364418639)) (lf 3260687)) (node (node (lf 125905692565667) (lf 113254932627484) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047028807) (lf 126450683084858) (lf 7047028807) (lf 7047028807)) (node (lf 1958115) (lf 855771900197453846) (lf 1958115) (lf 1958115)) (lf 3490135))) (node (node (node (lf 1646725) (lf 126452897726492) (lf 1646725) (lf 1646725)) (node (lf 8707709974640019669132) (lf 138546787074078) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 124807187431444) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 122060555944030) (lf 2023651) (lf 2023651))) (node (node (lf 9731956877) (lf 112159112134710) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424759956) (lf 927837185984905262) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571270) (lf 1022431476434206768) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139104664395965)) (node (node (lf 14564139161) (lf 112155286552604) (lf 14564139161) (lf 14564139161)) (node (lf 175926021652528) (lf 117653784674358) (lf 175926021652528) (lf 175926021652528)) (node (lf 1876195) (lf 7010438366023221690382) (lf 1876195) (lf 1876195)) (lf 3309861)) (node (node (lf 88859811120682653817520134) (lf 1026933971449659420) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638143177) (lf 963882476886474828) (lf 15638143177) (lf 15638143177)) (node (lf 7315497005) (lf 882793498230161434) (lf 7315497005) (lf 7315497005)) (lf 3457381)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 139646433230876) (lf 12416524455) (lf 12416524455)) (node (lf 121510062301387) (lf 9371909876321398472788) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958095) (lf 103365234393126) (lf 1958095) (lf 1958095))) (node (node (lf 10403045515) (lf 125351036698629) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715651750) (lf 117653784674334) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 124805308432410) (lf 14430134419) (lf 14430134419)) (node (lf 16980549861) (lf 1153049059096592422) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161191059) (lf 138547391594554) (lf 14161191059) (lf 14161191059)) (node (lf 466969) (lf 918833285130829876) (lf 466969) (lf 466969)) (node (lf 12765696389844703002698) (lf 140752723673156) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 9445881521099734106302)) (node (node (lf 34636696870927) (lf 1144008871808172060) (lf 34636696870927) (lf 34636696870927)) (node (lf 97926681115943860034904068) (lf 112156226453562) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870068535266394278) (lf 990896381156114446) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440955))) (node (node (node (lf 172037) (lf 3441023) (lf 172037) (lf 172037)) (node (lf 11745452171) (lf 1035923578652311582) (lf 11745452171) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 1144031961552732246) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906513073) (lf 999900283084193848) (lf 15906513073) (lf 15906513073))) (node (node (lf 112709673787531) (lf 1135001673023848492) (lf 112709673787531) (lf 112709673787531)) (node (lf 1466419) (lf 810742494819418156) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 124807858618438) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783975) (lf 140752253812792) (lf 17114783975) (lf 17114783975))) (node (node (lf 954846693886673028) (lf 1026937272199315540) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16912982188) (lf 98962489688116) (lf 16912982188) (lf 16912982188)) (node (lf 53332690001999) (lf 127558584336488) (lf 53332690001999) (lf 53332690001999)) (lf 3227913)) (node (node (lf 11476967587) (lf 3892756508) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 1135023662652096570) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909411) (lf 7231952420594004721684) (lf 909411) (lf 909411)) (lf 3293511))) (node (node (node (lf 204817) (lf 9060139036) (lf 204817) (lf 204817)) (node (lf 97318390243469) (lf 125351036895262) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609573945487) (lf 124809334849548) (lf 122609573945487) (lf 122609573945487)) (node (lf 974931) (lf 936856485370658884) (lf 974931) (lf 974931))) (node (node (lf 783705509597364358) (lf 918833288956182580) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103916265447603) (lf 954857685445673004) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511405016791359471638) (lf 1044959919126413348) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2072827) (lf 140752254074968) (lf 2072827) (lf 2072827))) (node (node (lf 3825410069) (lf 1144039658604183652) (lf 3825410069) (lf 3825410069)) (node (lf 69823216705591) (lf 1026932871938015286) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967029966) (lf 972865489838211084) (lf 14967029966) (lf 14967029966)) (lf 3277077)) (node (node (lf 125906229502117) (lf 6442926108) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973352521) (lf 1135032458745249850) (lf 5973352521) (lf 5973352521)) (node (lf 1859787) (lf 140748227002390) (lf 1859787) (lf 1859787)) (lf 3440987))) (node (node (node (lf 1384601) (lf 94566925828126) (lf 1384601) (lf 1384601)) (node (lf 26941189316623) (lf 112156226453534) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448525) (lf 1022431474555158548) (lf 14027448525) (lf 14027448525)) (node (lf 2056403) (lf 140753058922600) (lf 2056403) (lf 2056403))) (node (node (lf 10805715085) (lf 8926216246) (lf 10805715085) (lf 10805715085)) (node (lf 31339772796951) (lf 95663954542638) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061472918) (lf 140752723509296) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445872513899808129212)) (node (node (lf 50031738724379) (lf 6040043548) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926021652528) (lf 1135024762163740726) (lf 175926021652528) (lf 175926021652528)) (node (lf 1876069) (lf 990876589946519566) (lf 1876069) (lf 1876069)) (lf 3227943)) (node (node (lf 1035920284480454790) (lf 116554273030172) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107553867) (lf 9372081008709192351820) (lf 6107553867) (lf 6107553867)) (node (lf 1941677) (lf 999887088542007322) (lf 1941677) (lf 1941677)) (lf 3457383)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 15637749925) (lf 963864884028997662) (lf 15637749925) (lf 15637749925)) (node (lf 121509793849485) (lf 1144030862041104468) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 103365905481776) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 138546786844677) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 1135024762163740702) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 1130507970409906202) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443547829) (lf 855787295641944120) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013756563) (lf 1026932874152804428) (lf 12013756563) (lf 12013756563)) (node (lf 12416516248) (lf 98962489425972) (lf 12416516248) (lf 12416516248)) (node (lf 104576584825607806998102042) (lf 1022439174492110918) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 17249059068)) (node (node (lf 52228882882575) (lf 95663551791132) (lf 52228882882575) (lf 52228882882575)) (node (lf 125907840344261) (lf 1135019264605519930) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274537) (lf 720658413683654676) (lf 7047274537) (lf 7047274537)) (lf 3350935))) (node (node (node (lf 1220741) (lf 138547391594503) (lf 1220741) (lf 1220741)) (node (lf 59926403915789) (lf 954862082686615582) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 125351037239386) (lf 1695823) (lf 1695823)) (node (lf 17248690353) (lf 107764757299268) (lf 17248690353) (lf 17248690353))) (node (node (lf 7527046280383705464964) (lf 95666437570606) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959840803) (lf 94564040228908) (lf 3959840803) (lf 3959840803)) (node (lf 9003002018649834406036) (lf 16846127264) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986815065) (lf 140750240579646) (lf 7986815065) (lf 7986815065))) (node (node (lf 47832447049751) (lf 117656670388310) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341815) (lf 112155286782006) (lf 4228341815) (lf 4228341815)) (node (lf 53332689936415) (lf 140754334498910) (lf 53332689936415) (lf 53332689936415)) (lf 3178765)) (node (node (lf 12013887651) (lf 117653515976732) (lf 12013887651) (lf 12013887651)) (node (lf 118211393151171) (lf 1035945568885194810) (lf 118211393151171) (lf 118211393151171)) (node (lf 811051) (lf 140752253517844) (lf 811051) (lf 811051)) (lf 3457359))) (node (node (node (lf 1106053) (lf 9060171804) (lf 1106053) (lf 1106053)) (node (lf 103915460010125) (lf 112155286781982) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439694991) (lf 1022413881966198798) (lf 122609439694991) (lf 122609439694991)) (node (lf 679987) (lf 120959567921222) (lf 679987) (lf 679987))) (node (node (lf 927837190347636870) (lf 98964972716084) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 103915996995733) (lf 1144008871808548908) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804653084887) (lf 1022421580158320678) (lf 135804653084887) (lf 135804653084887)) (lf 1711436586065756268)) (node (node (lf 10805780631) (lf 1144040758115811430) (lf 10805780631) (lf 10805780631)) (node (lf 34638307647519) (lf 113256140750902) (lf 34638307647519) (lf 34638307647519)) (node (lf 1585320401457315920) (lf 846766899294666764) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227927)) (node (node (lf 8412526040113556504708) (lf 139646432919580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399367) (lf 7822347340931912024140) (lf 14027399367) (lf 14027399367)) (node (lf 1663147) (lf 990896381692985366) (lf 1663147) (lf 1663147)) (lf 3318163))) (node (node (node (lf 1138699) (lf 8925954078) (lf 1138699) (lf 1138699)) (node (lf 97318524510375) (lf 113255738097694) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027432081) (lf 124805308399638) (lf 14027432081) (lf 14027432081)) (node (lf 1728691) (lf 990893084097576996) (lf 1728691) (lf 1728691))) (node (node (lf 14027071633) (lf 126452763508790) (lf 14027071633) (lf 14027071633)) (node (lf 34638307581975) (lf 7822338317239982850094) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401685) (lf 1022431476971077688) (lf 5973401685) (lf 5973401685)) (lf 14093884496544902529086)) (node (node (lf 10403070090) (lf 138546786844700) (lf 10403070090) (lf 10403070090)) (node (lf 5033746499) (lf 138546787336246) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304280612) (lf 855771899660582926) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457325)) (node (node (lf 2751782949) (lf 1144030862041055260) (lf 2751782949) (lf 2751782949)) (node (lf 13893198019) (lf 9371900865823608832078) (lf 13893198019) (lf 13893198019)) (node (lf 16980484301) (lf 1153022670011826202) (lf 16980484301) (lf 16980484301)) (lf 3441003)))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 1035922479140667422) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 1144030862041153620) (lf 121510062301325) (lf 121510062301325)) (node (lf 17248936169) (lf 1044931881311469616) (lf 17248936169) (lf 17248936169))) (node (node (lf 24740957921293) (lf 783720902088310828) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288702993) (lf 126450683035678) (lf 3288702993) (lf 3288702993)) (node (lf 12544308436063486509076) (lf 124805711134758) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 974935) (lf 990896383974686776) (lf 974935) (lf 974935))) (node (node (lf 46732801187861) (lf 1026933973664432206) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751532957909018) (lf 7822338320538517733428) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16913244372) (lf 124809335406672) (lf 16913244372) (lf 16913244372)) (lf 3293443)) (node (node (lf 10805772432) (lf 954862082686615580) (lf 10805772432) (lf 10805772432)) (node (lf 8412670170696942895236) (lf 113256140750906) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257865) (lf 936836693356052500) (lf 15638257865) (lf 15638257865)) (lf 3522881))) (node (node (node (lf 188423) (lf 9059942428) (lf 188423) (lf 188423)) (node (lf 11068532857727317475340) (lf 1144013269854748702) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 43435743043599) (lf 1135033558256894042) (lf 43435743043599) (lf 43435743043599)) (node (lf 1153052362329948336) (lf 122058408460382) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 43433863553039) (lf 95666437832750) (lf 43433863553039) (lf 43433863553039)) (node (lf 98968060313746) (lf 1144008871808253996) (lf 98968060313746) (lf 98968060313746)) (node (lf 1761367) (lf 17181728928) (lf 1761367) (lf 1761367)) (node (lf 1693418338862825528) (lf 1153040264614051902) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 83573018345606) (lf 8926265434) (lf 83573018345606) (lf 83573018345606)) (node (lf 4228309039) (lf 6040272950) (lf 4228309039) (lf 4228309039)) (node (lf 52232909938719) (lf 720660612170072076) (lf 52232909938719) (lf 52232909938719)) (lf 3293453)) (node (node (lf 55528894341157) (lf 126450682740764) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489772093574) (lf 126450683035706) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941731) (lf 990876590483390486) (lf 1941731) (lf 1941731)) (lf 3391829))) (node (node (node (lf 1646727) (lf 117656804573212) (lf 1646727) (lf 1646727)) (node (lf 6936768500368374268044) (lf 6040272926) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297862) (lf 124809334865934) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007267) (lf 140751448309840) (lf 2007267) (lf 2007267))) (node (node (lf 5435957263) (lf 1035926879268028468) (lf 5435957263) (lf 5435957263)) (node (lf 101716973625493) (lf 95663551856686) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631495) (lf 1022418282294476848) (lf 122609976631495) (lf 122609976631495)) (lf 141304224719069)) (node (node (lf 12416393365) (lf 95660598870044) (lf 12416393365) (lf 12416393365)) (node (lf 2080959) (lf 116554675683382) (lf 2080959) (lf 2080959)) (node (lf 827491) (lf 855787292689154060) (lf 827491) (lf 827491)) (lf 3522845)) (node (node (lf 56628540137507) (lf 112156629106716) (lf 56628540137507) (lf 56628540137507)) (node (lf 14564270277) (lf 8412670172889455689804) (lf 14564270277) (lf 14564270277)) (node (lf 7315693645) (lf 738678310154043418) (lf 7315693645) (lf 7315693645)) (lf 3490145))) (node (node (node (lf 5033271307) (lf 113258623778846) (lf 5033271307) (lf 5033271307)) (node (lf 97318524477583) (lf 1135020364117164062) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107603027) (lf 1022421579084578838) (lf 6107603027) (lf 6107603027)) (node (lf 958565) (lf 1153049058962374692) (lf 958565) (lf 958565))) (node (node (lf 1812111379) (lf 113258623778874) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407757334) (lf 1135002771931267118) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288969) (lf 138003474743352) (lf 6510288969) (lf 6510288969)) (lf 141304358953183)) (node (node (lf 10403070090) (lf 918828887084204060) (lf 10403070090) (lf 10403070090)) (node (lf 14161633475) (lf 138546787385398) (lf 14161633475) (lf 14161633475)) (node (lf 8707908163813707907236) (lf 1044923084010487822) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3424565)) (node (node (lf 3288670245) (lf 1135024762163740700) (lf 3288670245) (lf 3288670245)) (node (lf 44535388921869) (lf 113256140849230) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735143) (lf 8191327230915257237530) (lf 8523735143) (lf 8523735143)) (lf 3359091))))) (node (node (node (node (node (lf 548875) (lf 3375481) (lf 548875) (lf 548875)) (node (lf 7046897705) (lf 138546787336220) (lf 7046897705) (lf 7046897705)) (node (lf 12249124497688531386380) (lf 963886874530332756) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449731119) (lf 103365100175396) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403029131) (lf 8926216222) (lf 10403029131) (lf 10403029131)) (node (lf 131403384938639) (lf 1026937269984591902) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916739) (lf 124809334931478) (lf 14295916739) (lf 14295916739)) (node (lf 8389566517) (lf 855787294433984550) (lf 8389566517) (lf 8389566517))) (node (node (lf 10134659219) (lf 8926265402) (lf 10134659219) (lf 10134659219)) (node (lf 3825655833) (lf 98962489393204) (lf 3825655833) (lf 3825655833)) (node (lf 119311374647448) (lf 127558584074344) (lf 119311374647448) (lf 119311374647448)) (lf 140204310257855)) (node (node (lf 17044242358287) (lf 94564442800156) (lf 17044242358287) (lf 17044242358287)) (node (lf 55531042086981) (lf 927853678659469370) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 1153018271159943182) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473719))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 918829986595848222) (lf 11745468587) (lf 11745468587)) (node (lf 130306960629901) (lf 9371981933915436531796) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906709713) (lf 936849888300892216) (lf 15906709713) (lf 15906709713))) (node (node (lf 81000833945388945089052676) (lf 927836090164428844) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879686313) (lf 1035953265466703902) (lf 11879686313) (lf 11879686313)) (node (lf 121510599237781) (lf 16845865120) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986798679) (lf 1153029269094957112) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136283283) (lf 116557158809684) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685050028) (lf 9298113875234985246772) (lf 12685050028) (lf 12685050028)) (node (lf 53332690034767) (lf 1044959922616074328) (lf 53332690034767) (lf 53332690034767)) (lf 3383707)) (node (node (lf 2617548835) (lf 1035926877187244060) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 116554675683386) (lf 56630687948871) (lf 56630687948871)) (node (lf 893027) (lf 7231862348601457147924) (lf 893027) (lf 893027)) (lf 3211591))) (node (node (node (lf 1368199) (lf 3624108037) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 117653515976734) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609573945547) (lf 1022408384273760268) (lf 122609573945547) (lf 122609573945547)) (node (lf 958547) (lf 120959031050302) (lf 958547) (lf 958547))) (node (node (lf 81605370723237347941498886) (lf 1144009971790233646) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11363716797751741530132) (lf 1026915279751823404) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 52232641372183) (lf 1022425978070679588) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040507) (lf 1153043563685855302) (lf 1040507) (lf 1040507))) (node (node (lf 1677910037) (lf 138547391594592) (lf 1677910037) (lf 1677910037)) (node (lf 8523341855) (lf 954875276826345526) (lf 8523341855) (lf 8523341855)) (node (lf 69825364418591) (lf 103364831576076) (lf 69825364418591) (lf 69825364418591)) (lf 3326223)) (node (node (lf 125906229436579) (lf 116553870163996) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416069) (lf 138546787385402) (lf 5436416069) (lf 5436416069)) (node (lf 2056431) (lf 936836693490270230) (lf 2056431) (lf 2056431)) (lf 3277145))) (node (node (node (lf 1253521) (lf 138547391594524) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488437388) (lf 139646432919582) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750412365) (lf 1022424877485293588) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023635) (lf 127558114082920) (lf 2023635) (lf 2023635))) (node (node (lf 10805715087) (lf 113258623778870) (lf 10805715087) (lf 10805715087)) (node (lf 9002839869819446395028) (lf 954858784151781422) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8191327264458147414166) (lf 1022435874480783408) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 139104127525053)) (node (node (lf 1269787) (lf 113254932398108) (lf 1269787) (lf 1269787)) (node (lf 175926021652528) (lf 117654187327542) (lf 175926021652528) (lf 175926021652528)) (node (lf 1892579) (lf 990874390923231246) (lf 1892579) (lf 1892579)) (lf 3326245)) (node (node (lf 127005338427555) (lf 1035941170838618140) (lf 127005338427555) (lf 127005338427555)) (node (lf 1663051) (lf 112156629221452) (lf 1663051) (lf 1663051)) (node (lf 1941733) (lf 936836693758705690) (lf 1941733) (lf 1941733)) (lf 3359079)))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 1138821) (lf 1138821)) (node (lf 15637749927) (lf 1144052852273938460) (lf 15637749927) (lf 15637749927)) (node (lf 114912724082829) (lf 116554675732564) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958063) (lf 855775199403425830) (lf 1958063) (lf 1958063))) (node (node (lf 11476787339) (lf 125353251864606) (lf 11476787339) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 117654187327518) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1744981) (lf 137999447965722) (lf 1744981) (lf 1744981)) (node (lf 16980549845) (lf 1153022671488221232) (lf 16980549845) (lf 16980549845))) (node (node (lf 10403111059) (lf 139646903238714) (lf 10403111059) (lf 10403111059)) (node (lf 101716906541208) (lf 954862082686664756) (lf 101716906541208) (lf 101716906541208)) (node (lf 12765696389844703002650) (lf 140754334285892) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 9445881521099197104318)) (node (node (lf 52228882915343) (lf 95661135872028) (lf 52228882915343) (lf 52228882915343)) (node (lf 117111747289283) (lf 112156629106746) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870067985174806694) (lf 8191210130727875624974) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473723))) (node (node (node (lf 303109) (lf 3473791) (lf 303109) (lf 303109)) (node (lf 1417261) (lf 98959670804510) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 1144031961552781398) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17248886993) (lf 1044936279357980728) (lf 17248886993) (lf 17248886993))) (node (node (lf 112711552835723) (lf 1144008872278605868) (lf 112711552835723) (lf 112711552835723)) (node (lf 3691421747) (lf 94561892745260) (lf 3691421747) (lf 3691421747)) (node (lf 134705007206549) (lf 124808529707088) (lf 134705007206549) (lf 134705007206549)) (node (lf 17114783959) (lf 1153049060304551992) (lf 17114783959) (lf 17114783959))) (node (node (lf 954862087049461892) (lf 1035944471454072916) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 138551150149804) (lf 1026919677798645812) (lf 138551150149804) (lf 138551150149804)) (node (lf 69825498701911) (lf 17181728988) (lf 69825498701911) (lf 69825498701911)) (lf 3260681)) (node (node (lf 12013838499) (lf 112155286749212) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 1144030862041055290) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909387) (lf 990893083023835156) (lf 909387) (lf 909387)) (lf 3342663))) (node (node (node (lf 335889) (lf 3892543493) (lf 335889) (lf 335889)) (node (lf 103915728511117) (lf 126450682740766) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405666967695) (lf 140752723214348) (lf 131405666967695) (lf 131405666967695)) (node (lf 974899) (lf 972885282389688388) (lf 974899) (lf 974899))) (node (node (lf 927820697673220230) (lf 927840488210939956) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 101716973740197) (lf 8412670155297269645356) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038389123694614) (lf 140752723410980) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2089211) (lf 140752388325470) (lf 2089211) (lf 2089211))) (node (node (lf 5972893717) (lf 1144039658738401380) (lf 5972893717) (lf 5972893717)) (node (lf 34638576082975) (lf 1135019264605519926) (lf 34638576082975) (lf 34638576082975)) (node (lf 17047478486) (lf 120957017620492) (lf 17047478486) (lf 17047478486)) (lf 3293461)) (node (node (lf 6641602578041397330052) (lf 125351036928028) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047094345) (lf 1135033558256894010) (lf 7047094345) (lf 7047094345)) (node (lf 1859755) (lf 846767999477399574) (lf 1859755) (lf 1859755)) (lf 3473755))) (node (node (node (lf 1646745) (lf 98964972404766) (lf 1646745) (lf 1646745)) (node (lf 34637904994319) (lf 112156629106718) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858316945) (lf 124809334915092) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056371) (lf 1153012775078117412) (lf 2056371) (lf 2056371))) (node (node (lf 11879456909) (lf 6040240135) (lf 11879456909) (lf 11879456909)) (node (lf 34638441930791) (lf 1026916379263451182) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798001593970114710) (lf 124807187726392) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9335178535360133824700)) (node (node (lf 50031738740763) (lf 6442696732) (lf 50031738740763) (lf 50031738740763)) (node (lf 21475295280) (lf 6443188278) (lf 21475295280) (lf 21475295280)) (node (lf 57731139018789) (lf 792721504877281294) (lf 57731139018789) (lf 57731139018789)) (lf 3260711)) (node (node (lf 1035923583082487942) (lf 116554675683356) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13893214411) (lf 954876377143345230) (lf 13893214411) (lf 13893214411)) (node (lf 16980484325) (lf 1044923084815794202) (lf 16980484325) (lf 16980484325)) (lf 3506535)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 12416589993) (lf 94564040146974) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301381) (lf 1026937269984690260) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718415) (lf 882802294725836848) (lf 17114718415) (lf 17114718415))) (node (node (lf 7453250302387237781643) (lf 138547391594526) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450033) (lf 1144031961552699422) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486623812) (lf 1130517866014703642) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16443416757) (lf 120958897029176) (lf 16443416757) (lf 16443416757))) (node (node (lf 14161240211) (lf 963883578881130574) (lf 14161240211) (lf 14161240211)) (node (lf 101716906541208) (lf 1035926877187293236) (lf 101716906541208) (lf 101716906541208)) (node (lf 139103053717709) (lf 1044959921408114758) (lf 139103053717709) (lf 139103053717709)) (lf 3162371)) (node (node (lf 52231030431767) (lf 98959670804508) (lf 52231030431767) (lf 52231030431767)) (node (lf 125908377247941) (lf 1144026463994478650) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258185) (lf 828750302298963988) (lf 7047258185) (lf 7047258185)) (lf 3375425))) (node (node (node (lf 1351813) (lf 2013495301) (lf 1351813) (lf 1351813)) (node (lf 11068262641749675245580) (lf 963869282075574302) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52232238784583) (lf 126450683084890) (lf 52232238784583) (lf 52232238784583)) (node (lf 1153052362330144976) (lf 114361827065936) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 918828891447050372) (lf 918829990421299246) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3959840787) (lf 94564442882092) (lf 3959840787) (lf 3959840787)) (node (lf 9002984002601856041108) (lf 124809469231198) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986815033) (lf 972885284268736580) (lf 7986815033) (lf 7986815033))) (node (node (lf 84022336846697872777953286) (lf 1035945571099918422) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228341807) (lf 113254932627510) (lf 4228341807) (lf 4228341807)) (node (lf 69825498701855) (lf 140753059471464) (lf 69825498701855) (lf 69825498701855)) (lf 3195149)) (node (node (lf 1351717) (lf 6040240156) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 1135024762163740730) (lf 127008023109831) (lf 127008023109831)) (node (lf 614443) (lf 1153049057888632852) (lf 614443) (lf 614443)) (lf 3490127))) (node (node (node (lf 1187975) (lf 113258623778844) (lf 1187975) (lf 1187975)) (node (lf 130304812884133) (lf 113254932627486) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609439662223) (lf 1022421578547707918) (lf 122609439662223) (lf 122609439662223)) (node (lf 111830139851395718072385586) (lf 140750777221190) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187857) (lf 98962489376773) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 1144008871808598060) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881943) (lf 1022431475763118118) (lf 122610110881943) (lf 122610110881943)) (lf 208915598884980)) (node (node (lf 12416393367) (lf 1144040757645852679) (lf 12416393367) (lf 12416393367)) (node (lf 69823216672815) (lf 1135020364117164086) (lf 69823216672815) (lf 69823216672815)) (node (lf 193520556818520) (lf 7010591487311040937996) (lf 193520556818520) (lf 193520556818520)) (lf 3277079)) (node (node (lf 1368103) (lf 954875276826345500) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 7896161338824648720460) (lf 14564270279) (lf 14564270279)) (node (lf 9224444023323630321834) (lf 8191210135125922136086) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3375457))) (node (node (node (lf 1006739467) (lf 9060171806) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155307) (lf 113256140750878) (lf 105015240155307) (lf 105015240155307)) (node (lf 941365585509941392) (lf 1022407285433204758) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 9224480056518695862450) (lf 1153022670682914852) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14027202705) (lf 138547391594550) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855654) (lf 954858784957300782) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288983) (lf 120958627897400) (lf 6510288983) (lf 6510288983)) (lf 14093884496544902398014)) (node (node (lf 10403070090) (lf 139646432690204) (lf 10403070090) (lf 10403070090)) (node (lf 5570617411) (lf 139646433181750) (lf 5570617411) (lf 5570617411)) (node (lf 107598678076771388835266596) (lf 936836692953399310) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457327)) (node (node (lf 3288670247) (lf 117653784674332) (lf 3288670247) (lf 3288670247)) (node (lf 13893197963) (lf 963883575995449422) (lf 13893197963) (lf 13893197963)) (node (lf 16980484269) (lf 855787293628678170) (lf 16980484269) (lf 16980484269)) (lf 3457387)))) (node (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 1135001672419213342) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323533) (lf 8486529211176512684116) (lf 130306155323533) (lf 130306155323533)) (node (lf 17248936145) (lf 140749300826160) (lf 17248936145) (lf 17248936145))) (node (node (lf 42333143965709) (lf 810742499852582956) (lf 42333143965709) (lf 42333143965709)) (node (lf 11215841098488869093392) (lf 138546787336222) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307530389) (lf 124806382223408) (lf 119311307530389) (lf 119311307530389)) (node (lf 974903) (lf 8191210153817619808312) (lf 974903) (lf 974903))) (node (node (lf 83417800140907063963435012) (lf 1135020364721520718) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11585104751532957843482) (lf 918833286473154612) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16913244364) (lf 1130525566220091472) (lf 16913244364) (lf 16913244364)) (lf 3326211)) (node (node (lf 1319064) (lf 963869282075574300) (lf 1319064) (lf 1319064)) (node (lf 8412670172895966150788) (lf 1035941170838618170) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241481) (lf 972865490375082004) (lf 15638241481) (lf 15638241481)) (lf 3547567))) (node (node (node (lf 319495) (lf 94566925828124) (lf 319495) (lf 319495)) (node (lf 11068532859376786243596) (lf 3892756510) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 52232104501263) (lf 1144040757645852762) (lf 52232104501263) (lf 52232104501263)) (node (lf 1153052362061512880) (lf 127555966599272) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 43433863536651) (lf 95666437881902) (lf 43433863536651) (lf 43433863536651)) (node (lf 1482805) (lf 918828887084318764) (lf 1482805) (lf 1482805)) (node (lf 48934106587159) (lf 17181925536) (lf 48934106587159) (lf 48934106587159)) (node (lf 1693418338862694456) (lf 140752253861950) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 963853893275631750) (lf 125353251864666) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228309023) (lf 6442926134) (lf 4228309023) (lf 4228309023)) (node (lf 69825364451407) (lf 846761401736445964) (lf 69825364451407) (lf 69825364451407)) (lf 3162383)) (node (node (lf 88253503491431971867082756) (lf 138546787041308) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4899528773) (lf 138546787336250) (lf 4899528773) (lf 4899528773)) (node (lf 2056429) (lf 747685509140365334) (lf 2056429) (lf 2056429)) (lf 3424597))) (node (node (node (lf 1187973) (lf 8926216220) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488486564) (lf 6442926110) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781587041621250719886) (lf 124805308383252) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007251) (lf 120960775880792) (lf 2007251) (lf 2007251))) (node (node (lf 3288473613) (lf 1135006071070359604) (lf 3288473613) (lf 3288473613)) (node (lf 134702591025317) (lf 95663954509870) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068487) (lf 1022421580829409328) (lf 135804653068487) (lf 135804653068487)) (lf 141304224719037)) (node (node (lf 14563877013) (lf 98959536406556) (lf 14563877013) (lf 14563877013)) (node (lf 17047216302) (lf 1026937269984591926) (lf 17047216302) (lf 17047216302)) (node (lf 843875) (lf 140752253452300) (lf 843875) (lf 843875)) (lf 3178789)) (node (node (lf 56628540203047) (lf 954876376337989660) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012101) (lf 8486457149184428113996) (lf 15638012101) (lf 15638012101)) (node (lf 7315693613) (lf 828750302701617178) (lf 7315693613) (lf 7315693613)) (lf 3514795))) (node (node (node (lf 1812062219) (lf 113258757996574) (lf 1812062219) (lf 1812062219)) (node (lf 105015240155279) (lf 1144027563506122782) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107619411) (lf 1022425977131155478) (lf 6107619411) (lf 6107619411)) (node (lf 958549) (lf 846773498109362214) (lf 958549) (lf 958549))) (node (node (lf 3422724115) (lf 116557158711354) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 9371981913024715604014) (lf 1515577) (lf 1515577)) (node (lf 103971162662587912732344344) (lf 1044959920468590648) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 141304358953151)) (node (node (lf 10403070090) (lf 927836086473162780) (lf 10403070090) (lf 10403070090)) (node (lf 8338874188302428700867) (lf 139646433230902) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 140748226936846) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522869)) (node (node (lf 3825541157) (lf 1144031961552699420) (lf 3825541157) (lf 3825541157)) (node (lf 42336231399437) (lf 1144027563506221134) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927759) (lf 1153040262198132762) (lf 7449927759) (lf 7449927759)) (lf 3391859))))) (node (node (node (node (node (lf 286739) (lf 3408249) (lf 286739) (lf 286739)) (node (lf 11342766245) (lf 139646433181724) (lf 11342766245) (lf 11342766245)) (node (lf 12249124496039062568972) (lf 963886874932985940) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958119) (lf 882795697656070180) (lf 1958119) (lf 1958119))) (node (node (lf 11476770955) (lf 9060433950) (lf 11476770955) (lf 11476770955)) (node (lf 131404458745999) (lf 1035944469373550622) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916691) (lf 1022439171270885398) (lf 14295916691) (lf 14295916691)) (node (lf 7852564565) (lf 8191210143922015158310) (lf 7852564565) (lf 7852564565))) (node (node (lf 10403094675) (lf 6442926087) (lf 10403094675) (lf 10403094675)) (node (lf 466997) (lf 1026919677798301748) (lf 466997) (lf 466997)) (node (lf 119311374549144) (lf 1022425980218163268) (lf 119311374549144) (lf 119311374549144)) (lf 140203773386943)) (node (node (lf 34636696870935) (lf 1026915279751708700) (lf 34636696870935) (lf 34636696870935)) (node (lf 97926090784102505085681668) (lf 954875276826345530) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563297027211302) (lf 7010591488410552565774) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359035))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 11611234467) (lf 954858784151683102) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898132676) (lf 9372081013107238862932) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248919761) (lf 972878685319921720) (lf 17248919761) (lf 17248919761))) (node (node (lf 81000834017446539126980612) (lf 94566926204972) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686289) (lf 1144039658134208542) (lf 11879686289) (lf 11879686289)) (node (lf 119311307415701) (lf 124807321747518) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798647) (lf 990910677626060856) (lf 7986798647) (lf 7986798647))) (node (node (lf 117110136316053) (lf 116554675683335) (lf 117110136316053) (lf 117110136316053)) (node (lf 138551150149804) (lf 963869282344288308) (lf 138551150149804) (lf 138551150149804)) (node (lf 69825498701915) (lf 140752723837016) (lf 69825498701915) (lf 69825498701915)) (lf 3178761)) (node (node (lf 2886000675) (lf 1135006070465789980) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 1026937269984591930) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893003) (lf 990882087907393556) (lf 893003) (lf 893003)) (lf 3227975))) (node (node (node (lf 1630343) (lf 8925921308) (lf 1630343) (lf 1630343)) (node (lf 103915460059277) (lf 6040240158) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858300559) (lf 1022413881831981068) (lf 114912858300559) (lf 114912858300559)) (node (lf 958515) (lf 999903581619077182) (lf 958515) (lf 958515))) (node (node (lf 113811198713999) (lf 98964972421172) (lf 113811198713999) (lf 113811198713999)) (node (lf 93091568007182266614972436) (lf 7822338316140471222316) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103367511432038939215151174) (lf 1022431475628900388) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007707) (lf 1153049061244076102) (lf 1007707) (lf 1007707))) (node (node (lf 3825410071) (lf 1035953267547095140) (lf 3825410071) (lf 3825410071)) (node (lf 34638576148527) (lf 963882476215304246) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364353055) (lf 855771899526365196) (lf 69825364353055) (lf 69825364353055)) (lf 3195157)) (node (node (lf 99517413531813) (lf 117653516009500) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973286981) (lf 139646433230906) (lf 5973286981) (lf 5973286981)) (node (lf 1958091) (lf 120957017702422) (lf 1958091) (lf 1958091)) (lf 3359067))) (node (node (node (lf 1384593) (lf 138547525812252) (lf 1384593) (lf 1384593)) (node (lf 1433647) (lf 954875276826345502) (lf 1433647) (lf 1433647)) (node (lf 44535523155985) (lf 1130511268542185492) (lf 44535523155985) (lf 44535523155985)) (node (lf 2023603) (lf 17181671584) (lf 2023603) (lf 2023603))) (node (node (lf 11879456911) (lf 116557158711350) (lf 11879456911) (lf 11879456911)) (node (lf 9002857884217955877012) (lf 963865983540740142) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 124809335144496) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9445872513900345131228)) (node (node (lf 32437673631771) (lf 116553869934620) (lf 32437673631771) (lf 32437673631771)) (node (lf 21475344440) (lf 1026938369496236086) (lf 21475344440) (lf 21475344440)) (node (lf 1859779) (lf 720660612304289806) (lf 1859779) (lf 1859779)) (lf 3162407)) (node (node (lf 783718705347707014) (lf 1135020364117164060) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5302231115) (lf 1144026463994642508) (lf 5302231115) (lf 5302231115)) (node (lf 2072813) (lf 972865490777735194) (lf 2072813) (lf 2072813)) (lf 3408231)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (node (lf 11879653541) (lf 94561624227870) (lf 11879653541) (lf 11879653541)) (node (lf 121509793849541) (lf 1026937269984641108) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114718439) (lf 1044926383753330726) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624270987) (lf 125351036698631) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651726) (lf 1026938369496236062) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48933972369477) (lf 1022413882771505178) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980549813) (lf 855787295105073200) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013723795) (lf 927853682350473292) (lf 12013723795) (lf 12013723795)) (node (lf 12416614568) (lf 963869282075623476) (lf 12416614568) (lf 12416614568)) (node (lf 12765696389844702937114) (lf 1022435875957178438) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 9408965512754617893054)) (node (node (lf 52231030431771) (lf 95661404307484) (lf 52231030431771) (lf 52231030431771)) (node (lf 125907840311491) (lf 1026932871938015290) (lf 125907840311491) (lf 125907840311491)) (node (lf 1908841) (lf 1153025967741452302) (lf 1908841) (lf 1908841)) (lf 3506491))) (node (node (node (lf 565253) (lf 3506559) (lf 565253) (lf 565253)) (node (lf 24741897609229) (lf 98959939239966) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 8486529212276024311894) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248886961) (lf 140749837697080) (lf 17248886961) (lf 17248886961))) (node (node (lf 774698310208405636) (lf 810743599364210734) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959857203) (lf 927836086473244716) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834406084) (lf 124809066578008) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781975) (lf 882809993186279486) (lf 16577781975) (lf 16577781975))) (node (node (lf 954862087250813060) (lf 1135023663256404052) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 138551150149804) (lf 1035926877187604532) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332690001951) (lf 17181925596) (lf 53332690001951) (lf 53332690001951)) (lf 3293449)) (node (node (lf 11476983971) (lf 113254932594716) (lf 11476983971) (lf 11476983971)) (node (lf 118211393167559) (lf 117653784674362) (lf 118211393167559) (lf 118211393167559)) (node (lf 909355) (lf 1153022669609173012) (lf 909355) (lf 909355)) (lf 3457357))) (node (node (node (lf 598033) (lf 8925954076) (lf 598033) (lf 598033)) (node (lf 130304812916909) (lf 138546787041310) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609439695047) (lf 1022399588314824718) (lf 122609439695047) (lf 122609439695047)) (node (lf 811091) (lf 120959433703492) (lf 811091) (lf 811091))) (node (node (lf 7600842263877932630150) (lf 954862085975212084) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101716973740181) (lf 963864884700430380) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110882003) (lf 1022413883576811558) (lf 122610110882003) (lf 122610110882003)) (node (lf 2072701) (lf 140753059414120) (lf 2072701) (lf 2072701))) (node (node (lf 5973155865) (lf 1135033558861054054) (lf 5973155865) (lf 5973155865)) (node (lf 69823216705583) (lf 1144026463994478646) (lf 69823216705583) (lf 69823216705583)) (node (lf 17047478478) (lf 999887087602483212) (lf 17047478478) (lf 17047478478)) (lf 3162391)) (node (node (lf 8412490009117514285188) (lf 126450682773532) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047159881) (lf 1144040757645852730) (lf 7047159881) (lf 7047159881)) (node (lf 2056395) (lf 846777895082197014) (lf 2056395) (lf 2056395)) (lf 3490139))) (node (node (node (lf 1646761) (lf 8925921310) (lf 1646761) (lf 1646761)) (node (lf 34637770711055) (lf 1026932871938015262) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448465) (lf 1044959918052671508) (lf 14027448465) (lf 14027448465)) (node (lf 1859795) (lf 846777896021721124) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 8926265398) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930775) (lf 1135002771930955822) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777753) (lf 1022421581366280248) (lf 1777753) (lf 1777753)) (lf 2089087)) (node (node (lf 50031738707987) (lf 125351036698652) (lf 50031738707987) (lf 50031738707987)) (node (lf 4765294659) (lf 125351037190198) (lf 4765294659) (lf 4765294659)) (node (lf 59930162274341) (lf 828750301896310798) (lf 59930162274341) (lf 59930162274341)) (lf 3309863)) (node (node (lf 1035923583015338118) (lf 1026937269984591900) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980291) (lf 8412670173988967317582) (lf 13758980291) (lf 13758980291)) (node (lf 15906676941) (lf 140748227035162) (lf 15906676941) (lf 15906676941)) (lf 3359083)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 15637815465) (lf 94564442800158) (lf 15637815465) (lf 15637815465)) (node (lf 114912724033677) (lf 1035944469373648980) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718383) (lf 936845490254381104) (lf 17114718383) (lf 17114718383))) (node (node (lf 1155085) (lf 139646903238686) (lf 1155085) (lf 1155085)) (node (lf 3288719405) (lf 6443188254) (lf 3288719405) (lf 3288719405)) (node (lf 12544308436063486623764) (lf 1130525562596212762) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1040503) (lf 999902483718062136) (lf 1040503) (lf 1040503))) (node (node (lf 7748434236364146507923) (lf 113258623877198) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576115739) (lf 1135006070465839156) (lf 34638576115739) (lf 34638576115739)) (node (lf 138553297895628) (lf 140754334302278) (lf 138553297895628) (lf 138553297895628)) (lf 3195139)) (node (node (lf 52231030431759) (lf 98959939239964) (lf 52231030431759) (lf 52231030431759)) (node (lf 7822338331541218279556) (lf 954876376337989690) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258153) (lf 103364831641620) (lf 7047258153) (lf 7047258153)) (lf 3408193))) (node (node (node (lf 1613957) (lf 8925724700) (lf 1613957) (lf 1613957)) (node (lf 11068532859376786292772) (lf 98962086723614) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535523106831) (lf 138546787385434) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153052362330144944) (lf 118759873577048) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 918828891648401540) (lf 927837189676056622) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12148170915) (lf 1026915279751790636) (lf 12148170915) (lf 12148170915)) (node (lf 9003002017000365523092) (lf 138003608764510) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7047159865) (lf 140751985410136) (lf 7047159865) (lf 7047159865))) (node (node (lf 84023517438318590189256710) (lf 1135024762768031830) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228341791) (lf 116553870164022) (lf 4228341791) (lf 4228341791)) (node (lf 52232909938767) (lf 720654015100207116) (lf 52232909938767) (lf 52232909938767)) (lf 3244301)) (node (node (lf 55528357404707) (lf 6442893340) (lf 55528357404707) (lf 55528357404707)) (node (lf 8486430125394151096454) (lf 6443188282) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176133264657432618) (lf 720660612841160726) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3244369))) (node (node (node (lf 1253511) (lf 113258757996572) (lf 1253511) (lf 1253511)) (node (lf 130303739076749) (lf 116553870163998) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532684431) (lf 1022431474152505358) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023669) (lf 972891879459455056) (lf 2023669) (lf 2023669))) (node (node (lf 1140973581) (lf 98962489376775) (lf 1140973581) (lf 1140973581)) (node (lf 103916265447589) (lf 810743594331045934) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441649815) (lf 1022435873809694758) (lf 119311441649815) (lf 119311441649815)) (lf 208915598884972)) (node (node (lf 14563877015) (lf 1144052852743716988) (lf 14563877015) (lf 14563877015)) (node (lf 69823216672799) (lf 1144027563506122806) (lf 69823216672799) (lf 69823216672799)) (node (lf 193520556818512) (lf 7231952416195958210572) (lf 193520556818512) (lf 193520556818512)) (lf 3326231)) (node (node (lf 56628003282983) (lf 963882476215304220) (lf 56628003282983) (lf 56628003282983)) (node (lf 15638012103) (lf 954875277229064268) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 1153025968278323222) (lf 1941613) (lf 1941613)) (lf 3408225))) (node (node (node (lf 1812045835) (lf 112159112134686) (lf 1812045835) (lf 1812045835)) (node (lf 97318524510351) (lf 1026933971449659422) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728595) (lf 1022408384944848918) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 855787294299766820) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 139646903238710) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 8412670156396781273134) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288981) (lf 124809335210040) (lf 6510288981) (lf 6510288981)) (lf 14093884496544365527102)) (node (node (lf 1269906) (lf 94561624227868) (lf 1269906) (lf 1269906)) (node (lf 13356277955) (lf 125351037239350) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229124) (lf 120957017636878) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309873)) (node (node (lf 3825541159) (lf 117654187327516) (lf 3825541159) (lf 3825541159)) (node (lf 927853687049044106) (lf 963883576398102606) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906480301) (lf 990896381961420826) (lf 15906480301) (lf 15906480301)) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 3959791659) (lf 1144008871808172062) (lf 3959791659) (lf 3959791659)) (node (lf 130306960629957) (lf 9298185950421209350228) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248936113) (lf 103366442352696) (lf 17248936113) (lf 17248936113))) (node (node (lf 42334217707533) (lf 94566925910060) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318524526737) (lf 139646433181726) (lf 97318524526737) (lf 97318524526737)) (node (lf 121510330785989) (lf 124806919094328) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523800679) (lf 1153025970560024632) (lf 8523800679) (lf 8523800679))) (node (node (lf 83418980732527781374738436) (lf 1144027563506122759) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11585104749883086422042) (lf 7896161325630509187124) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 138553297895628) (lf 1044959922079203408) (lf 138553297895628) (lf 138553297895628)) (lf 3416479)) (node (node (lf 1319056) (lf 98962086723612) (lf 1319056) (lf 1319056)) (node (lf 8412670172896167501956) (lf 1135020364117164090) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15638241449) (lf 120957017686036) (lf 15638241449) (lf 15638241449)) (lf 3195205))) (node (node (node (lf 581639) (lf 95666437472284) (lf 581639) (lf 581639)) (node (lf 103915728511147) (lf 112155286749214) (lf 103915728511147) (lf 103915728511147)) (node (lf 100948774286038799349235726) (lf 1144052852273938522) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1153051262549885104) (lf 17181409440) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 43433863667727) (lf 1026916381478387758) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339638579221) (lf 963864884029112364) (lf 31339638579221) (lf 31339638579221)) (node (lf 52232775721031) (lf 1022413883442593828) (lf 52232775721031) (lf 52232775721031)) (node (lf 1693418338057388088) (lf 1153049061109858372) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 117657945956486) (lf 138547391594586) (lf 117657945956486) (lf 117657945956486)) (node (lf 8523341879) (lf 125351036928054) (lf 8523341879) (lf 8523341879)) (node (lf 52232909873183) (lf 1153006176397639692) (lf 52232909873183) (lf 52232909873183)) (lf 3211535)) (node (node (lf 88255274378863047984037892) (lf 139646432886812) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416071) (lf 139646433181754) (lf 5436416071) (lf 5436416071)) (node (lf 1941707) (lf 828750302433181718) (lf 1941707) (lf 1941707)) (lf 3490133))) (node (node (node (lf 1253509) (lf 125351036682247) (lf 1253509) (lf 1253509)) (node (lf 8707655931444491223180) (lf 125351036928030) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297806) (lf 1022407285298987028) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007219) (lf 999917875270238296) (lf 2007219) (lf 2007219))) (node (node (lf 5435957261) (lf 1144013270325116980) (lf 5435957261) (lf 5435957261)) (node (lf 103915996881045) (lf 1144009971319881774) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976533143) (lf 1022424879364341808) (lf 122609976533143) (lf 122609976533143)) (lf 141304224653501)) (node (node (lf 12416458905) (lf 3624124444) (lf 12416458905) (lf 12416458905)) (node (lf 17047216302) (lf 1135023662652096566) (lf 17047216302) (lf 17047216302)) (node (lf 811075) (lf 1153049057351761932) (lf 811075) (lf 811075)) (lf 3195173)) (node (node (lf 88858040197222780681601030) (lf 113255738097692) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564335817) (lf 9298113888429124780108) (lf 14564335817) (lf 14564335817)) (node (lf 8389501005) (lf 103364831690778) (lf 8389501005) (lf 8389501005)) (lf 3375461))) (node (node (node (lf 2885902347) (lf 116557158711326) (lf 2885902347) (lf 2885902347)) (node (lf 131404458762415) (lf 963886874261880862) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107586627) (lf 1022431474689376278) (lf 6107586627) (lf 6107586627)) (node (lf 958517) (lf 846777896155938854) (lf 958517) (lf 958517))) (node (node (lf 5570207763) (lf 117656670355514) (lf 5570207763) (lf 5570207763)) (node (lf 3825655861) (lf 98959939256372) (lf 3825655861) (lf 3825655861)) (node (lf 119311441764553) (lf 140752723574840) (lf 119311441764553) (lf 119311441764553)) (lf 141304358887647)) (node (node (lf 15944730714125) (lf 954857684640038940) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 1135032458745249846) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 846767998940528654) (lf 61029942616103) (lf 61029942616103)) (lf 3359031)) (node (node (lf 7046766629) (lf 6443188252) (lf 7046766629) (lf 7046766629)) (node (lf 44535388872717) (lf 1144027563506270286) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 140752253567002) (lf 7449927727) (lf 7449927727)) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p24510 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f9e22284749fcb03a42238fe09fc7089407480ef051a3c5c12f4fe1811e03327efc5dd037608da272c04709c93f762b485cd03a2097a220c3e708ca11027edc2a71f953f6624184b49faf05840d144618c1611827eac60b1fa70fb422f4fd19bd2371c0c28d769f9f005400b81749f9b182c235863a9f97182c237863a8f0f1b0c3c34fc98aba17fc3538fc89f8f08847bdc34f1f8d20667bd88189f9307742c24fc78c06209636188248db31a042ec86c30db13a6634085d90da71b0c36947738ff21dca73cc33f113d36c673c8db105823a627e2c3eb1db53f0e62e8c431f8305fc6454fbf80be3ef602e81a09daf3b5c1b34fbb867e3d627dcc2211ef91b5636186d49dcf08847734fb79b4605fc6a84f33847e1752758cda31aa205fc6f748258da63ccc4124eaf9d5e3ac23d9c7f90f653ed61a1833911653abe2b68eae9f6714e43784f159a8a05fc6ef47879e2a1e1a7d8c8230e460d927acc6c31eb21b4a7d7c2af05853eb63c28fa69f57087c7be4fa9806200d4150822504bd3e9e15682ff05e93c1e78386549f4b18243854ea5806200d431b85c904bd38b6303858a9c4739d42b68ea49c0700d401b8e031c5a15b47114fa39e0a1e523f1c7f90fc53e86366827d06b93e7e2fd85828e57200c39580508f6f1edc028475f80a21d7c0de4f9d8fc2202c40e474f90261d3a3fec81b0ffa19523a3c8150e8d2fe607c813697ef2fdc29185250a4e2fe25fbcbf717fe14dc6164bf78a7214f45fb454397f6150c6144f9b985614ac5fe4bf58a5a14c45fa4f9982ae04ea3c1c80b0f051ffe40587ff0ca91cf6409873c8e6b205439a494380761d4409b47c59282250c038475f8ebe1ca2396c0510e5a1f127cbc2d906511ede39588030f6d1d864018760929b252c4a680709f2b3b5c1b247cf82c601c20bcc6a10a7211f428687cf0fba1e3c417831d0b5e1be20bbc179003205da7c9c24d06553e461508f8f8c1a0a3a787cedb0d063c3a25cc31d0f22144a258c4b10cba12e27c6c5e10dad3e2e36382b102da3bd428687918f221e743e84f898d9a1aac307870a9e07155c3e3cf030f8d1f0640587c08f6b1f743da4f0d8d9205ac7864f878f3a1e423c2c7850fd71fe43f54f378d920d2c79b4825904a1e1c379c6c50de6193418c4f858fae15527c1cf05102d3df636483331e6d3c2e364833702da3df418d85b51e153e0623e85230a153dfe364816d0a52143a7bec3371db13dee40d87d68f63205c41387b08b0f15742c34f798d3e17ec3784f7781ce03327bac29506d13dce1d285829e8f1c847a34f7188d611727b7c72d00a1132623e84c89edb17a431a47f58fea16da7b5c6090e113da6306828a9ecf1ab43844f65874a3b1238fc71f10313d0e36383e90bbe3d0a7b1c395084d3d8641387c69e8f1b1c287850d0b5a3d1a7afc6e11cd11bde36286f69ebb01a4036819a9e23182438647db9032206c3cb47258d461bd2390c6c3104a20a4392871f102e1f2478845058e421f6a281c4630aad13ae281806d0a091216242848700491396275866509c93d6e30186c50d460d5437943f58c1617521f9c3f507e600927accf3b1eaf1b1434f85fb0de53d562b28611076a1abc2c64f538e221c2a7a8c5650ad207a23f7c7250fde16da7a7c5b7102e209c3f7479b8e421f3a368c53d0d8a3d3436888170e4a1f1c412879a9e9b14f41f586010d8a190432286f11e02142a7a5c81b0f913d261f883ef00493c0678087c88fd31fa44154f478c961bc27a2c5670ad200923d7c7f90f5d3d0e414871f0f92209439288170da219142854f418d8a1bca79fc5630d1617b42bc4f3d836207ba79dcf3310491fa640587e88b0f0e942c34f3982da37aa79bc2b106311bc636286f09e6b1f1c799c827102d1dd63fc87749e63079c30981ea8e5b1fdc39642e986ee0eda170c2e10cbe0ba2797c0f1034509e6022820904f2079a057c031049a02ba085c10b021219d2796c60d016e02bc2f4808904561752795c6670ce6138a267c4cf09a619d2794c03302b601c2793c5630ace0e62792ccab077e32b2791c3d107a6109a059c03104ae107405944dd86b2185c1ad44db89ba136c33a4f218e020d6a78fc5650d9a1aac33a4f1d81d6066278dc031015d1d7e40a875e9e2f081c78b4f1982be068278bc045035207aa78ac7250db3205c36c4f138d861e1c3c787250e42205c3e78f118a1a143c3228f0f8b4e1b62786c31f1e17194c2884f098d9617b434586e88b4b169436c88170e4a1e1c3fd83190b6619522d2c5a50b52195418c8f078ffe202c3c54f05904e1e1a781c8270fa93c0638f8828880b11941f384049dff11942ab4efd852e0da2772c55b0d1217747724efb85fe0d9a2bbc5630aed3be63a988030e813bde0da8295046d1e6e362860107d61bc4325850a8e471c8c3cd4ef582da0c82779ced50fa93bc60e58eef8ac60e542be4eed8d0a17843694eeb8d8a1bd437b86410b461b4a770c31b0c8e3b82774c8290f13206c3c44ee7855e0c62772c1bb0ae93b8e23285529dc30c742d486d28fe31b143e387c90e4a1c7c40b88290da2168c37843118b6e20a440d87f0861f0c44035830e9dbf19e42ef86d29dbb13d434d867f060e1af276dc6c708f6142a76cc6c702da0c7276bc7951dab209c4124ed38d1a1bb20cfc0a1030506760ce8065033d) (q (ReplayFast.packedGroup 6 0x1422220c0bf0c0a110284cc7910a1d425e09986a909914256158831aa1273c4c18d509182ae04fa847c0eb085542361f6854aa117019c035819aa11301a40d050878b6a144a842c29706c9420e24184b2a1033cd4287507f82be0c4a83ec505101d41ee0b3831aa0f305dc6f5425584aa175283bc153027541d63a38726a0e7072c2f8857ca0e31a0c7ff8f3517f141be2d386d2a0db087c18e506b8f7a1e2a834c4790929419e35084f120cb1bd47798554a0c71b543dbc8190aa90afe3d687bd0ffe125c15f86bc88d31edc2345061860e0b1282fc79b105e1bd282ec71f0da5416e27a87c72011416604680d2a0af021c78d504b8d2e412a82ac47b2081414e1da845aa08f411c2aa50518d56183c384504f8fe2142c2d385ad209b1b4c79d86f0a0831a0c40487f10a1620a4820504b868a1bd2824c4f50aa9411e3eb87d50e3e3b5436990458b461bc2821ced50a1641062d686f0a07f163c1d08588a07b163c27786b8a0773cec3695039835a07323dfc7bf10413f767ff84651fba208281bc6d3206b3e0c18d50338cf611f42798f72a0631ffc3e5850aa05f120c257502d841a079a815c8210da540a67a5850aa04f0e1c3c98050a04b17b434586e6a04719ec2b850219036117280fc7a910090e4e2f783930aed3dce1c28f72a03b022c065501b8e3e201a80cc15502753e1609d84e68fdb19ec2c886ba8f8720247c247b58f7a1f2a266c67909ee202440386bc88870fac23e87e70fda3d2c3da87c30a26110c0c284cca02f056c094501582d2379a809c10b025139ae7358e610d6e38ba808c5911e5b176c7964f739ee62fe2807c5e10da5400e0b4900290133d2c38f88088e9f04e43a7871c9ec717bc7b1500d8be61b9a805c08b019940261f487e0a00f185c7b350058c2e1c32801c50d0f8f1f1c2aa50018a321b9a7ffc5df0da53ff62f78691072a15da7fdcf350da93fe633c8f9f8bbe3e7c79a86d29fef03a40684ff58c2a3d9a7f9c5f30a2a1b9a7f8c4f70aa53f9e079819a9fc73d2c2864fdd8a0a154a7cfc47d1f1b0fa42854f8b8a2a0e6a764c4651d913e061f5850a9ee712543d687ca9ea719f427b86b89e5b0e142b84f0f89ea1ae2786c0e701a13bd610e87c89dcf0ddc1dc4ee18e2a1c7276dc4f30d712fe61f48eda89731b2425c48278d86169240dc0411fe10a7e14f8fe2902b158c7ee481387d23c32405c3491f1505e6364817890131b0c787480380623cb2400c6c31dc11fee3528f728ff31b2477a47f788163f9a3fac6c91dcd1fce01d8bf88fcb15747cf47e18d8e3e023eec6c31f191f4e3668f528e4b1b14392431d8d920c722b8c55b0ae10476015811c8b0715742c141bf805a06fa0dec02d03790e260178388870f00bc1c340a78052029a054c0290151028e01480a2814b00a40524139807604e209bc03b026d04d601d8134824300ac09040c180720302062c0390189030e01c80c283c300f40f041e3807a078a0efc03d03bd0e2e017838a823f00ac08f43a9807e0ea21d5c03f07550e9e01f83a6875b00fc1d646f58d8a1bd22c2c55d0b091eee40d87ba8e5f209c39747a9904e1f923bfc8270efd1c663fb87188edb1fdc3b647398fee1ce23a1c7f70e851e9e3fb87a88ed7200c3b5475390061d4a3a4c8030e911e7640187a68efb1e743be475b8f3a1d6a3e1c7dd0f851efe3ee87be8eb31f743ac47c98ff21fd23dec80b10111dee405877a8f5b202c3de47a390161f823c9c7930f451e7e3c987ac8eef1f4c3bb476f8fa61dba3b1c7d30ec51c5e40a87168ecf20543cf471590261c52398c8130ecd195640086548e5f1fec32a45b78fe616da028c73100a11ca639780508e4f1ca4028471d8e4e0142005c71d00151c6638c800a8e371c6c00547178e2e002a37cc54106a205b418d86530d8a0c742da864d0b5e1be4414881b0f92144a18cc6c906310c86364832086371b2418d431f8d920c7a36bc6c30dad3b7e3618ede8df31b1437c450f8d8e143a289c6c70a25142e363850a8a1b1b1c28645118d8e14422b9c55b0ae515d62ad85749fc301047f04fdb8bd63f6a7ccc0431f313e963668fa49eef01047bb4e2d8aca38b27eac46b1fa93f362f48fcc9f2308947c84f118d9a3c427b5c6cd1ed53d9e3668f669e7b011479e4f31808a3cc2057c0ed015d3b4e3658ed285d3011c17440b381de02ca0f3c04503cd07a602281e883d701140f541ef808a07ba1dcc04707710ede02383b68777011c1dd470b8d9a1c2a386c6cd0e191c2636687088e1f1b3438741ed808a07b20e7c035039d02d601880b4816300c4058437d8ace0df2096c033025904ae019812a825300cc09440cf8082033a069c04101a516362b2858c827b010c09e41418086050209fc043027d034602080d08197010406540cd8082033205bc031016d04ee021813a825f00cc09745798ac615e22c5c5650b1516262b28588839b00d40e641d1806a07420e9c03503a50e6601b8398872f00dc1cb439d806e0e721cdc03707350e7e01b839e9ddb1b0c776457b8ac615ea2bec5630af91bb636586ec8dd71b2c37546e98d961ba2373c6cb0dcd3f960208fe49f5317ac7d44f51808a3d42793c0371e4d1c5638a800a9c4b03847124ff1819602347f7c08f0ba93fb6028811d0e8e1ca27f5c675022e17342e580951e893fa6010801907ed) (ReplayFast.packedGroup 6 0x56c902c215062533a69028ce903ea3362902c20303f2333a7d6c3d51f59480e6578cb50aa232b227ec7c90f1a0c7a233c46709f948060a98198a3ff056409751cd97ba16445ed4c6f82a2473240ac5630aca15a47df8815034601b4035815903a216846378cfd23fb0c0c58251e18ac615a48f051fb9e0a1de28fcc56d195147de3708cbaa3e700fc01d8c7c9f7b02c400c81289a6b198c33785650ace13a42738449076d349e19185630aca17d48f98fbd1f7e20547eb81a300da01ac2d08d270dc233fa693cd2b19ef348435b8cf699ff34d469386b719fd47d62b2856903d547ce65d91f18dc232c28f7c31f0b6a14428f6c5630ad2084c0e84d0b9a16124c69351eb88fa14328f4c2a70c75479e2b1856709460e6a7d6c5650ace13441dc46a78d4e0cec7e481dd1f59210e420884300e1479620a83d90731475e1788c72999700cc8eb4c6f999631bc1608cfca3bf056c097405180a21e4c1c54fbda3be057c7de51e381de11d28f0c21103a1348e344856d0585150e3778bf70a85344e64f8c9905823172643cd131a46130c64351df902a3c628eec33f1679476e1508636a3b305a45db430d84320c328ebc107010a3d1240ac06701e203ac40a51d5894a441a8e9c7d11f0e0c6a8e8c3eb0a1d42963888f6a8e5b1a4c85244fd8e5a13f20d8c1b10575473e2f88576a39b041409451cb86ee0e6a8e4c7470239471e10581eaa38b04140a8813c835306a40e64ff38d1a3fca8e1c0ed1e3539f61378e7ca26b11f489a51c18b1a40b42c451bf8afa084c2bb508f8bee098a07ac0ed01ea10aa315c0f3211d188631586210ba946f60788fd6a13f0cfc3928303213e20aa820c47b0a7a41028ddc3ed08d6414a8dcc3670f2e1c7c36a51b78e2246228dac5650d5e43728d9c4b5084212ca8d8c4f70f85437624190dc8c7f201435e463d88fa46b22dcc63f0b7218f28d7c345215d413e23e86a1209d1fee2ae87faa35b1b4c79a8f80a3571a6c27a86d32353406c35c51a7876a436c8cf84ed0b1a3e64106801f03cd46960998dc8a347055409f51a1a0361af23d4c7a9102d467e1da86af09c53ece3508fb2a33b1454769519b86fe15c28cccf8710623d02777c6911ddd465e38886e8a32b0cfc7a051938a5215528c8cf410b5e0c628c7c77b0f7a1ffc16284910d79463620184630c69462e2cc86070c6946263048f66a30f0f741cf5185855a1cba8c1cf8123031e6c41086d6a2ff1c44373517d86060ccc7d5917b9f460d928bcc21f06313bc62fb8ef0a2ef0e542f7857d05be12da8bac4830a0d45ce0b08fe6a2e31a1436950a58be242928b7c6830da50446088810f0ce91d1604180e31e3602c489f80cb0e630fb430c91608e3b1e7c3a244318e621c72214c4310b7e10a2212c425082617528b6c15902551e863b187a0a2d716040f047318e62077c13380caa2d316842be85e50b41459e349857c8eaf1e7c3ab47778c1e1c3a14ec7290eee0a728b2c06f00d6141a8b1c135000e077a1ddc3d707753f4e30a8fd2a2bf195c33284b2a1130584844915ea2c317dc861515f82c2141a8aecf0522b71e541b35159894a142220ec5f50d1e1bb2206c40d083a17528abc1fd005a00ec0a38f6ea2ab02140bd5153822619d28a8c0f9023d453e0d681d0a29b1a44312857c8e771d8c39d514b81f605fc08f5149810a02c28a3c2f1034a078a8a2c0750186029439a873ea28704743a88136a2830194283513f8106038c06646f39daa3c1437946518f2e1e543c48ed50de519263248651227b3d0489dcee9063144e610781d0a26f0ab417f82c2a147149c8514c67805600bc63351358d3613d429184c6a2671a5424284b4a263168c7a0512f8e5e2012413c2b1104d44b63698f9d0ae144ae32683189c2f036470b512982b60b6418a512780fa030a892c0db1ad9448e3018221104944860ad82e69f43039c13e8fa11035447e036806f062544560339114a23b019c0328314a23711f423c8c12a23305541895117a0361b523f4c69f1eae1fa43f2511580ca0c4a889c06d06253b9e1e88ee6a2231a7c7ab87ed221f1ef4415510d834a06f2885c24b039d442636d868d0d160e6c213510782ba04ba882c33d1c91440e79d86d4a20303ac05b50ff82a604fa3a8c7470ea143f60c28d72a1f71dec16250f985fe0ab408dc11b058943b619e90eca1ef19e436a50f58d06403a278c4f10aa942e62ed90b8a1e70abc18d50f187d2101a877c6970de943b609986a921cd43ae3ec8554a1c705b487150e9821a04f2873c2ff055a0bda872c16d066e2002871c337212543860ce81771bdd437e34b90aea1bb1a5433a50d58fa21e6c7c3882f21a9436e30886af076a162286cc1bb0d1215ca1abc3570e49435e15687fea1ab0d4437b86f50b5e193419050d38d061b52868c68f0dd1433e2328de4a19b1a643ff50cb869a08843fc50c98b521b4a863c22504c14316112828ea18708942ea50c182da0c7a85fc1bb058542f60b490bb88f6143285cc3850ae942de26d845ca16b0c0c35e50b387d23dfa858c3f30ba942be3698f3b0de9414e3089052a15b1a4c2bb50ab8b62142a854c083004905e60b58178a14f054409d50a5839615e23c2c6a703ba3f243c282f4a1471c8437a4ef58c0a3bd2778c6911de1428634286d4a13f1ef435e509d8e5e205a84dc06f00d6))) (q (ReplayFast.packedGroup 6 0xba2493c34b23323cda491c21f06960c62188c55d06223d5a401c2b924b91dd63cd85108b0b0c0c35d4583866a45ec22b43a38542431a1c9cf8710461b521bacf05063108d62ce8392813327b45d28375174a026459182af046a16a418f8f871046428460c437582d63032151c16b0a1d08d693c8c1b0e222e9404c8b23055e27b42d385a9181a05ac18f878f0f36143c288852108fa46246034099a4f2306c04c85d7046a306438882718646434211acba50cf21b542d488171e0a3df45ad41dba466162204cc09913d907661818b5a8133303456585e1183202643889277183503d62d3850e81370ce40b591990639026656585dd182a178460c868b0bc62f642d385a30bae409460689ed2316305c93c8c1b013211ac20a8bed0aee163c5d2816b16b63eac3c6878f0fd61e6c3fd850f180e14848c44099a4f2306c30485d71596178c5ec85dd182a178460c868b204a462c60b89ed181a158c365863b0c6a163c04c840f0baa026c57a8ba513da16a40b58335063a1e343f58fc916b5026e2d385a904ea2d6c5d292551e220ccc0b58c070a4211f425c40999596177460a9279183618242eb86350b3e18ec2f18bd90bc230642b186cb01322fb41f680f50856200c15440999596178c5ec85e11832177460a902513da1a2c60685d72316305c93c8c1b0c1218d42c78ba502d61a6431d82950b4e168c2d4809915ea0cd418e878d0f1e1dd43f5879b04e2160c21e850e81332b2c2ee8c150bc2306434585d70afa178c5ec90251e1230348c58c1724f2306c30486350b1e06d419281c513da2e940b586990b3e167431d82950ac61b2c2d385a312522494491892705462d6c03888031f56050c215878d0f1e3d243b987eb0f3603dc11a85850b06144404d809903b2076c1ba83a31dc149e64f68c0d24ef49dc5d2518b8b32462c20a8576a4ef169c2d4833902d60c743c7879b0a1e49d62a08a82a4e70ac45ad52718b4616a489e526f883618ea3e7c2150f9d49b63fe878105e948fe1cb923f0735453607780b68f430f848a6921c87170f242b680b11e360fe4116838b0f423fba935c03b02921caa856c1cd215a073a7f7c1f90ada06940df428584560a147f752698c1618e42df845ea4cf0814932c14f0e55498e2f58638a4c303b4922514981de106c8a4409385061752048c0930122175292fc6912485497615b8024a4b7112c0748474a4b3182c1f685e90ba9495e2ef83e9080549563568fa4a4a70c1c74c901b0fd9494615b82b907e5493e2f483ed1faa493611e924b81ce206a924c3e70805450627b86bd0c961252893c3d3076d3be689381011df10a46034914085130a442e48288a48f159c2b1839aa48b021478d5151828a4542921c5e50af1454e2f2857a822b04548a9524180ea4902777c5ef1ddd490606b80a4a47f17bc2bc523d848a175291dc40d016147a603e91e8a41b0394914430d81de4832132c1630619096e12d85c104c948e61f18508a267006400b800f003e44ca09cc1390eae0eaa77ccef9026948de2f28576a46b006478d523182fe48c28e7c3dd073547261eb83b883a307348e781d08f4b47243d2523386ee0f441cb523180ee0292379c6ad0a921bca917c161245b03940d040e38106038c05848979132225c038522b87be141a914c00f002e01c2913c1ad05754896006801500e10b76085812a859b0b741668674a447019403485072443120c284521f807e0dbc813521d843216827fac08701121752103c4d51fe906a610381a8a3d310dc0615127830a449a08fc02b023d44361b78581075143a62f591e89feb055c874476781c63c6a39dc03101d601c2223c447089a17521c3c3bd06de0e9c1c387670f491bce30a870e88af0cd43fa44518672087c379441d8a923fd2140c323083909de22884570ba908f613b82810ba902a6054873b221908d611a85a90479486e0ab84d5027948660d2876f0ec606f414b81de83c71dbc0f1521788a63f8290ac219042215e2909c4c3191148460458f449f1717347c54c6398c633b27c5c26322720982693c4a51a11047e7b7874b023d205607180830195057e0af85f50cb6349c40a86ed242617343388f8b22b20b8c89c826301da3f5c65151398ac615a489c515982ba45627c5cd2724213c9e7c58398902b17d4693865b0dda057c40a92150b9a19c42b185691e4e098c90b820f05c6074290bc5630ace12ac1cd921180d24842793cd270bea196c376815f102a485407684211e4e48460369210a42b173433885630ad2159c32d826104ba10849058f2705c601bc0e84d0982a2041409548158bea196c693866f0b9a205425a8ca31e3a05647978260998703c4583c15903452056909815f0bea196c69386e90ce2158c2b285690c5e0a9415382a103d2328c0d1815302b20b8c0e88ced0ce2196c171856318c620546648d251a12335c641856d05e22c1a40ac6b7102a13dc66c8c8905e22c02631cc630582330a909c5f51a4e1734130921319463c760ac8f1ca42717d42e68d2704ba057c32d86710ac615a417181d100ce01ac908c1a31945483e2b285632227086488985a0a41b106c058415f8bea1734693815f19454486187912106251d7e0d2875ea21f443c7ab415f82be068c07880eb04c1482e255842107393196015802f18c9482600a80550161478616d91e0a40f) (q (ReplayFast.packedGroup 6 0xd8c0b6847b0cfa4b2c0ce848d09d6060c5b2436382ee067424684eb13fe30a40b3818389e6379a08dd2f5186e17a420e92550662463c5db818308f61b1c4e5817702360c3c8fe81691921060e0ce8bc513962e6c0bb8b3d0d1e05a418186e9257e377419187d105ae2b0c3ad87231bb6060c1188362a3f719f459589ff259e47ec8f3518f986e4954198841d0cfa05dc0ce933d13fe26dc4f0847b02da1a74158918f25454cf60b38deea6771f6c1b35331833a399a97acc37033a1234367851b1ccd30de97a8711178a2dee504867d186e11ec0b592cb16f54c8e19b8167257a2dea97ad2f514ba4bd424687110a362edc9919330a05311ac81452f5a5ea4cda99cc54923754cde33e8a97149211ec41352f58cfa1b5419b881725ea3c2c5b652b18bd211ac958533588d64c12999ca750a922a32998c711265f19f450489ff08f6272c41389b6a65b11ac995c3ed08554ca61f5816d066e14fc25c51ef82d611ec33e82af23de4b3a408c3030666204485a47c78a4a1f1c988481190221c8c1b3438f871e3052965c6c90d3a0ccc15892caa55f024495753278efe1e52130c42504c14c961818b3ca64705a496653218a52400a8c2cfd702c201a4284411b8cfa2c4c59e89cb230a0ab43bc811aa63f059c966c19d02ee37a20cfc16b259a1f443ad819ea63b42d440291858d3a4612897c6c905621a7489790b4a637183c2c44fe38a52464c0b68fe30fad430e2fa815f21854c662318460a62f11ec33e833305621a7485a8807100a1eec948877f25da125c2af856105ea0bdc01e93168e331c6409b53178e2e05144a15315899e13aa963c47b258d4c4e01b80350af94a668c98a3e872f4a641cb51fd860e47f2988c5251f8942d634e90b49ee711ec7b9530f80aa0092986c6b71c794c2e2ae85fd07d61f22866c55d21993bde77b8578a5ff4bfc24a46b38f5a1a0c361855b1e5a0e143ff86b30929209e19988268efb1df4411508586764212984c76708b94c1e7fa80b4a58b205c7b092a108f620743d6881f0f5e4b148785305860616141b2858f052a18e22d2c6c306660ac435485a4a60705b40b38a06871315b41c4530182fe353297fc58f06fe15da97ec5371f894bee7c1900ea5f30b5c19442ff8c0a1f2208dc2ff02354bde7828f6108f605ac9684f0b9e0a3d84785458d808a011c2c6476d8ba6097a0efc1df0eda1d5297ac8230e464bce1818366904f1a7441352f1867a0d9a0c0c1690301417682e8806a5df0d8472252ed805600bc24c52a382da4a8a975c10b02594ba63c890f29e0f1b241588fab0d523c1a972c16b25c94b9e08c8496a5cb0cd4110831ca5c7124c72e52e19e92109a96fcfab20d61612967c307259d4b7619990948e331c643aa52db86060ccc96cd15d1f554b5e2ae85fd0f914b560b592cd0f220c723f7c5fd0fdd3b6e33e8edaa5a73d2c3c492d18a2216d418e52978cfa4a5a961c67d258547be8f78778a59f0abc08d52cd82d64a828f7cf611e0a47ba76dc69b1db54b2e84a918f0f1614442d887fea59305ac54f52c7a31e4a82962c17f09314b0e2ae869925214b0630786ab0b15463e36487cb0fa21ffc7c385b306411fee33e918e88870e9422187faa57f11ec1f58510a57b0c0c95dd15d21294ae601a803104b54ade0b3816d14094ad6307858aa56707542c54397a2ce15e41ee8396a5630fb421652af822a05f286bc69d21ad4ab6919857aa5571abc71642398142178c11c52a98bca459a953c5e30f914a966ee8e2b031236fa951c47b0a7e0fac28944239e32019c83f44118822108c2ea52a188f64a7e1f48510a53b3fd4058529b81da02da94cc1c500490de61bc8396a52f1a6c27986bca52b163c0da8578a48b03bc9224ec3874a3b0a7f1c47b1fc540862e485cd0ba64082753c157027933e667c8cf50e5d36b67538dad09263a8a584c30706062c227bbc28b1eee0a4a795cf2b1f3213b2949c021247d4a46363847b0ff94a3e18982e4a51b15f48df81cca5170d142a086f4a0530fb42f48fd50ece10b27d9cfb308fa14e48148828a513021405a52878bd618ea942d1a3027e054417152838d463b547828f410b5e3df2940c58f052a16e293fc5d90d0215ca93ec6970cf21e5c3ca91318e3e3b5489886d28b0b1a742c2527b806a0184019805f06260b82840c3e921023a622ffc54102d23d1a27ec2210bfe13f293cc5e70fa6195c37444fd8d9213f293bc2ff06663a4a933c5911f91497636988171e0a0ce43518f7d0b5e47a21bac8170b5e0dd290fc2250bd6175290cc54102da1bdc37a85af0b5a192c25c4d538142354a8f4d03b1e811fd68b88f830fe9479e157907aa3970abc8bc519d86021a7435d43118d8a0c428ccc1fd2431462e1de921e815307cc054509f8d2e427a8c1c525230544262f99108888714fc22150678a5a419a493c6a3124d45de2f7918aa2d70f3c93350698d0641a277cc1851df1429e08290a6a28b1a4c8bb46498b5619227b9c6871ee5248e1588922a267036c8f4510d87924432892c0d72289442e0fc916aa1a314d41ab47ed8d321fb2220c5330881431e09291329f1716ec7c547fb8bfa1fea839c20f2215385e06d8e169e6f038489247f3828a1fca3e9c6090fa51d9e04187669e130f448e54ee187b6479a3bbc6ab0eed30563499072925317cc8ce42e987a2) (ReplayFast.packedGroup 6 0xc8c13052bba0363d4a3d4ce990f52499a80fd01f1ea5450e97f8f5281f303e48a148119022046a95ac221063140d681a86d4902313dc33e88108c271abc30952b3a4da046a602cc0d09ea3012953c58f25554a8e1bb8398981330240998a88a5231d248a8528b8b1e1cb4187526d8cfa13dc85a51db8bd618348ed521f8c16117290cc4630c7147ee2c78f52a3df180459751c18bd609728cec52d2091466e2988efea32318e4213858f233544c64039131100942c630590b0a2ff149c857513d8d2a12bc2598391227945de33f919ca07b1b2c81e513d824e01c22edc67b0bb615ca138c5f504e1431630c90c4837f06940df46f98df23ba490c50fb86060bda84ec2250c1a0a841455075a0ea048284ac5271f191d8e0b59094837f1dbc3b181e10fda06fa771c4f7023532462988ee28c270ed4276459b85620d2c648458b8d5e184c2c543b18b361abc30383b10b110e5e2f28693072d0a7e31d829f0c6d421693891e8a07f05a46ff503d8c32430a812c1cb182a108412d501582d62a5a808c6070d5e16642c44fb39e763a627bdc2b10641043e08781409e0f1e1c18c4b298c0e2ca275ec58f03aa4ad2751c60f0d564aca67ac77b058530d62ad909d1d3130a61d9837c97ff43ec40e4bfb8f3e002a5f3c21f124d2d960ee878b0f060bd20b7c5e70d1605ba14fc29f16c92f06088814096f71e2438f90c906312ca62f28b2896cb0f8423a4b31843e43d47c18318965f0f9c9534b2d8cfa4042119c22f04661f22048c09102f505e636386f1105605e44144b2b869e180c110913c9653166431b42ff87d60bfa58eced51e0a46422a3c6010a8e1bc2589d0db207a467a3f7c55d0fdd2b2610f85e11ef5235e29c8a8c91ab1a6c27984790f821ef4263903f1db51fee07280cc8af31a2c2bc47dba29a4a6c31d47758d5a19d23aec5e722fd1d6e78387fb178d0e5e98983968e33182438747158bc24972324c30323b915863ed90848abf0bdc09884e689f30ed4357861123810ace1a1918e83b717ec188419f867e4bca0b8c33106cd05be30381da8237046c5ff819e8237067c34b83390b662cb43ba811b165611ec0b890148237046c0cf8b2d0eea0ce434b832302de2b444c2847b02e305ac96a92d30b5e45da0b7c339043e05bc96d92d5136d05be1598b6c8237067c596877502360fa423d85b306721a5c33e8b1311ae235458291fd056219249638b2f02e205bc27c85ab225e2d9427986af165113e6158847b16620ce434b86c50cfa3d047d9882b262e1e0c3ff84f905ee157c2b087188aef166486d41db8b32076c2bb42b385620ce434b867d043e4b7c49386550b1e17ec3008479186a2fec86d8c288237046c24685b316561a3c2f3875a837b0ad415987150eba06f23bac5b306721a5c08d8b1d17ca11ec5bd832313b62b240b5821f20da026c3c785ad0ee92dee08d85b3163a1a3c2f386ed091a1462598c16d0a8243542864b2d833e0ce4377811b091a145c389835b1d790e7e2a28c28833f046c5bd839f17ce30e45e38b2d16620c8c505819f15a92cb661c8b311627179c08d848d0d1e1d6e28c86ec873f2dec388875b0236123430485e7231a2c4c183830f0a32179c5c6848d204a0e7c5e083851d451d6e5bd87110d92046c33e848d0bce463418791fd0eb611ec8fd90250dce195c852852123de461c5fc8cf5165947be08d8b1d23de276a8fdc48d023614623adc48d0236179c8c68b6d066647ec3ad518d8d1e40028c3c5db070a0fa430485e7214a14845fc87cd0fc61ebc8c68f2c965b1f2c5bb90d716590e7e8c3839f07b218d28c6c58f23192dee90f8329023619f4997832b16f62f145db8b8d0daa177c962837f070a30545e04b7b891a046c28b931f266e2dea927c385258941fe10a907ea43f123408d85172157067471c4e9b9d3e1b8474d4efd8c063d0441887231df905e63ff8f4b2155046e0bc811b17ff1a5c5ff4b798c1611ac31c417982362d4c0bc4b6588f60c0c34b86c50cfa4a44936880703aa060c2c246558d8a19525a9c30306724a0c8ad417986722db44db847b02d605e49698b65105243bc7ab85210a7a2de48dd8b52992349c492e411b82362f1c5be8a0b187219f423d8c90a3bb0ccc0b392baa31f180c7a0517790523d0287cc46b26124ac2594cb290b662ec280ac9cb0b6626823fdcf0723b916ce19c86970d8a0c1c15785b30ff61e2c80a46558b6619543ff8f87202b20ac8c846499eae4b0c41445b38b6619225ffcbb714ba272c2a0928b02d23c0485d4b31966247bc5054a7594ea2ffc2a3854117f52ffe61c853f17fd3c1e19c8337154537f6301834322063d0253acaa3152e14f453a4c378bc247a2619c60d243d28e69278fcc8ef31a2c2be43638ff6207208dcc370cfa123408d83630eb60c3c8fe8bb70ef213ac6198bb08ef3182425d8f670a424ccc51c896d149243e43bc8f611f891d6e3ad8a96986713cc754475b947247bc4b643638236297408d92f5186e17a433e8b7b0d1e1ba4373832306c630cc3ad4c9182d64b2a619c48d06c613ac546896d02ee13cc0b58dfc8eb730a4568847916da3c1c2ad855d186645dc61a43638c1212ec7b392552666148454b8a1712da0cc41f5847b043e05ac25c41838b1e38b208dc11b03062edc0ce848d09d62ec44e5817709e640520c1c11b02ee)))) (q (q (ReplayFast.packedGroup 6 0x195c2a490bca0a73a6440e88210f7a141408d8ee324da4a627a9d3431d313af640c8e989aaf1434287847d07d62f543798bd2979702846ab42fb9d7a0bec5e5853502352f2e75e86970d1e19dc7a98a47153a2f2c08d47bf89e60e1498987bf20d1410e19f910f0b093d4e75e8f5305f53ece5718b1315cd3d4e293811a9e033e749894ef5974a2d4c5ad4ebd85f61a5475e852724e93af617d8695181a14d45404c239dc61ae2608cf6120852f0e9888f011785302634a8b5897e31a5c5f845478bba3bd217dc54702360bea5f8ce99102e3b5419c86f494c32d4c4de45f996a6293a17dc6950d1e17e4544904b105620a43c187bd1e962d7c34a868f15120d1434b86930cee195c18185850fda163c6118e2d03aa0bd417d86531812436c5f88f81182117e634b86930cee17642fc90af067e414a2fcc6970d2619dc2ec91ae8a8f3af42a3835710561ef49368ebd0a8e0d5c414871f16a61a4c34786951d322eaa2a3c6931d7a151c7d985f90d2a1a3c5af45f98d2e13dc5308ebc8a8f1a5c7bc86f10dea151c2d185f906a21a5432b9071166e3d4c40e916ea0e31a3c5a04f53939e1ef446a8f530b1e458a75ec6970d261a3c34a86771d7a0cfc84f84f7151217648bf8a809d7b3af481590538d2a290a75ec68f149d3abe2ec916e98431bdc37a85af2255100e1f285bf0bb20e1457b84030b1e486217fc22105fd307674c881d0f5a207c3d7847b070a41c492b85510929303e286865321c52fbe9888bbb9ec22e9e3ea9192893311ec1c2849896bb3abc73b44438d4a110a57bcf2d1f3a1b4a566c6c30ab60bfc40f8e9893df11ec2ec91ac8f8711ec29291ac8b371a8c2cd469397761a4c34a86770cae1f0c4f78af716ba1a74181833b159a30845d382b121922d943c08807183a0bd475e85848ac315848074acd8d2a1f0c34989ef15ee2d745dd869d0cee37f24f7c6950d261f0c5ae8c0f0d2a1a4c3e18a8520a627bc40b8f0525ba2e9a4f7c6930f861a545428bbb0cee196c32c8fff201e2f6c4f78acd0e622fba829c16d174d27be29f83eb13de05a428787d1208f1c8c82d4b138cee197458947c38f86046a801d0db0c5a414a3e1c7c30d26411c5dd86930cee4d6459f47c389ee2eec34987c30a52400a85ec611234d428e9508f352625416e18192f0893700ac017849aa08f20445b7500394be20445254c1f8a6a29825e5d26d067e44c25ddc6930d1e1a545dd8c1e9787180429e86f097772dfc4088bca9753272440889b494c30d1483249cfa08e2c545d48a61178613dc5dd847b2006273a823ca61178614a45dd502b8d0613dc34b90469e8f0d643794bcf8a5242f25e4c61508b513c629784f0976714cc77f4b15962a2eea5cec4f50f6d13ee27d80fa97230c1c7a34b1597862e745e78b1517220fa45308529068a43bc8158828973b2e7458a8b9107d22f0c530852917921e6c4108edf0e222f325cecbc3162a2e44530852921462e7420e905b1765428e5308bc3162a2e441f4852908ca155c3eb902b9e962f269a6850e962b29844e78169178605dc294902b162a06746f48deb1bde14545e68ddf06563bc45e48e99102e3d842ff850f0a1a2f3c1f5847d0e022e743798bb2a05729844e7816902ee0af40ce8ddf1bd214541944f47868a3b5c87747218e423d1c85186f70f3619042d1902aa07f05dc81f535d860e19fc35d53198aa60e8498c4f9f8faa155229bc5371f3d4d6e34b86f08dcf179c373519b905e14148cd455f89061b5434e8303103a205c3c187bd1ec242d47c084ef0ca6157a9acd11724d94d5e41493558e3e43da9a9c5d503660aea82ac52720a94d4676a82b2a32b1a8c8ca534f8a4e143c7808724a69b05a44e75163a2c62cd2139c6390b72179c38941af841206bc13981e6a2c7436c59c476b868a274a3afc1f30ebd1d4e3a9876b22c54d2e1269260a6930f6c01b804101ce1f3a94ace511cc2124c6d150758cfe1dec3de9137252a45da07dc14d01f641d29a3d33b1d3139ce73a86e11ce54d1656989d2a6872074959c7bd25654cf61f6846b084d4c9e00c92e180ca04a296cc61f1fe933d677681bb19ea20728e8c46b0c163db28a2d27f1f3a3a6277bc16b0a4a474257cc5e70a2a24a47f98ffd1dde0e548a2862d038a121c9704ad395f24b645a9830306663bdc1b387970f123eac56952d996a60c0c19992d913152be6181833322ba4cf477b830306662d4c158869d1f722be4993835b21394d06717933f9c3e1b84714532783aa0d9c99382f4a67b2d4c99f933d140d4cfe181833322b94cf65a992dd02da25d299bc67926670c0c997c33321921e5c1b34ef786060ccc8ae87629653179459485991ded4bee97d8faaa65b44fc12f531f89ea42d298dc679216a201c864c7890e3e43247be5317a0363a6237cc3510df10e261e48388a09f149c82750b98d0e42e2989c6831ffd4c262f4932ca1871b2c8614f2d8d0e3cb286cc5dd21b149e63889278886300f421842bf8cfe0afa97fc5f51da54bd62cc8ffc96cb0ac45b28fb8a5bf195c85252db8d564c6a969c7671dce4cb2967c46b08b50c861988320a01b1a3c8064ecb89ee3b2a965cf4b0fc14aee95d8e988bdb17b498952c7870a4922962c5990af54b0e0328474a577164495d524988ca492295fc7d70aa509862f3860d0d96057c14082a1044a) (q (ReplayFast.packedGroup 6 0x1a6c23c84f300ee1b1c4aa85d91d3230d440f881d102e1f8c3d687c10f7a3d841c18495092e1af435c92fd070203f40a58591062e0bac291811a85d7131c26483a905d61d5c09a4317a5fa11e429d84c721760ea40b487a480ef01dc18b860f0b120c24347865706422a7408d852f11aa1f6427843218cae01dc18b858906121a4c307811b18063abc40e88d50a5e291a18bc589061213cc349868f02360c5c61d8a9b1d5e14bc3db43178612162408d86930d1e164418b843915390c2e4088a4e86131624349811b0806300c34985890236100c75788210a0a0c5c2ec8ee3064201dc33b8309183a1f0c8c9830b20a50c2634985890236100c18b8ee306420c241338077148e126c299907089372dc48348b5088071a3c2c484031022126c5aa8ee3023615643eb8b730a4a15522acc4030d1e1624408849b16aa046c7a5931116e5126e190830904ce3d1c03b446987da4b3a201c68f16821a4c2c48309023611a4771868f14c6100c5f78bbc88d31a742c8901f24cd100e190830904ce01dc3478b9f20d22f32184c0770612195c7b585210b121a4c08d8ee30806300c03b86571ed614842c4811b1dc61acc201c5890d261a3c838895086431624349868f0d2a0c8459c8a451d32205c785859486431a3c2c486951ea61a4a184c9550b12046c7718309064220445b186930b123abc410850523262912190c3090d2625542c48eaf103a1ef47718677216a2ce2184c9550b120c241908adb10222ba2190c6930b12046c75788171ec220743de8317262246c429085291442162434e88111f66273a184c6930b12046c75788171ec220743de831700ee19dc1848c1d262246c4290852906420c2c34e8811139e2c4c52a430b94824ce4526430980ee185c33b858902363b8c3498eaf103a1eb424d85d9103e1f8c1c188230e46208428287bd0f5e0c5c4f8926d167623b45b89063066e1484299855906ce0da45a8830906160a540709003080611a24f8ca5b1022291a4aac5890d1e046c77186b312a32d045278fe316e51ace2c48ee302361a3c33b8811216a298c407850523262ef234acb6b10222ed22cacb6310222eba17fc6c905fd0e0e1c185950ae1181e3048f6c8b13254434986070bb21a5433b8589174a2a0c0b6833724e640da2c4c6070d2a19dc2c48a572666290a2c4c6070d26254474c88210a0a205c7b0881d0f7a1a5429489550b12464c5d084ef13e22e5c1f586b30a1d27c634a80770d2619dc32e8549233e273c2c88585166d2556294816d181d254660486951746181c33b933292730cdc979491f82da4304329850c8d6705a44e242ff8a7e05b41f582ff0f1a1f3435990ca8e733eac7d192f08d67194c28946078d1e1a545d58a8916be0c0c8ee89f08b2f411c41145899d322084282852920910bee2948e450207399c3808e6280ef040c34a82fb0d1e309c03b86930cee3a6440e87bd0b0a2d822a3c69b1e1d132e1eb83b68933156c2a343a38bd60e8a21ccedb20fa13c218bc699257508be2ec912c8207046c771822f0d2617648b78077103e1f8c33b881d0f5a1ef4360927f0ae20dfc35c864b0d3a125c0da82fd02320b84081868f0e260c5c17d8b5723062dd2043c5c90bd2021c057926e862f196c32c925926123f3404380ae845f0bec3478b8310222f4208ecf011e59040e34985d900ee0bec33b8af7169d028e1818bca80ef0bec34a8677057a1a4c5eb8afd159a254419080770146040c84085251835040e33b82bd0d260bec5eb8afd0d2a2b344a8832100ee2eb40b589f281471a4c56686770d2a0bec5eb8afd12a20c8474c88230e46205c7b0881d0f7a1f0415e807707d2195c303858f0b120e843618bf321b6302c34d911b186a14445d6831701461adc1b340a385f61a5434d867709961af41758b6080ef176436185970b2a163c2ad847b070a4c4c3df90a3103e207440b924f0fc61ebc3d68f6121721acc92b90f1093212549768bf90206037c03b814d169a047449c874b21b61ce448f80a3087208bc59749518b2e16442ca82bd17d225544a88c25169b0e1423d85d92626428c40f881d249e1f8c3d787ad0d66495c8788499092a040c06f814d1fd92bf6349859105f630f457e8acd06422f5c2c782fb0d262d3486d87bf18552d3657e8bd7159a0c8417d8b4d17f92bf617d869518252b363498bd70bb216442c782fb0d1e1a545668c13187a181c8b788210a0a1c4c6184acd8d2a1a4c17d858f17ae2b342c88c250c0e30fc2f491d10c6a306c5f984630a4a3af42ab4acd8d262f5c2c882fb1882182c303860d18022bf42ec8acd0442273a620c58f17ae1a4c74c88210a0a30c461fc68f0e2530c62f4863502363b8c231855898073abc80d926c97d70c0c7114bd78d1e1c4c34a82fb0d1e309c771811b0d26164462086070b1e30fc5eb8c030a4a4c447b98f6106421f542f4863508c63fc25ebd0db23a230c45f5852320652d3634985d91d32207c3d792c702352d262998bfc86430bec190869517c22e544088b4e86431a541908a670642294c4088a3e86430c8408d869517b20c865a686930d2a2d245c3909f17ae3a640b688171ec23c142868f7f1aae194c2da8320a13f14a45eb4b49969a1a4c757881d0f7a427c294926d1691427e5a684f70d2641c63db8eae969b1a3c34a8bdf172620445a650698cba) (ReplayFast.packedGroup 6 0x10f40e78ca2887b170c2dd8638882f0b7c8f643ad8ac615a41168439175502e66548417075a02e220bcca9180634b21d6c3dd0b8616ec1d640b98b8616ec31a4075995231f403a819d01710f0e2dd85c30c6a0eb65e8863a851b26545a98996840b214c5a9884a81f3051407c40c5886614c453a40b98aca10cc17486630cde158c2b38cab086e10f46568cb507b2300c20b92470732310c1fc802901ae490439b87490172129c65783c1214e31cc27484c324d627e40f8859309e232e205cc48d0cde196c62e84b322a231cc0ab8ccc80eb31f46548075033a32ac06285630ace0f441cc8f090aca3b9c17480b90b86172c22f84df18e60814117c421196108161fc848d0b9616ec621842d248212ac39b929118b903162b1856719560f441cc83f91e121594174866f0cb6300c20b8449188632d4892819318e60ee485384b280eb31f405c8ca90b86172c2b18565074208bc10280750e56117468f89e50b22278a03ac3a100ea035c06c80c5082e18c462340758ac6159c1ee839907f20e8403a873724821cac062c5630ace0f741cc80b90b86172c22e8c490842150c42b873b042e08341468ce304d6335203ac3a101720eb41e180c500ea0a34395cc0301e6320a062c0b907420f0c1d685630ace0f741cc83f90aca031439f8735014a0a3407981a100d61682146c5630ace0f741cc85c30b96173422e8c490842215c2a18991051a1cea1e1c3dd17a10eb61ee8267169e0eb466a826b17a2338a1d6c267169e105c31883ad005231141358c46875b0f0c0798267169e00e46678bf319a208041d68fd719ad0f0e079803904d618c41e18f1919b50f0e0fb83ad1fae33921d6c3c124c908162b18567195a0f646018417248e0e6462183f9005201d406b80a50e6e1ccc39e80c504ce08145a78c9b04d618c464e42058e921e74246803919720f0c6438caf094e31748a88c73075a327c0a582050e550eb66008cb907860e842c083ad0976468a643c3c3007219bc32d84ef22d612cc64f91e1193207fc93590a718e508be1d08c7d0172170c2e5846308ba06746548cb10742158c2b389e3190e163c1ee8f27045e279a643c56513ca170c2dd8581187a18e2641c54303450a36106828c98fb32a40bb819d18fa32c420b85c30ac6159c770920b08422f2c1cc8069194602dc126926298fb158c2b38c4316e6129c6588ca3195e12ac5fe91cf193e1adc65c4bf580ae068a2a1c0370cde158c2b3806d00d6015c0328161248e0e6489e866f0cb60e442598159245204a220bc5630ace0f6420b44c197ea150a117c681045d12fe6438c83097e130463e4c839a1e13146414eaf980632c25e5c66f0ac6159c32d83dd1796473a711c6e10a35355e370851c9a17198c3378043008e13a2683c0412151340620d851e99db04147a24ceb894a146a66fc41b229930a60af851c97c70104614468f8aca159c347427b959e02845f14209841209ec7a84ccd89aa141a664c27d203932fe338865b039e0b8c89c4ca9833a32a2638c083015d317e1498c3d051d313619f8ad898830cf41998a64987f03cc5834c3d8aca15a410481ea9877322c61acc73030a3142618c5c30b7618da614c0330ad2159c04581070049309e98192c912e930960b68529212530760ce8cba982715942b4820d03d5303e64f91d7193530269a289be8b0316046554c038ac6159c8f245819936160465c4c018aca15a48e34bff8ada33242498c5e97fb0b648ef4bf996ae32e25aacb5519c92b7e56f833315e12fce0798f1897df03b49128f1a97d30f8c5e84bd784322cba5e8c21709e12f36034847101612ebe2b1856504322eba5e5d1b307312ebe1ee85a0975b342c6384bab988632741188c98972f01749874b838d32494a5b9cfc118b92dc6030805d05512dae034806709e12d8e0fe8201197d2d861bf84b48b2b0fac2ca4417882e0e621dcc5650ace135c1dc4b4d9a021adc67644a7894e2d325afcfb11d312d5e8fc8c9896ab31842498cde96a33334675823118992d3e1068f50899715942b384ca969b0f6c92341cf8ac615a4124820f039d2cee6628d150ada341a59bc10d24212cbe1f084f0962717042e4863695fb046c60d4af79c1235441188e1c924b046c4924adba6a2201231fc6970a4e19f47718c110c7d2b3677186bc95372ffc369495580ae016c4aa850692a31494232895092ab1ab491087c292a34afc7a5871f1f1a19147ff48ed8c16011c02083ed1ee12096300935a8fcf015c02d85068efb183c355858c859342843be82c88fb31a8c19f8fa68f87010c02384ec8f4b199c7954787860e0d9a3abc5511c8108f611e881a8d6702c405b85eb1fe90ea60ee83a90fce1e247dc46a587da0e346144695869e178e30184c6862317ec10f85e306211a4e6e487011b9515e62cc85788d1f0f4c1dc43a98d4a0ea22cac53f0a1d16263888ff28b0f156c2ec8f4f1d3115663c3831e89e315942b185a089931a0492e44c7904a131c323913a898f3d04320882489370cdc8f344958f3620bc3e88f870672308221cc213039d100e7fa80ae8417082c89043a98bfa161a1c1c6e90dd61a3428c4381a0be143a1bac6530c961914190c33924e242141ba86d2862f01dc01a803305c90c265fb8f9a85d701dc03080350066017c94740fd94b220445224077857a19dc34983090b12))) (q (q (ReplayFast.packedGroup 6 0x4a921d6c8fd04ce239c02f8033006200d4030869d06060ac419983131aaa39c46d48df10e2224bc98d86792192053497d8781100e452c17a874d037f07cc0df43ab9dc6389a1cec5d90bc222a21ccc67923550e2e47a830111b90e2647b893110222432174c8f715a6243215fc2bf127614c448b42dda0361b0215fc5270a7a2462154c68b0bd90a4e02280410ba6171c14940a781ba08c47f787650ec21e4c39b8389000a029a13ec3d1254508261a2833715e103de883807705b90276035806f025e04ac03b929280fb1b2c1944049893a12a433a400b9396002c4e981e31396002c4e98077132e01244e8868d138a272423d809d0c7d012607b89c3001619dc36780491052082438f858f1ffe270438991d08093002c4e98049138e03dc4e18f79139e15dc03e89cc8413002c4e9869700ee265c33b882b0f7a027435d41e38a4e27220f0d055139101264e584f50016274c35089cb0a5a19dc02489cf1ef220ac3de86b90b222734345869113a240ac4e240498016274c07b89c30c1601dc4cb867703c227342ad81e313a21a3402489c483c7002c03e89d283c3272c00589d30d4214b432b868b0d2227444e288d5103a20ac822916e834b090482b40f781ee272c00589d30a6201dc4cb86770d2e209441587bd013a1af209cc6a3135503de4e5800b13a614c430086971dc61bc44e288290d221a3438f89cd1d32274206ac549233d002e4b0800b138a1a344e88077132e0c1c34889cd0cee176436988230e464bc44d5400b939601dc4cb86770016274407b90d3138620743de83071dc64a5c35e86c1138e1a642c780d48017272c33b86570d16429438889cd1dc627240059187138103de86988171ec24c444e440d5a1b6273a05dc53d13dd027618089aa80931b1423c804880fb01dc4cb8697060e19dc32b92531d32273c40e87830f7a1aec2c78e2d03aa1f644d5404989e64c744d5400b88f61b1c290855b00ee265c33b800b13a601244e3869b057e43aa024c47b0d8e10744e193110f96435c4d5400b88f61a5c5e18c11138620148fd91d0800f001c0058c7301aa068c03680f6800f002c00380d5007a0dfc2e585630b7615a4644807d18fe036c0708c4f18f2020c0718767041241cc2138c7718ea0e2c246804880fb002c639800700fa106c614910080fb002c642404f88361472026cce701b2316a005c19d0015012e593899d02d62c3a024c15f0a35002e003804f0272322c080809d1916001c01880d5007a0dfc2b185690096314461a80d900fa3274839863119322fe461e800b008e1a3c1e982c10f9e303c525400b807a32ac1b78cb9009201340178c9b0b02069400587170f3e1da488680bb03c104e600381e3027232b20f1c00701b603846288c9d00962f8c2c94139a29232c206fc449045d02760038019061a32c2027ccad01b603846288c9d18e2328a025c0310ad2159c6834007855203741cc80df05821a3c0038ce118f2037467284c3193a035458380dd01ae314c06a803d06fe19bc32d84b518c22d544f4817f013a323c1c384332015001e06f839905821a3c15480d701aa00f41bf85630aca18c41748007187a41fc6398c51195e32e464d858119560bcc2618ca7185e09f45ab901d23c22dcc4fc400785d20aa406b80d5000e082478c8c50800f0ba406f863107320b04347804b009e013401e839d20fe32bc64d858119560dbc26183ab02721eac00381e2873b0ba406a8f1918e50ba606f83990c6218cc67f42c18cc619bc17484e881bf0e6415480dd01ae037c06a803d06fe19bc338865b195a31fc62b8ce31a32082466a8f1919e60bc40d08159096a31ac65f82e50926331c1608b0087330aa41cc80df195a03748de8ce2873303547eb82a901ba32741c8c63319750ba61e98d3485530674621422f8aca159c89341df86de0e9a09ac1df026908062b2856903e207ac67441ff8c5a34b2090c44905d104160218cec81ef01ac27840b980b213c2045cd252426345203ac9b316a6271a01ec19d017201d46548c51011618bc5d78eaf195201d4628810501160f742788c9f193a080465680e118ba052c01585670ac6473c24683dd0732010401b85cb0b7615a4106821319363264689803d03fe32bc770842d0106009407b81210e961d347b791991e4a0bc41dc8c7283ff00f464e80e118ba00ac27783cb17960eb43af41058ace158c045822f239d022e757843d011632b42b18567020a037c621920b196104162a18c990412326c0d280e70116129c6578cb9195a0f340ff802d008200dc2b485670552310c0418025020a31cc0a4843105e2481c64f42a9993600f465c8cad079a32640ff802d0ac6159c1c887290ede0aa464f839d012e326c65c81ff0b96158c2dd842d09563c246848581228e31ca154ccb9079a32640ff8c9b007a00b41c887290ede025c0d285cd042a3ca41e88cab22161cac1339129211e0aa21c8c4a7195e053c0a48c9f18e60854794872b07223422395c5630ace0e761ce822f895632c2045ccb9195a0f3462e822f1886037c21e808b0296053464f9349195d022e2a18c990412326c0d2803d197207fc01680370ac6159c39387350e8e022c64592310e56452a045c2091936039c020808b166e31cc21882f31992329a395c48d07f20e722c9c66f0ce2045c9a58ca2845f08bc07145439d5e) (ReplayFast.packedGroup 6 0x4c2441888e5071224921c2c2a9057e0f7449540a3896e0f7425b838500c2017c18982bf006e018c7d480a3113e0c0c2848ee31d41028e25b838500c2017c189817d014623844238339043e4b5447540a3806200dc40880a3109d12de15f817d0863239c5a988fc86af0afc218892e857f0d5c15f88e302fa2d4c47c435780be0174018806106ae3ea442e88a70626068c47580a10606350a01dc03b0e9d0e761c48f3b1dbd0e2e0dd914486af0d5c0be88ef16a624121abc17d0a4e0d5c1c5839d09de13d425b919b104912de0198037123a24543468fd8873b00341c5817d0a4e0d5c018800f073a247425b868d05d221540bd80a111f605ac69e86e11a7d0e766488ef310490e2e33b8357073a19ec0be8697006600dc395858f0e9a1d7c35c86bb09de1cf425a80770d1a0e2a39ec17d09061cf23afc17d0a4e1a5c1ce8033006e2034402880f0fc6304428290d908ee1d7c25a84ef0aa91d3680487b50a8d1cae395867702fa149c1ab86970ede4254608879b0faa20bc7bc876520921d323b7c17d0d2e0e7423b847d0e9a1dbc3c98f790ec91e4e416882b0fc61ef43b047658eca05f23b7c39d02fa16443b2c33916291cae33b817d073a149c1ab86970dea20b441588290fc61ef47a58789212a402423b86530ec2163c2c8874d0e551d8633d8033006e436435c84ef096a1d7e03b868d11b91d360be90db0e7b23fc5a988e88e5745e458a467782fa149c34b8fa90cee1e6c41786f51cf205f233bc17d0a4e3ea441e83e90a1e05ac45045439f5205f4279c89f16a6228225bcfa911490d5e0be85271e860d5c5a986f910dd0d5e0be887306ae23821cec19902fa23c45a98908871314c441242bf82fa1bbc1c48713071200d4777805f006e018425b82bf129223d41898bea857f05f434b80351dde00c401b8679073a25042ec9309057e1b4448c439d82fa19e434b80351dde13cc2a18fa9057e0e7448d85310ced0afe2ec817d057e245c33bc6012099150e33c817d0d2e150c2ec917f0da20cfc472454382fa246c3b086d089e700c401b9308896f05f47d48031006e4c241c480351dde12dc1ce84f312321b4449d44f3806a3bbc1c48031006e4c2425b839d0cf21a5c2a186b909de13cc49e86d11235150e33c905c89e700d4777839d0cf200cc01b86d3228a0afc40e88170f7a3b542a38825122a229424181bb096a01dc46644b78d2e00cc01b8945129222ac48e867b0a622094416882b0fc61ef486c86b90a8e2374277893700ee3f621c4c05f006600dc031868d07110ba602f8033006e018c17443898a2a0ba62589175096d05f61c4817d05d1066601a80370d221e720bec1991112017c02e800f001a1cf42a18483110a220427a81a102fa20dc2798de68a8700cc01b873d0332150c3958889096a19dc03b86910d1a21b444688950bb21b4c40e87bd0e9a3b74440474d80be003c2a48f848e7b150c395819900be018c27785070a9221cc437931b214a2252395c05f006600dc031872a8a871d3439e86790ede120c3398199006a150c48c8915122e13d434d85231ff2243c777875f12360c5c74c82fd2341150e0cc87650a8622223b2c74d0e7a1d943b784770ce6120c01b87930cf2066401a875f0f3b17942be47938cf20c5c17e86d5103a205c3de8f611f0224ec49984f50d361af23b7c7650e9a1cf40cc8033006a00dc25a84ef10f6222433c85431fba21dc7d48eef0ebe1da6195927a8ecb1d3439e81990cee01dc348875e8ec33ea41ce475f910a21ec444886d111a150c2ec91ad0ca63ea4435830719e91d360cc88850d1a0aa40cc805f00ba00cc007800d006e018c43d8889034222342ad867b10e605f43a68483096e145441b887708ea13cc867474d9112220427a847d225e21ba39ec19911291cce6ce8d4b02fe379a349cf7f0b6a247a0ccc05f00ba066434987330e791d2e0c681851b911d1e6bc81891ac11cce93d8fa906551a4e39e927b00ee1ccc30b805f00ba00cc007800d006e018c0be86e102760bac33386730e121c2c25a85210a0e15240668d7d0d2606146f7473d80c2017c18a873f0e8e2384007800d02fa1cf447547478e7e018402f8315001e00343a388c902fa1cf4469474985620cf433c8b7b0f2e24e23a3c73f0022003c15d805f0276018418a87470652387a3a3c33d0d9a00cc018800f001a00d4346817d254a36fc6898ddd1a8636547108705026619d40bf848310b11cf60b68ddc8e67017c02e800f001a0184399813b06261cf40d08173254a1cfe1818307118d1cf6019803700ee0c5c39dc673096d1cde86183248e67003c01980370962486c7df805f00c6141c02e800f001a15240be80cd1fa11cae32b86650d5a141c25a47299bc21c046f5468f9bc243f46e145ed8a5e46922c9d1d30a19150e2928533110913ce0b5816910e50eb60198037075912a66cf93011bd10eb672792e31b3d0e261d68388894f0c1c6d6449d8a563b0a1d6c3ad001e00340bd43ad875a127447e887f00be0174490816d034237ba24ec05f00c6142402f805d006600dc0d09294875b0eb47d48711124a10c424e88e1113e1f7440b886f1e1623aa24ec811114249b480d87dc886323d4408890a87bb0ee440883cd92120aa448543b991e20aa447a43ad80be003c03083ad0e02239c189813b060621fc02f805d0342)) (q (ReplayFast.packedGroup 6 0x35bc712803904da0a721a7ce9910461c8c0b88f8885bb0c1c0cc805f00ba06847014199806a00dc0cc915303320c1c17489470d32028c45f890911e20cd45b24199860e163c34280a305ba0d3c45f819911710d3e34283070b1e0b741a7819906c6239c353892c869f2424478845720d645da16ecee305ba434a15fc17d014600d401b88c3057e25242f283630af6253c2c786a707710afe0be83070cfe028c461890b08ae1e2c154c7bd02fa1fb44a782e90b1e161447a417d857e0184154927b00be0c540be8033006a36c215fc5e7055205f4374868d124a017c031850924f6233c27b8eb682fb1c440be42a982fa1c440be80a305520d647c442a9857e0aa403080630b410afe0be82bf01460c8c5b8811c85d3028c008806103cf079c96042bf82fa028c15f86ab06b21f4a15fc06100be0c540be82a90d9e018c2d085e70e22182431b82950e7e0ba415f83cd119223844e785910d4d0afe39f82bf0b06231a174c063055201842d080a3117e23042c88eac857f0ccc8bd8fb8856735641188e7484771a2485f417d8476026c02f805d034605f405188c5115a2dc414b8e130dc2386211dc09b0476237c191927a84770af402f805d034605f40308315060e4cfa0bec09b00be0174030817d11be0c5418381a31c5d05f604d8271115a028c02f805d006200d45b881a315ed04762f386090c6d026e0be834301361a5c77e409b82fa047493d809b09e64ae414a8396813704740be927b01360afc44e409b823a4ae493d809b052a05f408e927b0e7e160a08ec23b023a242c34b817d0c0604741a782211656194415582af11ba0c5c17e83668477017c02e8063070a08ec15986e10dba068c174850906ae0d541d688ce86af018402f8315006600dc46484a711f90ace0be82b3052a0d5c1cbc8c90d2e0c1c1a18f95231d0d5e0be82bf013705f4110860301350ace2f3817d0c0600c401a825f1d4a086c2c782b306aa026e42086970136234a1aac17d057f0abc34b8b2a856705f408e83cd11921a5c33d830715b61aea11dc17d06860e1444e8697060e3b5c159419f82d622ea0bec0a311622d4c459411d82fa177c08e80a3057e0d5c0cf819911721a5c30191e906aa239a0cfc2bf033e05f4051823b115e226c45f81bb0146226c3678031006a20fc1978d528477067c11d88a91d32205c76a8f5b113d08ee15f811d04760eac77688171daa3d6c478423b843a180c0be86c500be017403080631d32161c40f87e3047602841fe8ee5108508ee74c88171daa3d6c40f877302fa08742ef823b0376231a15fc19f02fa0fe40518053057e10c444d42bf833e05f41fc80530bbe180c15f88a91212087424842bf833e05f42ef8681057e3f1c45042bf8d022b2474c88171daa3d6c470405380a6003c006801303320e5a0cfc19f006e30540be85df01460afc45989090c060d0c34091e90d46238215fc037182a05f42ef80a31f6a150c45f84c91161067e08e8357057e180c0cf817d0bbe1a5c8f443578d021a141d542bf833e05f42ef80a3115e1a1434b88bb22fe22f20cfc0a31f6905f608e80a3096e0f740be88b511960d0c48881991226176405188b50fea23e20bec031006e4c240be819f03320d5c2ec83430146131a0cfc0a3068622e20bec17d014600d401b82bf0b4617641d5848f117224ac2bd819f0b1e24b47ab882d0fd63f24473448f8d0a00c401b930900be017403080630332246c3e2853122061bda15fc031006e4c2415f88cd0da2234a15fc6850d2e40ec15f43dd896e028c01a803702fa459c1ee88b512260d0c34085d9224623e21eec035006e05f48b383dd0b52168c2ec8909124e23c21eec031006e4c2405183dd091e088426345438442178a263c8b70da222ea25bc5e1006200dc25b88f926120f7225bc5e1043e123e34a848e89230d3c263448f814600c401b88b51f6a4c242638601116d10c645f88b311621a0438a43dd91f61b4448043ab919e066446c43638bca067a15fc0a3006200dc8c78f41116a180498488b6823b047434180a311620d0c34b9103231d067e01a8037258905f62f485eb114504763518683014604746fe88b2823b1a0c2cd40bb806a00dc2f7857c814705f415f8431033e028c2a1817d06c6238410f90f5103e047405d88e2823b1f8c2ad86c50f7e047459691ef11d2163c47990db11c902ee33c8031006e4c2447280bb11d50d8e181819f014605f474c881d0f7a1b1434b85430ab60d8c33c86bb0fda1af494b858f07561ffc15583dd062e236c46890db11a6410446643dd80be018418943ab80be00cc01b80610922123c1898daa86c73bb418082ad06c5067e0be80a30a8619e480788230e4620743de8697033e00d401b88f10bca15ec8b3858f0e7e1aea1abc33f11e1028e15f80a306ae0eac1ee8fa911410f760be8b530b66239a1d5cfa911390d5e1ab80a302fa49ec1c2c32309e5028e0be80a3057e24bc116890b0b661da446e40a381460e14030805f07560af418a81bb006a0f741838e6e87bb00d41838e7287570afc1d5927b119e12dc46543ab82fa0eac47c8b5311c50eae15f83dd075623f225bc17d0d2e00c401b88c7067e4c2446686011e824acc41543ab857e017c02e806100c60c4c47083030a12068c1d543dd845a087c19282bf02fa0bac5a98031006e0aac19c83191f0e) (ReplayFast.packedGroup 6 0x16ac4b6901514b916ae2d591d9139516ae0b3816d13fd0e7e2b8839f154630b429d8c388b270fb4308845c8b0f006415d4583835a074a2bec21f1ef50e7e2be839f152d15f62a088d68aeb0ac410f87f8869f305c5f68c07181a0d3c54145718ae214d42978529185515c62b88a9f0a462a522b8c52d0a4e2a2a2b7c47d0b250c265fb83088047008401182ba818b0314293853514e51306912922902f50c262608309187111061418fe50ba90a8e3c48f4b02d60a8c28685b5088115ae2d386450a150d461a8853502da1c822a1c51509d514465628ab714320c0c8ee89868a13155c40c86d689fb15248db44f38cea12bc264c37f0079131e33e8acc896f14a40b48f030a1d129e180869d0d79126619f86a30562079c93888170dad0eae1f483aa8923177c8c09008891f0854108825a8913179c30487110c6907d60778245026b3fd491d40c18d2e149c37840038b5a16ac818400183ea1d4c3a080c10002000c09a431b8ca60c6a242c52721dd115e24b86bd02320bf4171444389ee450a015c129003e0732014c029005a00bc0158da71a7210846d242c98d0a0b22220c653063d04162ec8e991f3a041221dcedf0f621102082c02d005e1a042ba400d801a0412218c00d21610ff60068af887e7003492843e5801a200a1eec00d0f9d0f360068fea877300341f9439b801a3d220e4c00d090904ae0068f44804b00340124071801a01c204ec6cd0ee901be04e806b00de04ac097802103920e6a1d6c5230c790eae19f934e874f2ffc01e43978ce61e921c9c68713dd0e1608d8ef486df1a7487d43638d0a33d2174c60b05d10b962e882e486af1a147d740c58dde03121aac33f18810d3e2fe8442864314ec84b41df877a077a08ec71102390c7624486a485cf01dc17342e380ee0b8a18bc5e923210bae33f931c85d30fb487c42e58b82408216ec07725090afe33e914085531abc85e42219dc6301210bc679104d07a69778e1883cf0cfc94141d7805e462a0dec3330ec506e61259260833f1c7c3c482af22e216a418c419b801a0e5424384851e9202b421741378d420c8207bc13701ee032e065887482fb05b486a8f7e826f226407bc05700aa0104021819b1f9e3f42067cd4d1cb20ffc72740cb96a621c2061d1d11f9a085c235860b07da116c51c83d709e102f622c84530ba902ee03b82e481533b8c54184f514fd028e0aa813b027e1384088409b9e1a116492540638866031453a8525153d01260ae804901ed00163a187a7018600141d34061874a44d202fc7bd0f061a74180917705ea163c751405da3960c1c8ae4053855a0c0411d40379c920d8471740358bee08a4056825e806701dc15c82e68063052409b40278f1e3e1c3cd88230a22004e2d386d6801f1d8c3c8929e801b028c009800d001e22fa006c0a3002622cc45882b1004e00342ec8681206e067c41f40278146004c45983331161004e0188027006200dc065801311423054484800d11c20c0c9a34031801a032c19a867905d60aac1c992b48027004c19a802786762382009c00f052e0034009890916be0c0c4704013843a0a5c00685e10dae032c40b88231e0a1c8c18c836505560bf418b401185560c62007c035006e4aa4065400d82fa242c05188c311ea0884006809b12ae032c02989491efa1e2c181867b055100360be80cb00ee017c007800d006a00dc05d89490022004c3178f2f10ca242c49f817b02d6378c6ed856d1bd9004e0be80cb00ee02ec0dc8949006a00dc0098fbf1c0238542b68e1a802705f40658077017600444a285e90146230c01880372612247430289490ab600d42c7862d08560f942e9825f127e22ac3638525043a177424c85b70f9a20343d193111f0224bc23b864b0ec100460be81b9006200dc984891d001a017405180cf118600446c280bf112900460be809b12ae032c03b80bb0bd2018c03080110b423e2482885210662028c4618031006e18c421583e510ca242c49f822102d6426418e401182fa032c03b80bb1292026c4ab85e905d2253c2c88031006e4c240318013076e004403080a303d2182431b891d001a0174067855b07f220cc46182bd0066009c01a8b711d7e39ec6c88ec71abe36d4745822d0ade02f41b7843b03ae02a448581bd02fe13f20dcc031006e05f4065807701764c2401a82950146230c14b88ab0bd2097c2e9842b1f7e2194006805d019e252404d8957002201840dc82e903d2253c2c88d7b04d6383a0dcc0330062003c006862d1aa2368c0bf81751bdd06862e9842a8333273c2c792c08197032c0be88dd0cf206642ec83ab03721b520ccc0cb02fa237433c819903421b5a0dcc17d0196237433c8199103a1ef405188af11920cd440b8f05256a193461141a1903a1ef42c288c68333032c2c7819911b2026c46f80a3002201842c881e711b5032e0be809b0146017c02e806100c6032c46289570342163c0cc894d1d32205c7828457121906860be809b12ae0c1c34281b912960d8c0d041b982fa026c4ab86851d3220743de858511ed068604d817d12ae254c34c91170d75066601a803722a5032e030805f062a0afc342806100c60c1c0cc856b0bb23a6440f881d10461f8c3bd87bd0e460b742c785a10d76436493f85710d8219340dc83c7058a05341a7862d06ce0db4051805f00ba009c00680cb0342))))) (q (q (q (ReplayFast.packedGroup 6 0xbce6e78e9305e639fa12bc25724790df62df876c829700940e4837c823f052c08f41d183a2453c26e4145828a364c0a38d948c1f2fe45d585108c0b197c39d412b822e04aa2edc1871bbd16f653d8a7914622e0c53b41218d1e04846b381911b6d15561768dbc89f7155407084fa89bb15a433a4051805a15b41e48050828b052c0a28dbe8127137404983588b6335b406b8d408af337bc6be81851b95155670b8f371b05083e1078215017513ee06c8d74846308c428844d781b2037469b44a389be050224bc5e9267910de2968523140d04360868437197910d63f9875122a10d960ab8506821b10dc08683650d9a173c2e28d330aa20c24694922f08bd0d9608686cb06ca10dc697851d0a360fe4699848d0976154469484d70946345c6868435070d10de36583698d9a1c4a1b2c6cd0d961c4c335866109ce34bc7eb85cf0b7a1b2c28d851d094618aa190c52916910c165ba8ad3177d043668e86cd0cd619842e785c50ae204342738c8102c248b422f8c59018a064c182410d82a604ec0868c95245a347436685cf0b8a117c62c80c5031a0c160318a7c85ef1c0438942b385aa48fa14dc5bb0b9610aa14cc43722661c740ef429780ee0b5433a426b89ea0c820f9c47b0c7d060e35784e882fb0c1417b81490d7905e678a8d9682431a3c0c581871ac10006135800081f303e407dc74b0e8d03e66b38db7032637aa068c0f9013e0344138871115a503e604f80d104e20a0436482ab136e1c440be812102f226b2068c0d1013e1b1415c82bd0ce2199c155866d0cbe179c37482d303e605f430490a50122148407c8845109225dc4db821f06321e3c78285050f2a06746f783690aae15546d1829b053213dc1e580fa81f3027c06881f302fa179c15c86710cda1824048865f0dd20b2c07c81830bce0acc7f989590c120a5a159c81112cd0a5e18182b322f9060e0ce818284f30c0c39c41f3813e1b143778ad3055625dc4db821f06323e1c41881f281a3027c36282b705720aac388817d040a03444bb89b7043e1a5c18c8f8710620e247ab86f5135e26ec290852d0772400c4d941f3890a26d20ccc52713e9060e18187391bba05b44c140f985a2027c32f85e70dd21c4407c817d95a626fa07cc2d10cbe179c376809f0d920aac07c89b7024226b44db809f02f326d40be895e82431a5c28a89b1136a19f4001c47b0a4e000c0bc40f985a2197c2f386e90e220346569809f8d8a0af433382ab135603444e8869d13960c0c09080f91382027c4bc81cd13a606642bc882d105606d40e587e30f061ef44e682f50fda176c0ea8183139d048606889d10bce197c3ae86ed13a60b442bc409f845a26ac06889d10606179c4e5884d10a21b1415b82b9057a19c4333866d0cbe0fe409082970af2274c3888fa50c121d7437487db01220b4c16585191ab237cc1b28daf1cea3a34246809f0f3209e43de8e83092e07cc27d4297935603444e883030bce272c362865f05a21ba438889d31f2a0662090c3f9135603444e883030bce272c34e86c50ce6199c155865f052a0a5c4c7860d0b620b4416a86e90e22274c0cc882b10521e0c3de8f4b06de0bd4936813103aa27144e49009212a271c32290b50b0a13bc2c784b509d2139c71681210c7116c606889d1052e263c30689ab0606179c32f857913a61c4437482cb056515e64d580d113a20c0c4e5869d0d8a19cc33382ab033220b441587eb0f061ef41b782f50262075424b84ef09ea271c27483a10af2273433d87ed0b0a4a9c4e745798bce15e479f89cf0b1e1f9224bc3030d3a42d435f867b0b1e3cfc4e642b3845a1f6c15940f993961a7428a89c5139249b4771867d08f61b1c4038805101e1ff47a587bb0efe14142d8849706de464c3f080f881a303444e5438f871a0092068c9ab01a2274c0cc88290e3e20ac3de87dd1d3225e44e6872d0b1e19e42c24199a1a22582068c67301a2272c0cc89c3071e1c044d586710cce19b44b08359033a14cc18186051c5625e416582cd054208948e0438f8cce3dac06887070d9e214c15b82b90ce219b41ac819d1cce14741cd9161065638fa0ccc2b9056e185442983f313561b1433882ab0cda19e4181860512f230cc2f5898f0baa08a40128199103a3ffc74c89c1071e27320ccc3030d3a1e0c3de82f50b0a07540ee81988c0b1f74411872325e22582133c26706b103464e586f7131e27244d586c5056e034430a860f1386273c0f7852503ba3a1c37f8e8881a31bdc4c789ab0d8a18144e18961017e06741818d731c42445406846438b32273a302c2b90d8a199c38789ab0a921b744b0421d8bc2087436183eb0c0a190c3e487cd103e3e04322900e8c87193c32191ac8def185c36788530d8a0adc15c86710cda0674722851d073645841958e308dbb05044e38133033a370a368c39b08550d1e1a3834d069226321a3c95b068e257a362c6c5066e0ccc4af46c592c20cf44d546a98d561f4a353c16d1ec23c148438ed885d713d4175417d8a520fa40be46a588fa14ec286469586c23f7a344c6e11bdd13fe24184ff096909160b58dde839b1c4413841ab848a06ac0e646878942146a33bc3371efe05b49744137855e1a1409b44438cfa110a328d09921e518f635489be8b0f006c2c345e3984e299229cc9f70a7227fa2dbc01f025116ce0bf8d988b5b) (q (ReplayFast.packedGroup 6 0x21966cb814d1c6d20061e583c51d690976085825c8edf36246e880d91d09160e1368d7e835b160c0d6876e85370ce4400422f845e0a6a137cd711c6209bc705485d89d6398242cce7d1b01215e255842a834b03b40d2842490ab0c3c70f44b38966103c25a4853a1422146428881c81eb19e407a48518f7a3b72427c05517e9213634b8307055e0ce458e915a909730447cf47ef96422c444088b028d93087c36487ee8733151c1cc88070b4e4b2a423c58f07424b6c4e74843836a497a420cfb91f0643da253c67f094d20fe14a81e8907b02d499380b68fa7006c00c87d302591e9630587671faa1e92409c5eb26091dc6183830316050cee19d8efa8473087c11c87711ec23c14409483786062cca007c16b001d20ce97c825e9063199425a400f8666003a25ec333097920061a18c4c897b19e425e45a586ea0ce401388011e6a0c6a25ec2b1097a4c6a0cdc5f7033512f62d290c9097a1e041b7482785423e4484e8c3301c63c5c1be40f59ff603d22acc691246d017e156805e86370c6c96840f582d603d42ac47d38bde1f4a2acc6d3102e3d840b5850f0a1a16d43298558822f049408b47d3872a1a4494644698bd23f54969846889e7198c2794089a0ae02dc78d840d084a10442f48089084d132637d8e3e815f179c3658707015e093428a8ff3011218cc3e984c9084d0f263898e3e82bb0f240ae8506904b183415092868ce712a43708178885b145421645cf91da48222e2ce63094a05fa2d9cde10b66351a06cc0d90ce5117e2e285cf08bd08c61188e8e90333a446eb8d8f1d3e19cc74447d99bbe06246e047c98f92391a0cac7d91bc206546db480f9ae206346ef40d781ae3be2406c5e71f41201606b8d7c900701dc5e047fd8cb619bc5b0803c853700f41bf829a866b0cd4511833314411fe61a08337067a2b62279c65b0ce219bc279448f89ea2afa0c8c4f509ee2f520c3c1871b16374c0c28df6830f06446b581871ac90c5627b84f5163d096e247825b05b60c523f5c7eb1cc108c65ae8e770462356a2cfc59f0b3a01c21bcc3d906f11b0611586c08feb36346fc81851ba9082610484dc88b3116492647f38836043421247eb9cd2154472d47d98312063c6e146bd9bde35f40c58e48847b38c435e8e1e81cf11640738629047905260a487d88fcb13d44f4440d81de10348a647d9829e36fa016c02f005a381a206d05708191f266f581871b91097612e867480f71a8435189b280f301ec03c87c881fb03f453f47d3a5b2470a3e7cbcd23c514462f085108f271e4c4e847cd8cf2437a261cdc71ca6130c72e47c58bce3b4a3dfcee309ea302a239c47308e201c23ddc06d25851ec611380248f5725bc2c889708f4f2e7c2328b928c4f187431343f58bd60fd22e3c5bf0b8e18ea2fcc5f914c5014601e805103ae3312347c5cd0b7615942b481ef1e2e4cb434747638c1611ac3b18fcc8f4b1d9c05a914d0112117a3d1cbb715a62db23cfc0ad071d1e765e38ad316f91e56206863a8f272984506417f9b42353c0bf8dea8eff2d4c5244775941626dc5a989ca83d307a4714476d8eda27ca3b7c5ef25191db64e98811137d017619b805c8ed7182494346278c4e17520c8c18b032236ea0a5c37d04be08a40a54103820637a40c68d76853337a47298d771c9e0a6472c442987c60f7c31c43db87be496a1e4c3db08510ef601e83c9077a34523b4cf0b174d1d9633f867d164905d600b80150082010c0ba8fc3187620ea3b1d24d08b91d861a28e4686230fa4188475f854a0a9c03845098bbe1194284456b866e14a4612864720c5125636b856b0da9004e1ba83390a4e121424a88290a161c7c00947538bd22de2151c2a30672176641484848a231764288427f85e22d2a13ac27504fe17523a8c18d1ae5164e1da8592800b1fcc0028754883310640fe474f87da2f223a5c74f0e9514ce29989e10a7e27fa299c5290a66277a3a7c74f141615044ff474f8a5214d450340c592ea25845a9895e80c7018c53a80c514f915d6363930a86930d242ba468f8b861a3a234c60b08d11a4e29486928e9b1a1454d474b92d625d4293896c864329d40628320866b0cec19a8a3c84130d041044747866e1daa1c3ce55070e39423a1c3230ecd1d064bc8b5312ed1cfe1c28afc806f00dc70e45398b96170c22f4437a27e2054071876707da40f20ccc199141610dc4fe41998a7210dc0cc473d936a2d4c4e4425da44e0aec0d9825c8e7737a46e381891cc51ce66f78dcb031239a22d8c32b0652094c05d41fd8882206a0fbc1fd03ee39b226bc4d70b611cae6ff8db302fe3572330cde50cc2366a214c3df0851000670e8d7d0e42372c0008e108e4338bc6e582f11c211c764b3895f1022258238acdef1b96061c724423d88a608f2383c24d25351bde141835885a30b4481c46ed8856147236ece411b8a061c6f2442d87da17cc2164673828e19ca0d0c5c103411b061f880948d7f16ec2e584268d7b0d84709442f8b76172c217438f87360e3c0a5468f8b9a317a095c6710cde04aa339c2f1000113162b28cb5193e32ac6398c9b0b0213141788b688c7f093c799404980920b4c31f42519b8e39140c38de88483090412885d4820f0214083817a84ab1b34957424384860952330c17f1a9118fe0ae90128c571afc32086c089bb0d5451e833914a1) (ReplayFast.packedGroup 6 0x146c28e86cd0c120a9c0f581130c6a024405d4035833a4cc40ac86cd003e0c8c03b80351f2e0b4c343809a806b4cc40ac86cd003e0c8c304876b0a3a146c2058415048600d4758409b813619d208ac51d0a3617dc42b4035803e01dc01a817b218e0ae408a84d32456058c05d41eb8c42102c28e4159803e0c8c0f582a102ee05642dc835d07b205220acce671e5e056439540918baa02442078017218e0f8c1ee41138cda044c04841eb803e0c8c0ce80691ccd060e2f3860903064c1a0d9c4ff260d06c6212851c834318243ca41838c1217a420684030c75052e268921e828717a430584031f9904be31d92870bd24a22096c12d05de1552096c14b1b85042e18383031459036e27a8a4480fb10a41b240698a9e3f3428e403983ae32aa014c1d700a2345200fc19d003e0c9465180390d96007c0148767064a06742f384ff081a4c1c7fa8f1b238601a4033863b0c7238e436d871108421094399854d0b26153a01cc029003e0c9427f803905ee1c4c366819d1c72147421281a500fa415a01cc4ff0052007c192819d1c720f2466f851d0d9a17a40d2863a805300a401c871102ee007c192819d02f231bc1ad802100d713747184039803e00b619281288053007c192819d02ee05e471c8c6f194a13fc28e851b07b217a425684ab0942153c2a5830f0d5a0274085901300da019409482f7004200a421581a1242e0fc40d882ed04de3ddc51040298fee4d4a010ce310bb6370200fc19d005a328c0a180db007217d436580290e2213fc2a6854f1fea007c097812d00da01940108109016249641f6873108d60b9488484da803f036c0a180390e22153c014854d07621b2c2fa84ff1fea10dc637802d02ee067497f89290d1a12ac8ea8871061a4a74035801f0306498c034911d0e660d6c0f5828f0242082432c41438072036c2fa802d0dd60e0c20d85f509fe21c494340db805a067401c81430e220e8c06d414b85e238320a2c01b002a0064114843081b70d741048e30807300a4016803901b61b340a186ff0df642ac28d85eb10de12b4250825c81b706741e44039805200b40ce8ca51c72050c38986fb036500a6016819d194600b40bb819d1c7205e401486cb0bea050c01c87010dfe21bc187819d047900e6014802d02ee067471c8179086e17d4365854d0a9e13fc4378ff5061a498c01c85190842104c2c9873104ae487c1ae8779075e487411e403982f217d43658e3910de24a494e911d06b608f2014c02d02ee067471c8179045a0f2428e86cd0836108420987451c6a35c401c80db02520bdc37f8e310482095c0148e1324c609b40a2886510020a740fd8e04828b099411e4143805a04a60ce8e3e823b17ac304929d01de43a203ed11d047900b6194802d0dc2067438881290a9e0ca401686e10bea057c03e819d017a08941ae811c82530d6c7c8811d8412391206bc6ad0a95026e3828036805b16dc19485f502be01f401682630aa100b62db832926621b8c0af807d023a00b428a92eb09fe4a1c11f863f24b24234356854e805b047499885b723aa31bc19486e30bea057c03e8177033a0514304876b049218fc15282a1013644a428c84ab0942035c2a58fe90976027409481b1028638bc0fb802c81af31bc0ce843306b21aa406b4145a662146408e93310b6e475463783290bea057c03e819d094213fc2a6854f250e43a40c18433054a0a8440d912901af07b406b411d8b6e0ca499886e302be01f408e851508d64bac0a487050a9d04769988519028a182499885b723aa0ca4371815f00fa0b04222863f065217d499885b709560514304807d02be1b8c8ea82c1088a090c1fa82270892067408e814b0e0a1aac3d08036858331bc0a4854b0e0a0b020a5d0130216015c0a54145a662146499885b723aa31bc194815f00fa05dc0ce84ab094213fc2a6854f03063f6c225844507ea40f4121863f044e2c4c1ae84d7028a1e840908209103116de19485f502be01f42db81770b73067475845b7849a154612384ff078e4a1c7fa8795088a1f3a196c41b23c5041644581051125007e00d801f25c202c2035c06700d63ef215dc51d0f3e146a131c24d107a0cb20d9cf8b0a3a146c2fb84a1095a042c33a9227057606cc13141498a9649542a740d782ee39840a48d511bde35f439080d71b950f6628d83d90a3913fe304860b0a9d13ee5088a1f16a6283a27cc657106107260e48474876f3c8c1db4183876a060a1ecd30909564ac21e9c019202e1542134c26910b10f1608a915485e71464733402d9bde372c72d83c5020200b2176c2ed05e637441788e848077120c1e983d909c6195c27f402d9b9635f40168721007511d61ca8691096907b60f681ef00d616da1d8c65d0cd61994337848325d505160f7902d076213e423a85b8800313ec0a28000907b20f47f9886c90e31b2c0af886f81da21ba176c2f305de0bb46e6486f834a4a72436c12f025a019491a413581de04d22cfc59f1ff9187630e840c90d73e4482b8f8e85831eec16090128edf422c7ae80eb09e21aca399c1ab22d1160e370823c84d309a42c146599d261dbc747403b81b600ea2a8c7fd096a19647fa40a79c66029c71e402998ca00a463382568797154439940a79c1638140538d44878f091c12c85d4877f0f2c1df8ec0878b0f1472b83c71c950f161e583c51c99))) (q (q (ReplayFast.packedGroup 6 0x38e401b862f02f2049c25292051c6e4c3470f4037800205dc71c8179003e01dc05380370d9a182493c851d0a361a1c2f4812700de0b3c189867504321bec31b406f8002029c11e4037814e00040bb8e131c7205e400f807702860b3c0ad82db0626082c10c806f02ee029c00081791c7212ac0a1801f00ee000471f87130bce05e40ad8313242a086416782db0416096c27f854f04e6112c14480368287000411e40a78002019c1ad406f8a3201bc1fc80a681ef132433a40ad8002019e3808e3e806f08c4134829b15bd001671c8001833a00dc0008671003e019c00281cf015a02bc684820f223202ea056c177214e3f0a002c0670002057c2e185bb000a32c43708cdf0c7500160008037003e019c0af85c30b96173433885630b7615a465886e1000a18dc31d843907c202ec0068d091fe6496c0bb809480cf019c7c9800100ce073c01b801f196202b419581510086172c3af811508e21472056ccb1008619c4067820f017614740aa847280fb0034056851c80cf000401b80351962146c85387fc806b170c2dd8034806f000400f8077006e019c16c807d02be1c443ae81771f86337c88f83c280fb007c03382d9000201f465880f71f26033a07bc001196205dc7e1824d19bd01f603380010b86158c2dd856500fa444c31c407d8002019c002801f05ae17342dd832b04be32c420d8d56800b170c2dd80050c6d019e00080f7039e00dc03e8711187a18bc319803d06fe172c2dd832b049a10ac6ab806681ef000401b807d0e220bdc2e185bb01ee18e460981428173016c05c41438b9a170c14581e9019e040640a80d98b9a170c145817701b103de01b807d0e220bdc000801f065605dc070909d01ee205406ccc3b066a33bc63d8cd319ba036462a40f78b9a16ec12f82df1f8503862b285690d1e07bc22590c4819f00f41bf85cb0b761bb203eccbb0001019e2dd85cb007a0dfc2138563193e31cc5fc80cf04fe326a01bc001197647c43894029993e051c639401b891a00a2002cbd70c7500060ce800500021b2c1954001800a000403e801b000a019c3b381770002007c03b87130dc219cc16c82d31c52133c01b40db8dc20caa03ec7110655019e000800506561c44000800506561b7c370801b003e019c03b80f70a9e13fc03e8ff509b60ecc1f2407d8a9e13fc174930680cf0004002832b0dc201f40bb86731a12019a03ec01f00360004002832b0dc21b7c03e80db090601dc37f809d260e3fd415b82b905a618141c68b971e35036e00f80770a9e18740d984ff063a173c92c8ff507ca038203ec001000a0cac370801f0036120c0bb80770ce60b641698e29099e027401bc159006d019e1ad812109ba391201bce1906b620fa00dc001000a0cac388854c800305dc00f81eb00361d0c0008031a14e3ac2000c01f03d6006c3a1800102ee01dc018900d0be63fcc75882d300fa398401b854b015202f437b8714806f182492a81b11f4218ea018c01f03d6006c3a1800102ee01dc7588e6705b20b4c37285190942027433a854b0e0a114c22c8036803707ac0008005030607ac00d8ff3003e40340bb80771d620b6416982df214e01f471785791cc202a425d84db1caa37bc6a88dcb1c120f04402810122ae1d54018401b83d600040bb8005003e006c35681831d62399c16990dd0a31006e0f58001000a060c00f800102ee001403b8eb11cce0b6416990a700fa38bc2bc8e610152128433a87051c920d8400d8dcb05de036a00dca5d152e29b411c8a168003007c03b81eb0a9a00042a7801b05a6136c2f983ed0ec5006e000854f02ee050c758400183da14640028177003e15340f68001214e01dc16984db09761234255854f00361d9c66f87070b8e487a00dc35b0e2a13ec2a784331aa202841c3400183d607b43728177000a3ac43b38cdf016a1c1c05b930700360064032806706b6445409d8f310e2a00020fbc45303ed07b600f81ed03d507de305844b249a18ea0f6c0770dcd07ae002832a836303a420c41a186a60d3459e413581b62922089d2590a9d03862e985c90ba2153c85b854c80fb129498a4049894a13aa01ac4d500f900160ce801f064600d438986cd0c120014024824703610126002801f064600d438986090bd601dc37d82550d9a0bdc08985d50a3a146c1f783f101c20adc16983e50b66010414980488227001400f8323006a1c4c30485eb00ee1bec12a86cd05ee089c11282290a3a146c07082b902260b4c02485b28227010482c8455071d038603b867521ba127c984854a80930ae419a81210086128c1c74005803e0c8c01a82f70092093400282d903d1001600f8323006a1c4c30485eb00ee1bec12a8049049a38643668247026a39641e382f70e8a07a416580a30cea0484002908d082212ec26d8298800b0dec3a280e11fea4a741fb92230866113c1df8d9f0986394c6bb80051b8d012600f8323006a1c4c30485eb00ee1bec12a86cd09520b6416f80491c52044c12f81598c5e399435b8e5c8227007c19180350e2601dc37d86090bd6095425482d905ee08fc0f44035806a0964126824702261b340d0811c82274cc400f8323006a0934034409182c645941894035833a00d499881590d9a007c191807701220b4c3438675013a1c0c31f809ba11a1472048c035047e093c124933102b2007c1918eb1003e) (ReplayFast.packedGroup 6 0x1c014802f8172011c02280430cc619bc2b287c30fce12fc2c089348053003400385630aca219c4308863003619e474c86990b2213bc8d4401b9a1602e402380430ac6159442d886110c61644045400d8002328a003c02f000e00a4006801b240e2d34682402f801a006c661800d0722003400d8125000e00a467f86e10656003400d8125000e00a467f86e10b9600ba003c029001a001c33185c30b9619bc317863117a21c241eb84e308b6039a006c01b001a30fc2dd812d026a0032014c01b000e198c337804922b20f5469384ec801b328c8fb801b005230fc00680ce8053328c00d8039001a16ec2e6825f0655003600d8f1d003633ac02785c30b7618e4003801b1996003200dc19d1946006c8fb832a8037006c1c8815f019e328c00d80070b8616ec1268cdf0ece14e401480db0c6900a6331866f0aca163c5f484cb0ffa480c271811b069d006e6518cbb0dc20cac00d8035038e32ec3708029006a03dc2dd85c3000e18e4027851b0a3a1ff43a98473045e055c28091f5098900d665d86e10b76170c0148639009e173412f803d06fe158c3074029994632ec370862d019e00a42b18569011100a6338920f0176006e65d86e10651001e003803501e2480483f8c3d0052006c2b18565006e007c89c803f134626944ca859119fa044c644403fa0fe330c6314037800e19c4014803520fe330c1714035994600a60ce8028805f093408a4029800e0e4400d85c30b7600a4370863480530cac003824d019d006e0038bd100da3cbc3178cba800f001c00d8c3f087a158c2b280290037006c65186e11839006e003801b187e10f409a801a8053422c7ae85a08037328c00385c30b76006c2149158803716ec2e18007005218e406f8cbb000200f40178069007200fc01b803519be03746ab851b07f2006a01accbb05ee00d4003403985be0ca201ac5cd0b760ca416f825f061a01f404180e101b100be04280ec805332ec00382f7065600a420b85c30b9a16ec12f807d18260a2c0804029843244a2003c19d194647dc0ce8006801345cc31c4007994601ac7d68039077a000401e802f0aca30c405680351aae146c10383f9091a001c01491f300a23c5c674902703ae0024678811f18d101468f98029000e00dc0288cb8806b01ac01c80ad1f5a0ef4000803d005e198c2e1866f0ce219a42dd865b016618e401a8107000e00a48f9812b079a01cc1ed820107f21c9c39a80a5188502ce2e185cd0ce216ec05d832f04be013c31c40ad986200f41bf85c30b9a158c2dd816301ee0bdc38984290c72141c379832d04be183a01cc06b07c613c484d848d0ac6159490e80350052001c0f88fad007a32ec6ab83f9007101ae056806b0ffa19c42b1856901de057c05982e3003e074c631899b13463b8c1d38d24816701ac33880ef02be02b4059812e815b02b409acf5d211613c2056cca300d701ac3fe8e2280d7170c2dd863700021ff42e185bb0c7601ac2e185bb0c761734597821304be1ff4056412f85ce0c3a096c5c30c71049610a912882270bc466c403f807a0dfc2b1803f1676217a083c25319bd03de01e837f0cc619bc33485630cb6084416b81d081df1ff428d40dd993a037462140ed8b9a16ec419832a81cf0c2469840b3807a0dfc2dd8569042242b201bc03716c607ec660406980d232ba056c03d06fe2eb45a8897e8113094c21c400d8cc619bc044800d238a020c27185390995022690186630b86172c33785650ace139c8e4845b097e44fc07c8a8c810b00f41bf85c30cde16ec5fe82d9065e0f4c126830d24c501ae680815f19bd01a60a78c9e806f2d8c66d4033803e000401b800502ee01dc04d80330c121b3402190a7014638e417182b7057204ec25180650576022201bc0690002001401b801f00ee429c05182e105c60ae409d8065010a02dc125806a810b000400f8077000a028c85382e30572128c01b8e390e8a106c209921f0a9d01ae0008005006e007c03b80a3214e0b8c15c813b00ca1acc306835f047900de0bb8033a14e05e2002c037000a000430486cd006602b471c40338166021400286cd006e1d1401980010c1201ac2f4863b0e024454090886b066a38c2035c0b3000a1b3401b860900d502ce00280011c7e1c0411e4085800a1b343048037000203bc71c4033803e000404286090d9a01dc0839155078a00cc37d81b9025e491405981f480d744543594005800a01ac365851b196502b607681a50d6501ae01b874502ee00041ad812100d5001600280698d961c4c65e400580d200140bb80370002007c03b8745015a0a842f5835d10de048430f86e901cd02b6076929b20ae044a034c005015a1b2c3898068815b05dc01b80010e8a0d6c09084dd015a24a427f86b3222a08f200ec01d239103be077841b0d65039e19a80ad8e263aca037cee315c900de00f8077000201bc04d8e39006e146a04dc5e7232d00de00f80e7056e199c0bb8001006e05e4093806f1c7212849028e1f094a38dc25581250c121b340568fa50c6618a404d84e90a3a011c368409b800238e404d85d5249a06bc090812d0269039e0bb8001003e05e40378e3909421b3403b80f6814f046c0ec406f803e05dc0008e3f0e261b2c01b8e3902f201bc28c862f0c6601dc2a6854f01ce4c241f6921f09b60f441bb82b280df00040bb801f1c7e)) (q (ReplayFast.packedGroup 6 0x5ac01341f780ee0f9405a41f5813e03720ebc52303ad07c633c931e83db3b9c20a874e83d31e344168c2083a705b40dcc5291e261a4c3cd882121c9009e81a8645004d048e0b690b30f2215f2050c0a1004646da050c19d00460144050802302460c120c3c19d1c5d05d60ce812386b600da05ec67f20c102e61f484b681470d145a14023830e145434684ff0146153c0d9809b0e2249540f680230b0e0fdc39b83588147061c34686cb0a92028c05c84df03da007c062819d0245028e2a485e7030e1454241868d0d96028c05a86af09c206741ad8033018a04843a380bd089610dc6f08d4704361b740ba81e908020fec0ed81d31405028e0c385490cce07b400f80b30372145429084830d1a1b2c0ce874703e213a4051835b1c4237840ba81e920960c1c414899f132e3d2c85941f1830e15240f6819d09aa048e2f386cb06b60c3c09084530246160c00341ed81a207ae0ce80328373152400f80c4830f065c3e28001018a065c1ad81b90a0213540f5922d030d07ae0dc84d504a106e63469083214e1f140008197018a06740cb835b04a1028605080b3939602cc4d082af03d625b419b89f713fe16b429d856e816702cc138898503d625b44e589f7136e04cc15881b91f5507ae059800f03d6282c1a280a71fe6276c4ff874b07d21a5c2d6838083d7029c059841d13c23fcc4ed83e703661ab400789ff0a663e940688331134216b432889ca81671c443ba40a180d2003c1ad879d01661e8a034c1eb039a16b40bb819d03da07bc0f881f50dc246246f5800f00d234ec13d853b17ca028456841f58b5a4b320f8c5ad02ee067405385151bd107be0ce8dde83db00046ef41cf839e136484841eb82ee16b40ce91fd061e3772007c1eb154625b40538a9703da1ab45248a8d08fa297425e800f1542162453641ed952e06744b6803303d62a8c8528aa121ee205c7828a49037a29720f5c77f14b907a64ec89c102da258a097c30d19be0cb42f5812e80c70c8403141d9a5be026a0ebc16b23d5074e4e7816b02da25c20e8c17702fd073e06d8f98838f010c272414181b605020d9c4830d1a0272053c11b01332e940d980990dae208c3918b5b014e0ccc1b341b3983206cc5918077070a306c0e6809b0e222b2c10f89ed000246246038b5b15060ac47be813303731e2c3c1804e836706e40d9873e83732a0c606816d01320cdc37c90f318363e1c41191710e2230620d9ca83066e0af404c81b317da303429f816d07d643cc3c7879b0a26193c23e82ff180e2bd4803801f13d906ce20e8c0716b643b43c08789093627b20d8c3eb0bc21b2440b900e835f166471681a9248506b619e805e834b275c5348b890c922d1a0cbc68d0eb9065629382a281a7149c425408fa0b2023c069418f9ff6142a0b1c98f068e0d640ce899302ee058c6f0418388fa14ec353417d909e00ca0bacc2713a501ee03d863d13f9058e0b5816d12b5057e11487b082b735dc731818d1bd1013661389d3009a2efa0acc9d3066626fa0aac0ef1fca3e420a8c8111459053e34e90e6811f023c05b4083810627020a6cb87028f2b4c5a2411d8c1204743ed414592d212f44af4143936627a440889c6827f298c1858a88827b3fdc14380f6827704c41b7413582d205ac5314007800e07da097c00702890476003811c800b001c0024033800e00ca096c007104d04ae003880c824b001c3f94123800e116208fc007052d045600388028227001c3134111800e09d2083c00703f90406003863e8127001c04940f7800e1102051c007014502f600380bc813b001c04e40f3800e4aba078c0070e6103be0038c3281db001c14240eb800e4962073c007088d0386003827681bf001c16640dd800e437206dc007022103660038744819f001c8b040cd800e3e8205dc007103502e600384da816f001c2ea40b5800e19d2059c1690a820d146fc40ad869626f2052d0250c5e1cb2045c9f1150102269ab904a810b179483a408396a626b203ec141027e006403280cc80e705a495b8bbc80d34a24034406d8a8205a483c406b8a821a5c33c87f10bfd01a607180b5016e03e400c80650279014652d8ad3148d013e19e836e809b05a42f1404582d6169201fc339135500f60ca87c8807700ec01e818f032e359a01ec03b1bd6062c6bc403b9c8e1d446f0403986621af201bc5350ec100d608782dc805f197c0d6402987be00ea00dc6790ec90036204837880131a740be4007805e001c2e185bb001a46f4004400d800e00bc5b58fd6800f001c017803d06fe003435f801b187e001c695803d06fe10bc35f83f91a4200bc2e585bb0aca159c6368493029a125c1db8d11183a18cc014804d01061fea00dc03d06fe001c00d400d800e00dc6958035000e34ac01e8d210cd213cc0178c6d0926003401f8c4b07fe346c0798038807f001c695802f01d600e678c8cf6806f001c33484f3005e2dac01b8c6d22da47fc09181a2806f001c01b8c4b007a00e41ff81ff1a3500e60038d21007a124c5b5866909e600bc331866f17b227540c88d030002480427340378cd200bc2e1876e806b001c33484f31a062ff467b402f800e32c2014c007007a075c319820319cd006e0ff86be801b158c2b291cc800f00344278006801b001c02a801500b600a40af800d22b23c6c0ba400d800e00bc006801a8053) (ReplayFast.packedGroup 6 0xc1c33f8599202215dc9198bd30af606d406390f7103a205c3bd8f610586194c0b040bb96362f540848be10d5602ec5ed816f17be214c04c40bb82122f8458d8b4506022f5405d830f013213ac0c88ea881771c445ef80bb013104862cc85e504024b6c0d492ac82132c6c5ea8a670a8a2e42080c10117be179c07f8be1020b1c448c64101970e299c3a48b4481ff1bbc0a640cf866e0d9c0cf8796818f27ac5d18b590606477454040c5860e0cdc8ae849a8187399c87f8dd881774c5c76e407f876a031a021c5c90b8203a405d4041818a005600a89730cf201044ac896125f6257a020c9610086058c061807f002a25cc4ae868506522584061804112be1c7418783330d3a12f498d90c924ee25a427787810e02120c273813121cd030e00a89730d5a051203fc6cd00ee01fc05a8477002a25cc10b895e80ff25ac30b801512e61b3441a883905560ae415b86c512be030c4b185df21ee19e425e8217103a3c1c81b847f09021e0c3de807f04461c5c1b780091285030e01480ce8087258400a89731082257a020c6cd008218540ce804307da030c7e681011c7d030e00a897312b21f7440b8f0512c23eac4af404380860104007801512e615244b4896b0922258a042c679073101064af801512e601044b484bd12c1010600a8973010a163c33c80410b0a257a020c04109de00544b986790e3a120c06188070e3e3a64807896f12b21a4423a8ef11dde02740849226808300544b98679008625ac2908041100e032e7a5871f0929030e4b2801512c6003c28e8ec90f763f9c733408592ca030c4b180cb12d200544b986790109032e00a89730186258c2ef89650086148438e800f0a3a25ac4a88edf1d9e19e4277881f103a1adc8d687af0ef6194c924837f0ab240bc258896f00ee04642b682c712b9030e02185210e3a00544b98ffd12de003c74c88210a0a140c30340858a6e25aa021d18912d2010c82889710e3a030c4b283a5010a3b147688ee70195030e00a89730d9a030c4b1918912d2010c7fc896a819715643d5408592d225c44b283bb1ec9010e021918912d1010e4b58523001d005638e80150d5625c42ae895f0d5a25a400787111fe6258c4b586c708fa402417587d112ba3e1c0e689611f56256200ac00f0e22182438587090662148438e8ff302ee258c4b5802312d240243e587d11ec21ef47c387d5002a13d44ac855308c612244b0858f043e0c643238546808342d44af4015839a1c4438e800f12ba3fcc0bb896312d6008c4b490090f6a3b72006c00d008643da006c00d010a1234512800f055a0c0487b881d0ef61ef425391771dba13bc2c78a690906010418082bd0d5e162c0ea8014810b1a741808a6721ee406c2634005800a07da03cc00502bd01c600281c880bf00142cf405b800a0e3a02cc0050335015e00283fc80ab00141f94047800a0f92014c005073500960028024802f0014038400d857a0c3c156869d060219fc76f881d102e208c3bd87bd0e46129c8bb84c709de163c00b8a2701520b0c0da80290a3e3aac74a8cfb0e261834356801503aa4aac5438a57064e1fb419985eb01de2a14982800d0af500a623b851719f1005e0078edf103a1ef425384f5002e28a40148047151d00a60078edf103a1ef48bb858f094e13d4156830106c61fb45098a910c1a17ac8ed82a10e2618e4366805f0662055200bcedf103a1ef48bb858f094e13bc3bd85df055a0c0433f8483008e1d341618119036a005c86d805506c61fb45158a1b0c3217ac8ed822505421c4c31c825f0d9a1524014812f02ad015676f881d0f7a45dc2c790db0bbe19fc55280550d5a3eec55340559dbe20743de91770b1e436c55284a709de0c0434e84c7102e3b543c182bd002a15fc8ca8aa70a921bcc27383310262053a00bc00f055a0c042ef8483008e1d3408c8edf103a1dec33f82c3020a1ef425384ef0d3a131c8bb881f0f5e1b0c15e80550b7a0f9c202924906fe348c7ec888f154a195c2ae90cd0bfa4b5c00b80ff06e208cc03c81a7037e1c6a02acedf103a1ef48bb858f06021a7426382bd0d5e005c0ea92aa808f1a4476f80851039010e41187230675010633f8a710fda0b0c4218a6e802f005427784a726aa201a00ac67f055a12ec34e86d5103a1dec3c182c505f210d4098801f09cd0016427805500ae01641018017002a015c02a80410086016402d800501f2032c44b401782fa015c02a81a312aa071c3be80470082010c7e780f9002e003c44884f5093a21f409081fd110d080e02d84c082fb05f400a40178082010c00b417b804615320b9c697183d04864768878802f03e4441401580ae01540d18017002a05cc021883b008203e4090820510d21c042bc4121802e0054427817b0082010c090883a83cb00c439c418f87d6191c3298525031d05862928f8082af457c84184b109c61a4413e40c7a1b60f8c7aa820d0d5e18442c681610c26055c03881e508c2031c15441e582c2184c0ab90db0d5e18442c683e31eaa0834237807082c3436c2419239091619ac7aa86af0c22163403281610406116c23085bf0772079405d42038906197486d91bb0c5a189480085171ccd08062cc92c083ff3e1c41187dc83fb13d429190090f963d843e087d5263244d206ad0db01aa163c277862a83f743dc27a85230f6d009e19982b1037a)))) (q (q (ReplayFast.packedGroup 6 0x1d6c07240718c520442032c6cd0239017e33f9136808701fc8cf40038d8e000a011c6090d9a1a3485285e701e6008a015c19d19650076039801c804b113407b804301cd007609a8a9c802f0fb434883951ffa009400b866b096a4c2423587a50ece00ac90f8f1b09a2007200bc395002e0194984905701d5005e2f78691072a46fc7fe8eef002e4cac02f81ab01d5017e1ca85ef1ffa1a448df805f002f0f84236801680bf3ff42ce83950bde4cac77781c5004a1a448df8017015601c4015c5ef26561d9c1f6829102961e92012c1070a2a17bc3488395237e3bbc1f684a1094a08d4984846b0c161e943b3811b08ba017c0158bef01563f2c0e290c705aa00941d98369016a1bec358411b80ca049c3e98f1a820f0e5424b4105833a3282072c105001e041c072819d0075039600780e50166046c2d9811fa1163d740a9920d20ed046e06c85ad1925041e0ce803c81cb429c01e8b0701ca1fd4083818d0312358a083cd69032636e2027c0b3001e013c0838177023600040d085ab1be9046e08381098d5a1c62083c267009f04140838617009e1ab4059870f0662003c35686cd014e43dc411872320b6208c39188171e0a2cf43c3907b160a0aac06e4107809e003c87b88230e46416c56e410583d602ca027c0b3020a02cc03480b3033a00cc00780b32646013c803410580d22bea059c9b7001e272c3a480b3141101d683787e080cf14bc19b819d1c62019c71d401593ee271c4d982b1066604144fd807513fa27d46128014820b01d44fe8711138e26cc0a18ff313ea06944fb83e9020a26040e6899d0cee0052082c33302460052040c5dd0cf60ce410f85fb0b223d5c0ed84510fd220a41b987df0f12408c2b9906d0632077c0db8081056a2fea057c5150c1611ac1f6842d015e0c5a03cc38d00f1040e2ad86d907160d8c35a872e82030d8411b409b86060c1c4ca400d9cc63d7c71d4009801a00240818b4102022ed4082809b09ea298c0ce85ed2122397a080c103001a026c004861714c61ab4080870e820b040c04d800d14c614a45de400980121c440828549001a026c1fc87a7173e298c5de83e7096e2742082c009001a026c3888bb514c62ef427a8bbb2011040e38880088177265c4e381f51389026e004800d009f1c445e2400d809e026c35686cf01761c64006810187f21b340ce851d02ee398c081873b0a52036485384a9139102ee04d85490a42003476f88171ec214245cc83e90a1e05a44e1400d81360fe476f881d10421e0c3de8505001a14842a48106801b19e435686cf0d9a1c6451e8331216a49b400684ef14ae28bc24180dd09ce0aac09d409b8202013c76f881d0f7a026c29781f11479026e0278b9d1dbd013e007809b16790026004804e817312ec27a8e612122372a004c00909761b341fc85e7023a067405c8a3d001e0c0c27a8e2f0122398205cc19d0c2e1b3405c8177006604144d580bb2209041625d8033139613d42bc90911cc102e630b86cd200a02ec0bb819d017203e205dc5e7025602ec31d40b9833a12ec8e290911d62272c27a852f1cbd026e33c85971ffd013e1fc851d266100261fc8009009e1074803809b177a2f1453187a70172274204dc19d01fe0fe4179404f9762013c5d084f709d60674730404f938e00245da868d0d9a0fe42f3809b023a00040bb8a59033a0792004c5df0c2e19e408086ad083a401c3858521066204144838903167a2edc992800f014e046c5cd8fff0d3a0fa48d68483103e207440b86530f661e0c3de8f6105ea00242c290b50b2a07e41e78467009d041676f88210a0a0414083ceff14a9041676f88230e462084282881d0f7a19e45d98b350aae0c0c2c2846325020daa080cb391dbe208c391905b14b1013e85a804f09de04c40c284e9074210fa037c6792342403a01bcae902c600dc5738aeb08fa13d49908a22806f00dc578806f15de03540b140ff82ee008a06ac6ad03d6429201bcaeb02c61bbc511835d033a00cc01b406f95d62ba40378e991042141406a8483020a2b9206acae900de3a6441187231042141440b8f61103a1ef407f8af10c1219e408087ed139e035457181610a4a192c2ab86bb08c611942c78ae10bd218e414a836c82030c0c56c406fa1ee2084282810100de2bb487b88210a0a041c40f87af0d222b8407f8af10d9e147408084830bbe1ab427784af21060dfc9248ae30a92429c273410781fe2bc487b88210a0a20743de86ad0d9a19e40828ae509061a4497a8eef1ffa02744e781b50b1e0aac34c86b909de11d408c811f05922b5a082c4f70203464c51140ff95d2058c0358a2281d327244e18fc51389030e05384f70fc902ee074810680bb053402e8af3168a02ec3888bdf10822e1a05dc0bb17ba2d1402e8af3029a030c5e980ff034a0d6492a40ff87522e1a061cb45029a10745338bd50266107428c80c280bb01745ea80c708fa1b1c07f8b1b01762f742ae8b4505d6026207fcb87028e03fc0678bde81ff01745ea84bd16890176080805c819f179c082405d970e03fc5f08a67163602ec02e81090e222f7c18380ce82130a842f5860d083a0a7a02ec05d158d02ee080814d163602ec563812117b62d1418380530ef61e649788a66817702ec3578b1b0212429400f89d482132f7c0848bdb1d3220745a281ad14cd04265ef85eb0132) (q (ReplayFast.packedGroup 6 0x15c0038003130101b6036805700061d02036c0570006262a02bc06d00f6271410f805713e6031c00389e9026a008c03b80d1013a13f423b89dd2652010203dc12b00f6015c604407b800e005406881b280af04ac00380150166020402b81070275015e4e480a50d9601ec0688081236a1bbc01f89cf01060c0c02b91111399029603d80b301020eac0b286ef02f605d40204081935602cc365807b136a149c06891b51376212442286ef007e001c10f8311135a015c4dc85dd0222020203dc0b300da031c29389c5027626c2036c007002a2ea4020807b175201b402087111dc602cc03d841d0ed2270a03dcee301663f8c0b989d280db2ea40598039a6223d843ea8ee32326010200cc699098d001e00c803f0e22006401f801906623c442f383310d9606740a4804102ee001c01c4019803212ec0cc80b300da281c27a86a120c900660368019016612ec388927909ea26d475d830301223a6a036c0b3003212ec27a806d1d764224724406d8e2202cc27a8523003212ec2a68eb92112391a025c0ad12f50096012813c80330064059852d0d421bd44178505233a02ca00cc0190006260c4e489b504f2010200cc01918121c44059819d008205b44d581330171006623e80b30a46000c28687d11f0e00644c5906d13a500660598523033a05dc6f5870121c1000e0368003039a04aa001c177028e000c034839f0a9a06742d68dea800706740018323028e00642a685711c7500660e68003828e06740258019073e000c3888e608007051c0258019073e13ac0bb819d000617d4388819700ca0124758401982ee067400f8003028e397c6f584eb0522171407180b1026a006475380fb0295012e0ce814702ee012c02cc07b1bbd000e0a3800300b202941918001033a05dc06280c300f6012e09a84f500950316052800302ee067400081470b5a01a41cf8dea8187030c0628b11164e28dc0b3852f1bd5030e06185290a4604d451a40c39cbe150c73140a5833a24a40538003028e04d40528271018613d477182211742065438887be8187051c49484eb1c6d01ee3448de880b301ec3458003028e04d40ce80a502ee030c28a8eef072a094c0e184a900b2057425740c3826a06740a380a709d60c5472e86e110b902960ce81471252029c27583151c6d01ee1408323014a09c2001c13500ce09840b1814704e21c4414085150166000c50389f5018e0d0c8334003828e04d403382710e2201ec1408515018602cc069813500ce09c438880b3028e0a0428a80c30646000c3b640d393d2034c4f9414b945e05ac51b414780da03540a3812a80db051c036812b826a019a036c147033a007c0958771021601b4584412b833a0c3c1ad812b1c41051e1388711064605160ce835b014638c20a1c3370ff20cf40048b3281470d5426e8337014504ae09a812b14760cdc58c410982121c4a09dc34b12463ba43924135857a0c3c0ce8307268103160628307026a2efc09d801f02ee067452d871101aa38bc8d18738827703144e44135976e296c29a8b90818b04d4062884d153d04d63888771061e061a097c151146504ae19c8345145d03160958307066e03144268367140e1e643de87ed140606b44da412b9772031450041279d2e1c047494123801200da090c16d0a76060c40b86d70b52169c25c411d8606291203fc51d00fe146a08dc4dd0c2e0cd2001c67d0d2e149c001847b03e60aac60882fd05c61ee497340ad815a25fa045c16702d6022a088c575105a3de207fc0ff1ecd041e293873c81ef26e407b8b8116ee2dbc0ca8b3e81ef26e40838b7f01ee03545b3410796de2cfc525816d03722dda07bc10701ee2dfc05e8b76820f2ddc2978a4a81ef2ddc525852f01ee2e0438889b9033a00cc73440f796ee13d434d8b6f01a711f406940e78c36188c05b403f82b20cfc01f40e58906027205ac1eb008102be72187571c8d02b603f87411316065c05a80ad140e260c072846b00fe0fb47b18a010bba40a429089c90cf62fc419c8a0503d224a43f180ae81cb260c4ef80ad140e18044e48be7136902b64c1807f032e02b203fc07f13061454056ca050cf2403c40b8f05136a3eac4e4407f81661454056807f002a0104291847d13a2262410f880b137901fe28a80ad13a201fc50680b301ca279c2a4804102ee06742948f3881cb145405680b313a226244de83eb00823dfc3c88348817b2e7487b40ad817a145405640bd81ca01fc4bc89d3138602cc29286cd0bc2123433c91ad075a403c23b8653002a207441086ad0ef6141405d804123260c1c05e84ef0476046423a89cc81cb145405a80e50cf2403c40e88230f821ef4391807f13a6010405989ab04d6005430a86f3066217a499a40e58a2a02d40598041043e14a40b68f130d260c7c3cd86471042403a05ac979015b01040bb816d065607ba03fc07f13561d0405685e1067e1bbc3a587cc815b01fc28a89d080ff02cc28a807f140a2624056848510521e2449189bc815b1454056807f893202cc4da83510081019e011828d1351008e020807f01661c44011899d132e0ca4033407f932a02cc0208023133a04cc0ce80b880471ab403f8999016a269c4cf80230166266c77187c6816b02cc03f89990082267c4cb8525031e438a03fc5490166267c03f8041033a02ae294907880ff01040b6899680e7) (ReplayFast.packedGroup 6 0x32c2ec40058082029c3778005010e019c73380c7230a3b2a002c6ef0a4e021c0a2806701a10006002805f007e0014000805f002e14a40658829000e262a00bc0011305001e1a28484800b017c0028007014e005c2949047006d0006017805f0002005c0028061033a026403382fa80c3005c0b490d3102e3d845e786a5009e2b3a000c001033a019c0418e388003017c03080010a6a0222000c061033a017c1828529028a021c0008e6880c3017c002803f95aa0d1493e905b000d0016002805f007e2b3c561801708fa0cdc090403f800a017c00b852903a6032c3eb848f232500de3e88823092900be01b805e800b013c3568017091a017c0e9802f06620d0438c812303d602b4002402f802e074c35686cd005e0374555803f26764282017c01703a614a424186ad0d9a197c03085d70bbe14440028eef072a46fc01782d101be04a40038303024d018636b88230e460d9c181800680bf001c99b8a10807f0c1c5554037867a001a00bc0071306285418191dd158100260208009002a005c0ce80150166002419b803f00d614a401b403f802a02c201bc16d02ee1ca200bc09d21c1005605980090082074c3a489b480173bb440f881d102e1dcc3bd8f0501aa472a004c0b30082002427a803f00d200dc4e44009802a005c4e9800b1e8e152437986cd0012001423580eb05063f4a01fc67900d1002e4e1801713a601a400589c1024610ec020400b80161a744d5400b80d2270c00589c90a4a17a401f89c501d220241c9847b0f96201c4e687ad088500fe03489c9002e274c03080150d5a1b34005848d01ca02ec04f8307033a008c42a401780d21a5c00b89c300ea0e744e0401780d2005c4e08edf102e3b540f186ef007e43ba00bc9c90a4e01a400b89cd0d023a648278817002a3b547bc89cf076a017c03f82e8802f01c497a805f002d01d603489c30c0214c437888290e3e27247a6900f00be25e2038c069138a04e40f0405f80d24d5c1c489c30dde11ac4e480c10c06058c043882480bb067c4148c211f063baa02dc691035d000e05a8002809302045228a5910820ccc33c8a2925f643245098797100e0554409400380b6012400786cd000601740408a45023a29644208333263619e45148e9d09de4bec2118a1302aa02ba02ec00f00ba01b40288303066613d475c80911d39017605e800e80b7012400785210006016c295807b148212f452a405b8102291408e8a590cf24cba023c2b9056e011c1bb805a80931c3406b870a800b2ccc02e8b8f106e00145ca8049067e4d1a02ec04900be2af42f0805d00ee00145ca86790d460cfc8078f59186e207c4e785af0ee6021c594405f80ba012433c8005172a1cb42c790430c8501765c68b0b060200145ca80490d4601c455e8eed103a1dec3de805f22ee131c0da858f24be0172038c5f1161600145ca80490cf201c402e869120ea207441586d30b464652038c005172a012435190551715015615c8116800b012400281a514a62e3429780bc806f464c3eb8f4b0e3e01d2002cb8b0d5a294c3668049171a14a401b841d0de6152419880cf236201dc02e80e509060ae402a839701f601c41d9800504560324073811324d100de5c58a53171a14a402486090d9a2e140428037068202fc10e8abd0bd6023c1ac88371ae6108c6c340cf809219e45858307237102160248a53010a2af43ee88230e462ccc41b92f0810b2e2c5c68a5301c62e1435686cd0bd6089407782a1166620dc0a180ed0e023da47c880cf1fc24454710406188fa05843e587c1010a44d4030884681f71ab45998837009219e401b8561157a03b45c2869d099a01742418043139e07743d48b8f0d2203941558f3d0f0a4a2c74040ed8d3a012433c8525099a157c02e40e394a62e2c00d903f1381035610f85e102020d5a069c1bb043e472c34a835681a3000476640cf81da1fea006c48d0019031603391b30035030e33083cb02fd02e63ec8e3a812b08ac04a40038006042203fc00300fd0076001801c8163000c3c940ab800604fa052c0030bf1028600185b0813b000c95b408780061c4a041c003065502060018a9280f7000c53d406d8006293a035c003140901a600189d080cf000c28d406580062a7202cc0031511015e0018aa880a3000c531404980062e4a01cc0031439008e00183288037000c28e400d814e003442890d2801b000c006801b1dc6008c58b8aff216a406c86940238fde029c006812f1dc611ec9908066801b2c34097800316022c343a48b24800f2ad40018ab921ee205c7b08ab3000e2abc4bb8ef71559001e0018ab912ee00340038549141e1e940ce90f710421d645598529030204640e8400d95662aec5078003157201ac4bb400795662ac40018a0f157213d42b58aac80070674003800d00d2182438885e7006642940ec86570eba000c03280870249000e0038003001a00cc0ec83250e22008c7db90e08047001c00680690066429432b875d03b20354388800305b20b7c0248e2f1cd61fac73083030c6213d457b8ab0801b015c0ce80390046029c007800d073e15040bb80a08047067401180570a6a149c0284057833a05dc0268058809705a4055403983d6001a011c00700660032003c00300ae01b4003802307f202cc4c1804b09fa00e44be4023800e01b409a80230e22182407f80ce800f))) (q (q (ReplayFast.packedGroup 5 0x102006c00100160014528400b803a00440008333056240d40458040800300440058001002617c460a81cb1de201041bf801505620ccc00e86d5206a00340b58a6a802b002c000801300823bc400e8a3f1dbe205c7b08f05148e011400a8a508027004c00bd3370039004e009801d01ee3a6440b8f611e0a005652386cd0016000400e804102d603d4972831b0a4228841988777005e03c409640138022004c00e8e99102e3c1400a8a51009a4b7200ac01d03ce005c5234013803a03dc2cd8aa6802319e400e400d902e3c147be85a910461c8c40b8f05103e1ebc1998f7d043616d420380971eea097a005c01d043e002c006804b14a1003600e800f067200343208647163a205c3ee400d803a004c97d8a4680170074005800d0cf24bec521400d845a020c00e810521a620743de87ad0d06003400586c31dc618240088b31066200643ff84790029006600e800d0d06434c40e87ad0f7a3b8c0088b3106621824005869b002b000c07e40118ca60aac326845680071bcc001400d801600740068a330d064bec516400d803a002c3428eed25f6205c78291cb06621b3400e811b1486000c379800d0091002e00e822d002219e43ee92fb103e207440b87730ef63c14516800b01a61aac02d80f6802300743ee88171e0a3d8499b8077007204a4304822d002a1ab437d86ab0dfa000c2348010802b007499b80770072182436680190bd2291c0798015033a091200cc01d0fba205c7828f61266e01dc008c00f043e0064016833100220392025c1ff1ef900e61168082805b007400787dd102e3c147d58a47148a124451f40198c121b340018a47147e1bcc80480488017002c183801d00023bb440e87bd0ef61eb434286c3001e006454384c71dc60afc325864d0c560dfc08182c30b1e2a940da9152803300740008eed103a1dec00c8aa500a6293200cc5e50d2241d4526400b80020af4016801d1dda20743de869926ba163c183806f1706205c782877b0d0a003c00c808709ea002c025803914ae472c19886f3004e06c4063404b803a1a1452f91cb06621bcc01381b1153100e692f8691036a039415582c28017007452c80a9151e210c005401f8216026c0ce801f23fa012c3b840078a4e001a017c02f14410076052801c806f121c02a401d803a015a000c0010071007605a806d001e007427a80810d5a1c6419884ef006e016424184e70262014403282b106de1e043c481bd00810076036805100ca003c0208177003a017c04086ad0e320cc495e405f8976148c6fd90891bd500fe0eb8040806f1234055402f8c2e000a013ca5514e601ec52080270081005e0228040800f) (ReplayFast.packedGroup 4 0x429c06280310dfa0d6a002c007001e00340ce800b214e03640048005095213e400d840f083e024a007c00900160674000803b01b21994333800d000601dc00390a7000a12a427c801b082a030c039804f1e3e07b403e400d800601dc00381cf00170674366800b00c632da005c00d08d6002a006c6cd000e04342d68c9700c6117c08f8c8c8017006c01540078016000c01b8001033a001c07c800d001e1b3406c86090bd203340128011010602e2008c011005207041be4011885601e405b400f86b6001a006c01b0e75002e000819d00ce1cea003c03d0001000e0bb8023033a32940ce8003025206740048001000e008463781791c62377c652818b01b235c2003c19d1e4238ea002c0d900ce12a2001c00900021f644078c6f01b205e2000c003003a0004532800f0146001c52d4003800600043568a3d003a43dc1818609016a208c387872302e1000e0078001003a29640fd8a5a8003005c0008011003a28b41578003014629441ba813700ba195452285210d3e001452684830086009c29e8a4680070004516801d0016291430480030662067c3cb801f06cd002e0008a2d003a214c00740018022007400586d5102e3d845238001148a00fc00740018002002c5218a4708f60074008800d0daa205c7b0800f02c2009c379833125ee)) (q (ReplayFast.packedGroup 3 0x1c00590a7033a000c03b800d000a0024007801b00ce004400080d90282013c7ec841501850006007806700360014006800300ee0674003800b214e000401d801309063f6406e80c506b21b040234013822a000a008c00f0012000c03b800b000e001406d800d033a429c000801100764064009810f006a0e7c050817e8027019c00d800300ee120c7ec80dd018a12cc023809506bd0046007806700360024002800d000601dc0ce80070016429c06c817f073e018c2418fd901ba138c20f8047011a0382007c0090016001c0ce90a7000212a406c815a800b0674000800502b600240078665001a000c03b819d000e) (ReplayFast.packedGroup 0 0x240bb819d0066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24510 : (runProg 6 (evenMask 217) (s24510,get4 s24510 0) p24510).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h46 h60 h64 h78 h79 h91 h93 h96 h109 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24510 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3841,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z987 4),(R (R Z4877 u78 78) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1940,Z5746,Z1940,Z1940⟩,⟨(R u53 Z2820 53),(R Z7399 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4086 u79 79),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1165,(R (R Z5013 u79 79) u109 109),Z1165,Z1165⟩,⟨(R u57 Z2102 57),Z6212,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2951 57),Z7585,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4390 u93 93) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u60 Z1398 60),(R Z5317 u91 91),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2272,(R Z6550 u30 30),Z2272,Z2272⟩,Z3247⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4759 u78 78),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1720,(R Z5498 u91 91),Z1720,Z1720⟩,⟨Z2623,(R Z6972 u30 30),Z2623,Z2623⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),(R (R Z4922 u79 79) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1968,Z5778,Z1968,Z1968⟩,⟨(R u120 Z2895 120),(R Z7435 u16 16),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z248,(R Z4134 u93 93),Z248,Z248⟩,⟨(R u120 Z1212 120),(R (R Z5040 u79 79) u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2169,(R (R Z6309 u16 16) u30 30),Z2169,Z2169⟩,⟨(R u57 Z3011 57),Z7707,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z464,(R Z4558 u109 109),Z464,Z464⟩,⟨Z1473,(R Z5374 u109 109),Z1473,Z1473⟩,⟨Z2401,(R Z6674 u46 46),Z2401,Z2401⟩,Z3337⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R (R Z4792 u78 78) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1765,(R Z5542 u93 93),Z1765,Z1765⟩,⟨(R Z2716 u124 124),(R Z7079 u16 16),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3986 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1105,(R (R Z4955 u79 79) u91 91),Z1105,Z1105⟩,⟨Z2001,Z5868,Z2001,Z2001⟩,⟨(R u57 Z2914 57),(R Z7455 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z302,Z4234,Z302,Z302⟩,⟨Z1302,(R (R Z5107 u93 93) u109 109),Z1302,Z1302⟩,⟨Z2196,Z6358,Z2196,Z2196⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7823 u46 46),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4650 u112 112),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u32 Z1561 32),(R (R Z5429 u91 91) u93 93),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2417,(R Z6781 u16 16),Z2417,Z2417⟩,Z3385⟩,⟨⟨Z895,(R (R Z4814 u78 78) u93 93),Z895,Z895⟩,⟨(R u4 Z1827 4),(R (R Z5566 u93 93) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2741 117),(R (R Z7192 u16 16) u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4028 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1126,(R (R Z4974 u79 79) u93 93),Z1126,Z1126⟩,⟨Z2028,Z6122,Z2028,Z2028⟩,⟨(R u121 Z2935 121),(R (R Z7482 u16 16) u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4314 u91 91) u93 93),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1335,(R Z5223 u93 93),Z1335,Z1335⟩,⟨Z2234,Z6466,Z2234,Z2234⟩,Z3200⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4737 u78 78) u79 79) u93 93),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1611 32),(R Z5472 u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6902 u16 16),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3491⟩,⟨⟨Z940,(R (R Z4852 u78 78) u112 112),Z940,Z940⟩,⟨(R u68 Z1863 68),Z5671,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2762 53),(R Z7298 u16 16),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1002 68),(R (R Z4887 u78 78) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1951,Z5759,Z1951,Z1951⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R Z7410 u16 16) u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4094 u79 79) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1176,(R Z5019 u79 79),Z1176,Z1176⟩,⟨(R u121 Z2123 121),Z6226,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2955 57),(R Z7604 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4398 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R Z5326 u91 91),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6610,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3258⟩,⟨⟨Z718,(R Z4766 u78 78),Z718,Z718⟩,⟨Z1735,(R Z5523 u93 93),Z1735,Z1735⟩,⟨Z2660,(R Z6992 u30 30),Z2660,Z2660⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3882,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4928 u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1972,(R (R Z5789 u109 109) u112 112),Z1972,Z1972⟩,⟨(R u120 Z2900 120),(R (R Z7440 u16 16) u46 46),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z253,Z4166,Z253,Z253⟩,⟨(R Z1229 u96 96),(R Z5056 u79 79),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2178,(R Z6318 u16 16),Z2178,Z2178⟩,⟨(R u57 Z3015 57),(R Z7726 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4564 u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R (R Z1549 u78 78) u93 93) u96 96),(R Z5383 u112 112),(R (R (R Z1549 u78 78) u93 93) u96 96),(R (R (R Z1549 u78 78) u93 93) u96 96)⟩,⟨Z2405,(R Z6688 u64 64),Z2405,Z2405⟩,Z3352⟩,⟨⟨(R u65 Z840 65),(R Z4798 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,(R Z5546 u93 93),Z1788,Z1788⟩,⟨(R u53 Z2725 53),Z7119,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z3991 u78 78) u91 91),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1113,(R (R (R Z4959 u79 79) u91 91) u112 112),Z1113,Z1113⟩,⟨Z2008,Z6006,Z2008,Z2008⟩,⟨(R u57 Z2920 57),(R (R Z7460 u16 16) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z323,(R Z4258 u93 93),Z323,Z323⟩,⟨(R Z1313 u30 30),(R Z5131 u112 112),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2212,Z6382,Z2212,Z2212⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7839 u46 46) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4686,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1565,(R (R Z5446 u91 91) u109 109),Z1565,Z1565⟩,⟨Z2444,(R Z6787 u16 16),Z2444,Z2444⟩,Z3415⟩,⟨⟨Z905,(R (R (R Z4818 u78 78) u93 93) u109 109),Z905,Z905⟩,⟨(R u4 Z1834 4),(R Z5572 u93 93),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2745 117),(R Z7199 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4048 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1134,(R Z4993 u79 79),Z1134,Z1134⟩,⟨(R Z2053 u56 56),Z6142,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2939 121),(R (R Z7487 u16 16) u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4334 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1340,(R (R Z5227 u93 93) u109 109),Z1340,Z1340⟩,⟨Z2239,Z6486,Z2239,Z2239⟩,Z3206⟩,⟨⟨Z603,(R (R Z4742 u78 78) u79 79),Z603,Z603⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z5476 u91 91),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6923,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3500⟩,⟨⟨Z966,(R Z4859 u78 78),Z966,Z966⟩,⟨(R u53 Z1879 53),Z5701,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R (R Z7303 u16 16) u46 46),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),(R (R Z4907 u79 79) u93 93),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1957,(R Z5766 u109 109),Z1957,Z1957⟩,⟨(R u117 Z2844 117),(R (R Z7422 u16 16) u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4104 u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1180,(R Z5024 u79 79),Z1180,Z1180⟩,⟨Z2140,Z6249,Z2140,Z2140⟩,⟨(R u121 Z2980 121),(R Z7659 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4474,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5332 u93 93) u109 109),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R Z2320 u46 46),(R Z6638 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u120 Z3292 120)⟩,⟨⟨Z722,(R Z4773 u78 78),Z722,Z722⟩,⟨Z1749,(R Z5527 u93 93),Z1749,Z1749⟩,⟨(R u60 Z2668 60),(R Z7036 u64 64),(R u60 Z2668 60),(R u60 Z2668 60)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3886,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,(R Z4941 u79 79),Z1088,Z1088⟩,⟨Z1976,Z5816,Z1976,Z1976⟩,⟨(R u120 Z2904 120),(R (R Z7444 u16 16) u30 30),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4194 u91 91),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1248 57),(R Z5093 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2184,(R (R Z6334 u16 16) u46 46),Z2184,Z2184⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7739 u30 30),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z493,Z4586,Z493,Z493⟩,⟨Z1553,(R Z5402 u112 112),Z1553,Z1553⟩,⟨Z2409,(R Z6706 u64 64),Z2409,Z2409⟩,Z3359⟩,⟨⟨(R u65 Z851 65),(R (R Z4803 u78 78) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1799,(R (R Z5552 u93 93) u112 112),Z1799,Z1799⟩,⟨(R u53 Z2731 53),(R (R Z7136 u30 30) u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3680⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z3995 u78 78) u93 93),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1118,(R (R Z4965 u79 79) u91 91),Z1118,Z1118⟩,⟨Z2016,(R Z6042 u16 16),Z2016,Z2016⟩,⟨(R u57 Z2927 57),(R (R Z7467 u16 16) u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z332 u79 79),Z4278,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1319,(R (R Z5165 u109 109) u112 112),Z1319,Z1319⟩,⟨Z2220,Z6406,Z2220,Z2220⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7852 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4705,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1569,(R (R Z5456 u91 91) u109 109),Z1569,Z1569⟩,⟨Z2459,(R (R Z6792 u16 16) u64 64),Z2459,Z2459⟩,Z3424⟩,⟨⟨Z914,(R (R Z4824 u78 78) u93 93),Z914,Z914⟩,⟨(R u68 Z1848 68),(R Z5586 u93 93),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2750 117),(R Z7248 u30 30),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4064 u79 79) u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1153,(R Z4997 u79 79),Z1153,Z1153⟩,⟨(R u120 Z2068 120),(R Z6166 u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2943 121),Z7513,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4346 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1349,(R Z5234 u93 93),Z1349,Z1349⟩,⟨Z2243,Z6506,Z2243,Z2243⟩,(R Z3232 u64 64)⟩,⟨⟨Z619,(R (R Z4746 u78 78) u79 79),Z619,Z619⟩,⟨(R u1 Z1668 1),(R (R Z5483 u91 91) u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2581,(R (R Z6936 u16 16) u30 30),Z2581,Z2581⟩,Z3527⟩,⟨⟨Z970,(R Z4866 u78 78),Z970,Z970⟩,⟨(R u117 Z1907 117),Z5715,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2786 117),Z7344,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),(R Z4915 u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1964,(R Z5772 u112 112),Z1964,Z1964⟩,⟨(R u117 Z2848 117),(R (R Z7430 u16 16) u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z236,(R Z4120 u79 79),Z236,Z236⟩,⟨(R u32 Z1193 32),(R (R Z5030 u79 79) u109 109),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2161 u46 46),(R Z6294 u16 16),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u60 (R u57 Z3001 57) 60),(R (R Z7696 u30 30) u64 64),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨Z440,(R Z4526 u112 112),Z440,Z440⟩,⟨(R Z1469 u30 30),(R Z5339 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),Z6654,(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,Z3323⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4788 u78 78),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1761,(R (R Z5534 u93 93) u109 109),Z1761,Z1761⟩,⟨(R u120 Z2693 120),(R Z7073 u16 16),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3616⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z3975 u78 78) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1100 u30 30),(R (R Z4945 u79 79) u112 112),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1985,(R (R Z5822 u109 109) u112 112),Z1985,Z1985⟩,⟨(R u120 Z2908 120),(R (R (R Z7449 u16 16) u30 30) u46 46),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z281,Z4214,Z281,Z281⟩,⟨(R u121 Z1271 121),(R Z5100 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2188,(R Z6342 u16 16),Z2188,Z2188⟩,⟨(R (R u60 Z3073 60) u64 64),Z7788,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z517,Z4619,Z517,Z517⟩,⟨(R u32 Z1557 32),(R (R Z5422 u91 91) u93 93),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2413,Z6734,Z2413,Z2413⟩,Z3376⟩,⟨⟨Z879,(R (R Z4807 u78 78) u91 91),Z879,Z879⟩,⟨Z1815,(R (R Z5560 u93 93) u109 109),Z1815,Z1815⟩,⟨(R u117 Z2737 117),Z7179,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4014 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1122,(R (R Z4970 u79 79) u93 93),Z1122,Z1122⟩,⟨Z2023,Z6080,Z2023,Z2023⟩,⟨(R u121 Z2931 121),(R (R Z7475 u16 16) u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4290,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1326,(R (R Z5208 u91 91) u93 93),Z1326,Z1326⟩,⟨Z2225,Z6442,Z2225,Z2225⟩,(R (R Z3183 u30 30) u46 46)⟩,⟨⟨(R u68 Z583 68),(R (R Z4733 u78 78) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R (R (R Z1600 u79 79) u91 91) u93 93) u96 96),(R (R Z5465 u91 91) u109 109),(R (R (R (R Z1600 u79 79) u91 91) u93 93) u96 96),(R (R (R (R Z1600 u79 79) u91 91) u93 93) u96 96)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6838 u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3456⟩,⟨⟨Z926,(R (R Z4841 u78 78) u109 109),Z926,Z926⟩,⟨(R u68 Z1857 68),(R Z5665 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2758 53),(R (R Z7289 u46 46) u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4076 u79 79),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1160,(R Z5007 u79 79),Z1160,Z1160⟩,⟨(R u57 Z2086 57),Z6186,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R (R Z7530 u30 30) u64 64),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4374 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1365,(R Z5291 u109 109),Z1365,Z1365⟩,⟨(R u60 Z2258 60),(R Z6519 u46 46),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3237⟩,⟨⟨(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R (R Z4754 u78 78) u93 93),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109)⟩,⟨(R u65 Z1692 65),(R (R Z5489 u91 91) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2608,(R Z6943 u16 16),Z2608,Z2608⟩,Z3563⟩,⟨⟨(R u4 Z980 4),(R Z4871 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1924,Z5724,Z1924,Z1924⟩,⟨Z2806,Z7367,Z2806,Z2806⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z989 4),(R (R Z4878 u78 78) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1945 u46 46),Z5752,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2821 53),(R Z7400 u16 16),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4088 u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1169,(R (R Z5014 u79 79) u112 112),Z1169,Z1169⟩,⟨(R u121 Z2112 121),Z6214,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2952 57),(R Z7587 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4393 u93 93) u112 112),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R (R Z5319 u91 91) u109 109),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨(R (R Z2289 u112 112) u124 124),(R (R Z6554 u30 30) u46 46),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3254⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z4760 u78 78) u109 109),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1726,(R Z5508 u91 91),Z1726,Z1726⟩,⟨Z2634,Z6976,Z2634,Z2634⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1041 53),(R (R Z4923 u79 79) u93 93),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1969,Z5781,Z1969,Z1969⟩,⟨(R u120 Z2896 120),(R Z7436 u16 16),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z249,Z4142,Z249,Z249⟩,⟨(R u120 Z1218 120),(R (R Z5041 u79 79) u112 112),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2173,(R (R Z6310 u16 16) u30 30),Z2173,Z2173⟩,⟨(R u57 Z3012 57),(R Z7708 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z469,(R Z4561 u112 112),Z469,Z469⟩,⟨Z1544,(R Z5375 u112 112),Z1544,Z1544⟩,⟨Z2402,Z6678,Z2402,Z2402⟩,Z3339⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4793 u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1771,(R (R Z5543 u93 93) u109 109),Z1771,Z1771⟩,⟨(R u53 Z2721 53),(R (R Z7081 u16 16) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3988 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1107,(R (R Z4956 u79 79) u91 91),Z1107,Z1107⟩,⟨Z2003,(R Z5970 u16 16),Z2003,Z2003⟩,⟨(R u57 Z2916 57),(R Z7456 u16 16),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z303,Z4246,Z303,Z303⟩,⟨(R Z1310 u30 30),(R (R Z5108 u93 93) u112 112),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2198,(R Z6362 u30 30),Z2198,Z2198⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7824,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z546,(R Z4652 u112 112),Z546,Z546⟩,⟨(R u32 Z1562 32),(R (R Z5430 u91 91) u93 93),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2418,(R Z6782 u16 16),Z2418,Z2418⟩,Z3386⟩,⟨⟨Z897,(R (R Z4815 u78 78) u93 93),Z897,Z897⟩,⟨(R u4 Z1828 4),(R (R Z5567 u93 93) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2742 117),(R Z7193 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4032 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1127,(R (R Z4977 u79 79) u93 93),Z1127,Z1127⟩,⟨Z2030,(R Z6130 u30 30),Z2030,Z2030⟩,⟨(R u121 Z2936 121),(R (R Z7483 u16 16) u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4322 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1337,(R Z5224 u93 93),Z1337,Z1337⟩,⟨Z2236,Z6470,Z2236,Z2236⟩,Z3203⟩,⟨⟨(R u68 Z592 68),(R (R Z4739 u78 78) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 (R (R Z1627 u16 16) u30 30) 32),(R (R Z5473 u91 91) u109 109),(R u32 (R (R Z1627 u16 16) u30 30) 32),(R u32 (R (R Z1627 u16 16) u30 30) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6908,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3495⟩,⟨⟨Z941,(R Z4853 u78 78),Z941,Z941⟩,⟨(R u68 Z1864 68),(R Z5673 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2763 53),(R Z7299 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),(R (R Z4888 u78 78) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1952,Z5760,Z1952,Z1952⟩,⟨(R u120 (R u117 Z2835 117) 120),(R (R Z7413 u16 16) u30 30),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4097 u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1177,(R (R Z5021 u79 79) u109 109),Z1177,Z1177⟩,⟨(R u121 Z2125 121),(R Z6234 u16 16),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2977 121),(R Z7632 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4414 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R Z5328 u93 93),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R Z2316 u46 46),(R Z6626 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3259⟩,⟨⟨Z719,(R Z4767 u78 78),Z719,Z719⟩,⟨Z1738,(R (R Z5524 u93 93) u109 109),Z1738,Z1738⟩,⟨Z2661,(R Z7005 u46 46),Z2661,Z2661⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3883,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4932 u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1973,(R Z5795 u109 109),Z1973,Z1973⟩,⟨(R u120 Z2901 120),(R Z7441 u16 16),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z258,Z4182,Z258,Z258⟩,⟨Z1235,(R Z5074 u93 93),Z1235,Z1235⟩,⟨Z2180,(R Z6322 u16 16),Z2180,Z2180⟩,⟨(R u121 Z3036 121),(R (R Z7729 u46 46) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4566,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R Z1550 u78 78) u93 93) u96 96),(R (R Z5390 u109 109) u112 112),(R (R (R Z1550 u78 78) u93 93) u96 96),(R (R (R Z1550 u78 78) u93 93) u96 96)⟩,⟨Z2406,(R Z6694 u46 46),Z2406,Z2406⟩,Z3353⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4799 u78 78) u91 91) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,(R Z5549 u93 93),Z1789,Z1789⟩,⟨(R u53 Z2726 53),Z7120,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z3992 u78 78) u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1114,(R (R Z4960 u79 79) u91 91),Z1114,Z1114⟩,⟨Z2012,(R Z6014 u46 46),Z2012,Z2012⟩,⟨(R u57 Z2921 57),(R Z7462 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z328 u79 79),Z4266,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1315,(R Z5150 u112 112),Z1315,Z1315⟩,⟨Z2213,Z6394,Z2213,Z2213⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7845 u46 46) u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4690,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1566,(R Z5448 u91 91),Z1566,Z1566⟩,⟨(R (R (R Z2449 u79 79) u109 109) u112 112),(R Z6788 u16 16),(R (R (R Z2449 u79 79) u109 109) u112 112),(R (R (R Z2449 u79 79) u109 109) u112 112)⟩,Z3417⟩,⟨⟨Z908,(R (R (R Z4819 u78 78) u93 93) u112 112),Z908,Z908⟩,⟨(R u4 Z1836 4),(R Z5575 u93 93),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2747 117),(R (R Z7201 u16 16) u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4050 u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1135,(R (R Z4994 u79 79) u109 109),Z1135,Z1135⟩,⟨(R u120 Z2059 120),Z6146,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2940 121),(R (R Z7488 u16 16) u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4338 u91 91) u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1344,(R (R Z5228 u93 93) u112 112),Z1344,Z1344⟩,⟨Z2240,(R Z6490 u64 64),Z2240,Z2240⟩,Z3208⟩,⟨⟨Z609,(R (R (R Z4743 u78 78) u79 79) u109 109),Z609,Z609⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5479 u91 91),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2560,(R Z6928 u46 46),Z2560,Z2560⟩,Z3501⟩,⟨⟨(R Z967 u91 91),(R (R Z4860 u78 78) u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1885 53),Z5707,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7304 u16 16),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),(R Z4912 u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1959,(R Z5767 u109 109),Z1959,Z1959⟩,⟨(R u117 Z2845 117),(R (R Z7424 u16 16) u30 30),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4113 u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1181,(R Z5027 u79 79),Z1181,Z1181⟩,⟨Z2151,Z6260,Z2151,Z2151⟩,⟨(R u121 Z2981 121),(R Z7688 u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4490,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5333 u93 93) u112 112),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2321,Z6642,Z2321,Z2321⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨Z723,(R (R Z4776 u78 78) u109 109),Z723,Z723⟩,⟨Z1750,(R Z5530 u93 93),Z1750,Z1750⟩,⟨(R u60 Z2675 60),(R Z7038 u16 16),(R u60 Z2675 60),(R u60 Z2675 60)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3967,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1095,(R Z4942 u79 79),Z1095,Z1095⟩,⟨Z1977,(R (R Z5817 u109 109) u112 112),Z1977,Z1977⟩,⟨(R u120 Z2905 120),(R (R Z7445 u16 16) u30 30),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z277,(R Z4198 u93 93),Z277,Z277⟩,⟨(R u57 Z1253 57),(R (R Z5094 u91 91) u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2185,(R (R Z6336 u16 16) u46 46),Z2185,Z2185⟩,⟨(R u60 Z3060 60),(R (R Z7740 u30 30) u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z512,(R Z4590 u109 109),Z512,Z512⟩,⟨(R u32 Z1554 32),(R (R Z5419 u91 91) u93 93),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2410,(R Z6708 u64 64),Z2410,Z2410⟩,Z3372⟩,⟨⟨(R u65 Z854 65),(R (R Z4804 u78 78) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1802,(R Z5554 u93 93),Z1802,Z1802⟩,⟨(R u53 Z2732 53),(R (R Z7169 u46 46) u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z3996 u78 78) u93 93),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1119,(R (R Z4967 u79 79) u93 93),Z1119,Z1119⟩,⟨Z2018,Z6054,Z2018,Z2018⟩,⟨(R u57 Z2928 57),(R (R Z7470 u16 16) u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4282 u109 109),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1320,(R Z5171 u109 109),Z1320,Z1320⟩,⟨Z2221,Z6414,Z2221,Z2221⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u68 Z577 68),Z4706,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1570,(R (R Z5457 u91 91) u112 112),Z1570,Z1570⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6796 u30 30),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3425⟩,⟨⟨Z915,(R (R Z4825 u78 78) u93 93),Z915,Z915⟩,⟨(R u68 Z1851 68),Z5653,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2751 117),(R Z7261 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3756⟩⟩,⟨⟨⟨Z175,(R (R Z4066 u79 79) u93 93),Z175,Z175⟩,⟨Z1156,(R (R Z5004 u79 79) u109 109),Z1156,Z1156⟩,⟨(R u120 Z2072 120),(R Z6174 u16 16),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2944 121),(R Z7518 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4350 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1358,Z5248,Z1358,Z1358⟩,⟨(R u60 Z2245 60),Z6510,(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R (R Z4749 u78 78) u79 79),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨(R u1 Z1672 1),(R (R Z5486 u91 91) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2582,(R Z6937 u16 16),Z2582,Z2582⟩,Z3531⟩,⟨⟨(R u4 Z973 4),(R Z4867 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1909 117),Z5716,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2787 117),(R Z7352 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z4916 u79 79),Z1023,Z1023⟩,⟨Z1965,(R Z5773 u112 112),Z1965,Z1965⟩,⟨(R u120 Z2890 120),(R Z7432 u16 16),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z242,Z4122,Z242,Z242⟩,⟨(R u32 Z1196 32),(R (R Z5031 u79 79) u109 109),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2162 u46 46),(R Z6298 u16 16),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z7701 u46 46),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨Z459,Z4530,Z459,Z459⟩,⟨(R Z1470 u30 30),Z5353,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),(R Z6658 u46 46),(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,Z3325⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z4789 u78 78),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1762,(R (R Z5535 u93 93) u112 112),Z1762,Z1762⟩,⟨(R u120 Z2698 120),(R Z7076 u16 16),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3619⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z3976 u78 78) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1101 u30 30),(R Z4951 u79 79),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1990,(R Z5830 u109 109),Z1990,Z1990⟩,⟨(R u120 Z2909 120),(R (R Z7450 u16 16) u30 30),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z291,(R Z4222 u109 109),Z291,Z291⟩,⟨(R (R Z1282 u91 91) u93 93),(R Z5101 u91 91),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2189,(R (R Z6346 u16 16) u64 64),Z2189,Z2189⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7790 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4622 u109 109) u112 112),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u32 Z1558 32),(R (R (R Z5423 u91 91) u93 93) u109 109),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2414,(R Z6764 u16 16),Z2414,Z2414⟩,Z3378⟩,⟨⟨Z882,(R (R Z4808 u78 78) u91 91),Z882,Z882⟩,⟨Z1816,(R (R Z5561 u93 93) u109 109),Z1816,Z1816⟩,⟨(R u117 Z2738 117),(R Z7184 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3708⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4016 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1123,(R (R (R Z4971 u79 79) u93 93) u109 109),Z1123,Z1123⟩,⟨Z2024,(R Z6086 u46 46),Z2024,Z2024⟩,⟨(R u121 Z2932 121),(R (R Z7478 u16 16) u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4294,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1328,(R (R Z5214 u91 91) u109 109),Z1328,Z1328⟩,⟨Z2226,Z6450,Z2226,Z2226⟩,Z3196⟩,⟨⟨(R u68 Z586 68),(R (R Z4734 u78 78) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R (R Z1602 u79 79) u91 91) u93 93) u96 96),(R (R Z5466 u91 91) u112 112),(R (R (R (R Z1602 u79 79) u91 91) u93 93) u96 96),(R (R (R (R Z1602 u79 79) u91 91) u93 93) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6839 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3458⟩,⟨⟨Z932,(R (R Z4842 u78 78) u112 112),Z932,Z932⟩,⟨(R u68 Z1859 68),Z5666,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2759 53),(R Z7293 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4078 u79 79),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1161,(R Z5010 u79 79),Z1161,Z1161⟩,⟨(R u57 Z2089 57),Z6198,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z7566 u64 64),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4378 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1366,(R Z5296 u112 112),Z1366,Z1366⟩,⟨(R u60 Z2259 60),(R Z6520 u46 46),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3243⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R Z4756 u78 78),(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨(R u65 Z1703 65),(R (R Z5492 u91 91) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2609,(R Z6944 u16 16),Z2609,Z2609⟩,Z3566⟩,⟨⟨(R u4 Z982 4),(R Z4874 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1928,(R (R Z5725 u109 109) u112 112),Z1928,Z1928⟩,⟨(R u53 Z2817 53),Z7389,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3858,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z990 4),(R (R Z4881 u78 78) u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1948 u46 46),(R Z5753 u109 109),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2822 53),(R (R Z7401 u16 16) u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4090 u79 79) u109 109),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1174,(R Z5015 u79 79),Z1174,Z1174⟩,⟨(R u121 Z2117 121),(R Z6218 u46 46),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2953 57),(R Z7588 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4394 u93 93) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u60 Z1404 60),(R (R Z5320 u91 91) u112 112),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z6562 u30 30),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3256⟩,⟨⟨Z716,(R (R Z4761 u78 78) u112 112),Z716,Z716⟩,⟨Z1729,(R Z5521 u93 93),Z1729,Z1729⟩,⟨Z2635,(R Z6981 u64 64),Z2635,Z2635⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1053 117),(R Z4925 u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1970,Z5782,Z1970,Z1970⟩,⟨(R u120 Z2897 120),(R Z7438 u16 16),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z250,Z4146,Z250,Z250⟩,⟨(R u120 Z1221 120),(R Z5042 u79 79),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2175,(R (R Z6312 u16 16) u30 30),Z2175,Z2175⟩,⟨(R u57 Z3013 57),(R Z7711 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z476,(R Z4562 u112 112),Z476,Z476⟩,⟨(R (R (R Z1547 u78 78) u93 93) u96 96),Z5380,(R (R (R Z1547 u78 78) u93 93) u96 96),(R (R (R Z1547 u78 78) u93 93) u96 96)⟩,⟨Z2403,Z6682,Z2403,Z2403⟩,Z3341⟩,⟨⟨(R u1 Z814 1),(R Z4794 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,(R (R Z5544 u93 93) u112 112),Z1782,Z1782⟩,⟨(R u53 Z2722 53),Z7087,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z3989 u78 78) u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1108,(R (R Z4957 u79 79) u91 91),Z1108,Z1108⟩,⟨Z2005,Z5978,Z2005,Z2005⟩,⟨(R u57 Z2917 57),(R (R Z7457 u16 16) u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z304,Z4250,Z304,Z304⟩,⟨(R Z1311 u30 30),(R Z5109 u93 93),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2207,Z6374,Z2207,Z2207⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7831 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4666 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1563 32),(R Z5444 u91 91),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2420,(R (R Z6783 u16 16) u30 30),Z2420,Z2420⟩,Z3390⟩,⟨⟨Z899,(R (R Z4816 u78 78) u93 93),Z899,Z899⟩,⟨(R u4 Z1831 4),(R (R Z5570 u93 93) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2743 117),(R Z7196 u16 16),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4042 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1128,(R (R Z4978 u79 79) u93 93),Z1128,Z1128⟩,⟨Z2032,Z6138,Z2032,Z2032⟩,⟨(R u121 Z2937 121),(R (R Z7484 u16 16) u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4326 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1338,(R Z5225 u93 93),Z1338,Z1338⟩,⟨Z2237,Z6474,Z2237,Z2237⟩,Z3204⟩,⟨⟨Z599,(R (R Z4740 u78 78) u79 79),Z599,Z599⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5474 u91 91) u112 112),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6913 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3496⟩,⟨⟨Z956,(R Z4854 u78 78),Z956,Z956⟩,⟨Z1871,(R (R Z5680 u109 109) u112 112),Z1871,Z1871⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7301 u16 16),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),(R Z4903 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1954,(R (R Z5761 u109 109) u112 112),Z1954,Z1954⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7414 u16 16),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4098 u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1178,(R (R Z5022 u79 79) u112 112),Z1178,Z1178⟩,⟨Z2136,(R Z6236 u16 16),Z2136,Z2136⟩,⟨(R u121 Z2978 121),(R Z7642 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4418 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5330 u93 93),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2318 u46 46),(R Z6628 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3261⟩,⟨⟨Z720,(R (R Z4769 u78 78) u91 91),Z720,Z720⟩,⟨Z1743,(R (R Z5525 u93 93) u112 112),Z1743,Z1743⟩,⟨Z2665,Z7006,Z2665,Z2665⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3884,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1076,(R (R Z4937 u79 79) u91 91),Z1076,Z1076⟩,⟨Z1974,(R Z5801 u112 112),Z1974,Z1974⟩,⟨(R u120 Z2902 120),(R Z7442 u16 16),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z264,Z4186,Z264,Z264⟩,⟨(R u57 Z1239 57),(R (R Z5088 u91 91) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2181,(R Z6326 u16 16),Z2181,Z2181⟩,⟨(R u121 Z3037 121),(R Z7732 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z491 u78 78),Z4570,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R Z1551 u78 78) u93 93),(R Z5397 u112 112),(R (R Z1551 u78 78) u93 93),(R (R Z1551 u78 78) u93 93)⟩,⟨Z2407,(R (R Z6698 u46 46) u64 64),Z2407,Z2407⟩,Z3355⟩,⟨⟨(R u65 Z845 65),(R (R Z4801 u78 78) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,(R Z5550 u93 93),Z1790,Z1790⟩,⟨(R u53 Z2728 53),(R Z7124 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z3993 u78 78) u93 93),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1116,(R (R Z4961 u79 79) u91 91),Z1116,Z1116⟩,⟨Z2013,(R Z6026 u64 64),Z2013,Z2013⟩,⟨(R u57 Z2922 57),(R Z7463 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z329 u79 79),Z4270,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1316,Z5151,Z1316,Z1316⟩,⟨Z2215,(R Z6398 u64 64),Z2215,Z2215⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7850 u46 46) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4692,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1567,(R Z5452 u91 91),Z1567,Z1567⟩,⟨(R (R (R Z2450 u79 79) u109 109) u112 112),(R (R Z6789 u16 16) u46 46),(R (R (R Z2450 u79 79) u109 109) u112 112),(R (R (R Z2450 u79 79) u109 109) u112 112)⟩,Z3418⟩,⟨⟨Z911,(R (R Z4820 u78 78) u93 93),Z911,Z911⟩,⟨(R u4 Z1837 4),(R Z5579 u93 93),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2748 117),(R Z7217 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4058 u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1137,(R (R Z4995 u79 79) u112 112),Z1137,Z1137⟩,⟨Z2060,(R Z6154 u46 46),Z2060,Z2060⟩,⟨(R u121 Z2941 121),(R Z7500 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4339 u91 91) u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1346,(R Z5229 u93 93),Z1346,Z1346⟩,⟨Z2241,(R Z6494 u30 30),Z2241,Z2241⟩,Z3209⟩,⟨⟨Z615,(R (R (R Z4744 u78 78) u79 79) u112 112),Z615,Z615⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R (R Z5481 u91 91) u109 109) u112 112),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨Z2576,(R Z6934 u16 16),Z2576,Z2576⟩,Z3503⟩,⟨⟨(R Z968 u91 91),(R (R Z4861 u78 78) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1900 117),(R Z5710 u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2784 117),(R Z7305 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),(R (R Z4913 u79 79) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1961,(R Z5768 u112 112),Z1961,Z1961⟩,⟨(R u117 Z2846 117),(R Z7426 u16 16),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z225,(R Z4114 u79 79),Z225,Z225⟩,⟨Z1182,(R Z5028 u79 79),Z1182,Z1182⟩,⟨(R Z2157 u46 46),Z6272,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2982 121),(R (R Z7693 u30 30) u46 46),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4518,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5335 u93 93),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2391,Z6646,Z2391,Z2391⟩,Z3317⟩,⟨⟨Z724,(R (R Z4784 u78 78) u91 91),Z724,Z724⟩,⟨Z1755,(R Z5531 u93 93),Z1755,Z1755⟩,⟨(R u60 Z2680 60),(R Z7071 u16 16),(R u60 Z2680 60),(R u60 Z2680 60)⟩,Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z3973 u78 78) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1097 u30 30),(R Z4943 u79 79),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1982,(R (R Z5818 u109 109) u112 112),Z1982,Z1982⟩,⟨(R u120 Z2906 120),(R (R Z7447 u16 16) u30 30),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R Z279 u78 78),Z4206,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u57 Z1254 57),(R (R Z5095 u91 91) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2186,(R Z6338 u16 16),Z2186,Z2186⟩,⟨(R u60 Z3061 60),(R Z7743 u30 30),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z514,Z4604,Z514,Z514⟩,⟨(R u32 Z1555 32),(R (R Z5420 u91 91) u93 93),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2411,(R Z6710 u64 64),Z2411,Z2411⟩,Z3373⟩,⟨⟨Z864,(R (R (R Z4805 u78 78) u91 91) u109 109),Z864,Z864⟩,⟨Z1808,(R Z5557 u93 93),Z1808,Z1808⟩,⟨(R u53 Z2735 53),(R Z7172 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4006 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1120,(R (R Z4968 u79 79) u93 93),Z1120,Z1120⟩,⟨Z2021,Z6066,Z2021,Z2021⟩,⟨(R u57 Z2929 57),(R (R Z7473 u16 16) u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z334,(R Z4285 u112 112),Z334,Z334⟩,⟨Z1322,(R Z5177 u112 112),Z1322,Z1322⟩,⟨Z2222,Z6426,Z2222,Z2222⟩,(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨(R u68 Z580 68),Z4707,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1571,(R Z5462 u91 91),Z1571,Z1571⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6830,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3427⟩,⟨⟨Z917,(R Z4839 u78 78),Z917,Z917⟩,⟨(R u68 Z1853 68),Z5663,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2752 117),Z7262,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4068 u79 79) u93 93),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1157,(R (R Z5005 u79 79) u112 112),Z1157,Z1157⟩,⟨(R Z2078 u112 112),Z6178,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2945 121),(R Z7521 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4362 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1363,(R Z5270 u112 112),Z1363,Z1363⟩,⟨(R u60 Z2248 60),(R Z6517 u46 46),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4750 u78 78) u79 79),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u1 Z1674 1),(R (R Z5487 u91 91) u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2585,(R Z6940 u16 16),Z2585,Z2585⟩,Z3540⟩,⟨⟨(R u4 Z976 4),(R (R Z4868 u78 78) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1913 117),(R Z5717 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2788 117),(R Z7353 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),(R Z4919 u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1966,Z5774,Z1966,Z1966⟩,⟨(R u120 Z2893 120),(R (R Z7433 u16 16) u64 64),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z243,Z4126,Z243,Z243⟩,⟨(R Z1205 u56 56),(R (R Z5034 u79 79) u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2166,(R Z6302 u16 16),Z2166,Z2166⟩,⟨(R u60 (R u57 Z3003 57) 60),Z7702,(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨Z461,Z4546,Z461,Z461⟩,⟨(R Z1471 u30 30),(R Z5356 u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z6664,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3327⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R Z4790 u78 78),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1763,(R Z5537 u93 93),Z1763,Z1763⟩,⟨(R u120 Z2704 120),(R Z7077 u16 16),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3978 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1102 u30 30),(R (R (R Z4952 u79 79) u91 91) u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1995,(R Z5831 u109 109),Z1995,Z1995⟩,⟨(R u120 Z2910 120),(R (R Z7451 u16 16) u30 30),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z297,(R Z4226 u112 112),Z297,Z297⟩,⟨Z1288,(R Z5103 u93 93),Z1288,Z1288⟩,⟨Z2193,(R (R Z6348 u16 16) u64 64),Z2193,Z2193⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7793 u46 46) u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4626 u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1559 32),(R (R (R Z5424 u91 91) u93 93) u112 112),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2415,(R Z6769 u30 30),Z2415,Z2415⟩,Z3382⟩,⟨⟨Z885,(R (R Z4811 u78 78) u91 91),Z885,Z885⟩,⟨(R u4 Z1822 4),(R (R Z5564 u93 93) u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2739 117),(R Z7189 u16 16),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4018 u78 78) u109 109),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1124,(R (R (R Z4972 u79 79) u93 93) u112 112),Z1124,Z1124⟩,⟨Z2026,(R Z6110 u16 16),Z2026,Z2026⟩,⟨(R u121 Z2933 121),(R (R Z7479 u16 16) u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4306,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1329,(R (R Z5215 u91 91) u112 112),Z1329,Z1329⟩,⟨Z2232,Z6458,Z2232,Z2232⟩,Z3197⟩,⟨⟨(R u68 Z587 68),(R (R Z4735 u78 78) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u96 96),(R Z5467 u91 91),(R (R (R Z1603 u79 79) u93 93) u96 96),(R (R (R Z1603 u79 79) u93 93) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6880 u46 46) u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3488⟩,⟨⟨Z935,(R Z4849 u78 78),Z935,Z935⟩,⟨(R u68 Z1860 68),Z5667,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2760 53),(R Z7296 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4080 u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1163,(R Z5011 u79 79),Z1163,Z1163⟩,⟨(R u57 Z2095 57),Z6206,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u60 (R u57 Z2949 57) 60),(R Z7568 u30 30),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4382 u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1394,Z5306,Z1394,Z1394⟩,⟨Z2264,Z6526,Z2264,Z2264⟩,Z3244⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z4757 u78 78),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1706,(R (R Z5493 u91 91) u112 112),Z1706,Z1706⟩,⟨Z2611,(R (R Z6945 u16 16) u64 64),Z2611,Z2611⟩,Z3570⟩,⟨⟨(R u4 Z984 4),(R Z4875 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1931,(R Z5731 u109 109),Z1931,Z1931⟩,⟨(R u53 Z2818 53),(R Z7391 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z999 68),(R (R Z4882 u78 78) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1949 u46 46),(R Z5754 u112 112),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7403 u16 16),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4092 u79 79) u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1175,(R Z5016 u79 79),Z1175,Z1175⟩,⟨(R u121 Z2119 121),Z6222,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2954 57),Z7602,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4395 u93 93) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R Z5321 u91 91),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6602,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3257⟩,⟨⟨Z717,(R Z4762 u78 78),Z717,Z717⟩,⟨Z1734,(R Z5522 u93 93),Z1734,Z1734⟩,⟨Z2639,Z6983,Z2639,Z2639⟩,Z3589⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨(R u117 Z1056 117),(R Z4927 u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1971,Z5788,Z1971,Z1971⟩,⟨(R u120 Z2899 120),(R Z7439 u16 16),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z251,(R Z4158 u109 109),Z251,Z251⟩,⟨(R u120 Z1224 120),(R Z5046 u79 79),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2177,(R Z6314 u16 16),Z2177,Z2177⟩,⟨(R u57 Z3014 57),(R Z7723 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z482,(R Z4563 u112 112),Z482,Z482⟩,⟨(R (R Z1548 u93 93) u96 96),(R Z5382 u109 109),(R (R Z1548 u93 93) u96 96),(R (R Z1548 u93 93) u96 96)⟩,⟨Z2404,(R Z6686 u64 64),Z2404,Z2404⟩,Z3351⟩,⟨⟨(R u1 Z823 1),(R Z4797 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,(R Z5545 u93 93),Z1787,Z1787⟩,⟨(R u53 Z2724 53),(R Z7091 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z3990 u78 78) u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1110,(R (R (R Z4958 u79 79) u91 91) u109 109),Z1110,Z1110⟩,⟨Z2007,Z5982,Z2007,Z2007⟩,⟨(R u57 Z2918 57),(R Z7458 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z317,(R Z4254 u91 91),Z317,Z317⟩,⟨Z1312,Z5128,Z1312,Z1312⟩,⟨Z2210,Z6378,Z2210,Z2210⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7832 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4674,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1564,(R Z5445 u91 91),Z1564,Z1564⟩,⟨Z2421,(R Z6784 u16 16),Z2421,Z2421⟩,Z3413⟩,⟨⟨Z901,(R (R Z4817 u78 78) u93 93),Z901,Z901⟩,⟨(R u4 Z1833 4),(R (R Z5571 u93 93) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2744 117),(R (R Z7198 u16 16) u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4044 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1129,(R Z4992 u79 79),Z1129,Z1129⟩,⟨Z2034,Z6140,Z2034,Z2034⟩,⟨(R u121 Z2938 121),(R (R (R Z7485 u16 16) u46 46) u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4330 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1339,(R Z5226 u93 93),Z1339,Z1339⟩,⟨Z2238,(R Z6478 u46 46),Z2238,Z2238⟩,Z3205⟩,⟨⟨Z602,(R (R Z4741 u78 78) u79 79),Z602,Z602⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R Z5475 u91 91),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6917 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3498⟩,⟨⟨(R Z964 u91 91),(R Z4857 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u53 Z1874 53),(R Z5692 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7302 u16 16),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),(R (R Z4906 u79 79) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1955,(R Z5762 u109 109),Z1955,Z1955⟩,⟨(R u117 Z2843 117),(R Z7421 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4099 u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1179,(R Z5023 u79 79),Z1179,Z1179⟩,⟨Z2138,Z6246,Z2138,Z2138⟩,⟨(R u121 Z2979 121),(R Z7643 u30 30),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4470,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5331 u93 93),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R Z2319 u46 46),Z6634,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3263⟩,⟨⟨Z721,(R (R Z4770 u78 78) u93 93),Z721,Z721⟩,⟨Z1744,(R Z5526 u93 93),Z1744,Z1744⟩,⟨Z2666,(R Z7008 u64 64),Z2666,Z2666⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3885,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1082,(R (R Z4938 u79 79) u93 93),Z1082,Z1082⟩,⟨Z1975,Z5802,Z1975,Z1975⟩,⟨(R u120 Z2903 120),(R (R Z7443 u16 16) u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R Z275 u78 78),Z4190,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u57 Z1242 57),(R Z5091 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2183,(R Z6330 u16 16),Z2183,Z2183⟩,⟨(R u121 Z3039 121),(R Z7733 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z492 u78 78),Z4582,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5398 u112 112),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2408,(R (R Z6700 u46 46) u64 64),Z2408,Z2408⟩,Z3357⟩,⟨⟨(R u65 Z849 65),(R (R Z4802 u78 78) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1796,(R (R Z5551 u93 93) u109 109),Z1796,Z1796⟩,⟨(R u53 Z2729 53),(R Z7127 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z3994 u78 78) u93 93),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1117,(R (R Z4964 u79 79) u91 91),Z1117,Z1117⟩,⟨Z2014,Z6034,Z2014,Z2014⟩,⟨(R u57 Z2926 57),(R (R Z7464 u16 16) u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z330,Z4274,Z330,Z330⟩,⟨Z1317,(R Z5158 u112 112),Z1317,Z1317⟩,⟨Z2216,Z6402,Z2216,Z2216⟩,⟨Z3158,(R (R Z7851 u46 46) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z566 4),Z4702,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1568,(R Z5453 u91 91),Z1568,Z1568⟩,⟨(R (R (R Z2451 u79 79) u109 109) u112 112),(R Z6790 u16 16),(R (R (R Z2451 u79 79) u109 109) u112 112),(R (R (R Z2451 u79 79) u109 109) u112 112)⟩,Z3422⟩,⟨⟨Z913,(R (R Z4821 u78 78) u93 93),Z913,Z913⟩,⟨(R u4 Z1838 4),(R Z5580 u93 93),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2749 117),(R Z7238 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4062 u79 79) u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1146,(R Z4996 u79 79),Z1146,Z1146⟩,⟨(R u120 Z2066 120),Z6162,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2942 121),(R Z7512 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4342 u91 91) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1347,(R Z5233 u93 93),Z1347,Z1347⟩,⟨Z2242,Z6498,Z2242,Z2242⟩,Z3211⟩,⟨⟨Z618,(R (R Z4745 u78 78) u79 79),Z618,Z618⟩,⟨(R u1 Z1663 1),(R (R Z5482 u91 91) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2579,(R Z6935 u16 16),Z2579,Z2579⟩,Z3505⟩,⟨⟨(R Z969 u91 91),(R Z4862 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1903 117),Z5711,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2785 117),(R (R Z7306 u16 16) u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),(R (R Z4914 u79 79) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1963,(R Z5769 u112 112),Z1963,Z1963⟩,⟨(R u117 Z2847 117),(R Z7428 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z228,(R Z4118 u79 79),Z228,Z228⟩,⟨(R u32 Z1184 32),(R (R (R Z5029 u79 79) u109 109) u112 112),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2159 u46 46),Z6284,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z7694 u30 30),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨Z436,(R Z4522 u109 109),Z436,Z436⟩,⟨Z1459,(R Z5338 u93 93),Z1459,Z1459⟩,⟨(R (R Z2395 u109 109) u112 112),(R Z6652 u64 64),(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,Z3319⟩,⟨⟨Z725,(R (R Z4785 u78 78) u93 93),Z725,Z725⟩,⟨Z1760,(R Z5532 u93 93),Z1760,Z1760⟩,⟨(R u60 Z2681 60),(R (R Z7072 u16 16) u30 30),(R u60 Z2681 60),(R u60 Z2681 60)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z3974 u78 78) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1098 u30 30),(R (R Z4944 u79 79) u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1984,(R (R Z5821 u109 109) u112 112),Z1984,Z1984⟩,⟨(R u120 Z2907 120),(R (R Z7448 u16 16) u30 30),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R Z280 u78 78),Z4210,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 Z1270 121),(R Z5096 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2187,(R Z6340 u16 16),Z2187,Z2187⟩,⟨(R u60 Z3072 60),(R (R Z7762 u30 30) u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z515,Z4614,Z515,Z515⟩,⟨(R u32 Z1556 32),(R (R Z5421 u91 91) u93 93),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2412,(R Z6716 u16 16),Z2412,Z2412⟩,Z3375⟩,⟨⟨Z871,(R (R (R Z4806 u78 78) u91 91) u112 112),Z871,Z871⟩,⟨Z1814,(R (R (R Z5559 u93 93) u109 109) u112 112),Z1814,Z1814⟩,⟨(R u53 Z2736 53),(R Z7173 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4008 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1121,(R (R Z4969 u79 79) u93 93),Z1121,Z1121⟩,⟨Z2022,Z6078,Z2022,Z2022⟩,⟨(R u121 Z2930 121),(R Z7474 u16 16),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4287 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1325,(R Z5194 u93 93),Z1325,Z1325⟩,⟨Z2224,Z6430,Z2224,Z2224⟩,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨(R u68 Z581 68),Z4730,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1572,(R Z5463 u91 91),Z1572,Z1572⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6831,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3430⟩,⟨⟨Z924,(R Z4840 u78 78),Z924,Z924⟩,⟨(R u68 Z1854 68),(R Z5664 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2753,(R Z7264 u64 64),Z2753,Z2753⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4074 u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1158,(R Z5006 u79 79),Z1158,Z1158⟩,⟨Z2083,Z6182,Z2083,Z2083⟩,⟨Z2946,(R Z7522 u30 30),Z2946,Z2946⟩⟩,⟨⟨Z387,(R Z4366 u91 91),Z387,Z387⟩,⟨Z1364,Z5271,Z1364,Z1364⟩,⟨(R u60 Z2254 60),(R Z6518 u46 46),(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R (R Z4753 u78 78) u91 91),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109)⟩,⟨(R u65 Z1689 65),(R (R Z5488 u91 91) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2607,(R (R Z6942 u16 16) u46 46),Z2607,Z2607⟩,Z3550⟩,⟨⟨(R u4 Z978 4),(R (R Z4869 u78 78) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1919 u109 109),(R Z5718 u112 112),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2789 117),(R Z7366 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),(R Z4920 u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1967,Z5777,Z1967,Z1967⟩,⟨(R u120 Z2894 120),(R (R Z7434 u16 16) u30 30),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z244,(R Z4130 u91 91),Z244,Z244⟩,⟨Z1211,(R (R Z5035 u79 79) u109 109),Z1211,Z1211⟩,⟨Z2167,(R Z6306 u16 16),Z2167,Z2167⟩,⟨(R u57 Z3010 57),(R Z7704 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z462,Z4551,Z462,Z462⟩,⟨(R Z1472 u30 30),Z5373,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2400 u78 78) u112 112),Z6666,(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,Z3331⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R Z4791 u78 78) u109 109),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1764,(R Z5540 u93 93),Z1764,Z1764⟩,⟨(R u120 Z2705 120),(R (R Z7078 u16 16) u46 46),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3982 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1104,(R (R Z4954 u79 79) u91 91),Z1104,Z1104⟩,⟨Z1999,(R Z5837 u109 109),Z1999,Z1999⟩,⟨(R u120 Z2911 120),(R (R (R Z7452 u16 16) u30 30) u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z301,Z4230,Z301,Z301⟩,⟨Z1291,(R Z5106 u93 93),Z1291,Z1291⟩,⟨Z2194,Z6354,Z2194,Z2194⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7817 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4642 u109 109),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u32 Z1560 32),(R (R Z5425 u91 91) u93 93),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2416,(R Z6778 u64 64),Z2416,Z2416⟩,Z3384⟩,⟨⟨Z887,(R (R Z4812 u78 78) u91 91),Z887,Z887⟩,⟨(R u4 Z1825 4),(R (R Z5565 u93 93) u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2740 117),(R Z7191 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4027 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1125,(R (R Z4973 u79 79) u93 93),Z1125,Z1125⟩,⟨Z2027,Z6114,Z2027,Z2027⟩,⟨(R u121 Z2934 121),(R Z7480 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4310,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1331,(R Z5221 u91 91),Z1331,Z1331⟩,⟨Z2233,Z6462,Z2233,Z2233⟩,Z3199⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4736 u78 78) u79 79) u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u93 93),(R Z5471 u91 91),(R (R (R Z1605 u79 79) u91 91) u93 93),(R (R (R Z1605 u79 79) u91 91) u93 93)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6883 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3489⟩,⟨⟨Z938,(R (R Z4851 u78 78) u109 109),Z938,Z938⟩,⟨(R u68 Z1862 68),Z5670,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2761 53),(R (R Z7297 u16 16) u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z192 1),(R Z4082 u79 79),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1164,(R Z5012 u79 79),Z1164,Z1164⟩,⟨(R u57 Z2100 57),Z6210,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z7578 u30 30),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4386 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u32 Z1395 32),(R (R Z5313 u91 91) u93 93),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2270,(R Z6530 u64 64),Z2270,Z2270⟩,Z3245⟩,⟨⟨Z657,(R Z4758 u78 78),Z657,Z657⟩,⟨Z1712,(R Z5497 u91 91),Z1712,Z1712⟩,⟨Z2620,(R Z6961 u30 30),Z2620,Z2620⟩,Z3572⟩,⟨⟨(R u4 Z986 4),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1937,(R Z5737 u112 112),Z1937,Z1937⟩,⟨(R u53 Z2819 53),(R (R Z7394 u46 46) u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24510 ok24510)
